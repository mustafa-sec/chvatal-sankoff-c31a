import Init

/- A row packs 2^w biased potentials into base 2^20, least mask first.
Masks are all-one lanes for which address bit i is zero. The low-to-high
LCS cell automaton is evaluated backwards as a gather of the successor row. -/
namespace Packed
def stride (i : Nat) := 20 * 2^i
def full (w : Nat) := (1 <<< stride w) - 1
def evenMask (w i : Nat) := full w / ((1 <<< stride i) + 1)
def ones (w : Nat) := full w / ((1 <<< 20) - 1)
def digit (v i : Nat) := (v >>> (20*i)) % (1 <<< 20)

-- The three input bits are vertical gain, equality bit and horizontal gain.
-- For a fixed equality bit e and input carry c, decide the required half
-- of the successor vector and the carry to the more significant address.
def half (w i : Nat) (e c h : Bool) (a b : Nat) :=
  let t := c || h || e
  let v := if t && !h then b else a
  let u := t && !c
  let v := if h == u then v else if h then v <<< stride i else v >>> stride i
  v &&& (if h then full w ^^^ evenMask w i else evenMask w i)

def gatherAux (w eq : Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | i+1, a, b =>
    let e := eq.testBit i
    let c₀ := half w i e false false a b ||| half w i e false true a b
    let c₁ := half w i e true false a b ||| half w i e true true a b
    gatherAux w eq i c₀ c₁

def spread (w : Nat) : Nat → Nat → Nat
  | 0, a => a ||| (a <<< 20)
  | i+1, a => spread w i ((a ||| (a <<< stride i)) &&& evenMask w i)

def xSum (w q a b : Nat) :=
  spread w (w-1) ((a+b) &&& evenMask w (w-1)) +
    (ones w &&& (full w ^^^ evenMask w 0)) * (2*q)

def flags (w target rhs : Nat) :=
  let guards := ones w <<< 19
  (guards + rhs - target) &&& guards

def check (w p q eq current x₀ x₁ y₀ y₁ : Nat) : Bool :=
  let target := current*2 + ones w*p
  let yy := gatherAux w eq w (y₀+y₁) (y₀+y₁)
  (flags w target (xSum w q x₀ x₁) ||| flags w target yy) == (ones w <<< 19)

end Packed
