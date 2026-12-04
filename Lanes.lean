import Init

namespace Lanes
-- A symbolic model for arithmetic inside independent unsigned 20-bit lanes.
abbrev base := 1048576
abbrev guard := 524288
def pack (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => f 0 + base*pack k (fun i => f (i+1))
def digit (p i : Nat) := (p >>> (20*i)) % base

theorem digit_succ (p i : Nat) : digit p (i+1) = digit (p / base) i := by
  unfold digit
  simp only [Nat.mul_add,Nat.mul_one]
  rw [Nat.add_comm,Nat.shiftRight_add, Nat.shiftRight_eq_div_pow p 20]

theorem unpack (n i : Nat) (f : Nat → Nat) (hi : i<n) (bounded : ∀ j<n, f j < base) :
    digit (pack n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have h₀ := bounded 0 (by omega)
    cases i with
    | zero => simp [digit,pack,Nat.mod_eq_of_lt h₀]
    | succ i =>
      rw [digit_succ,pack,Nat.add_mul_div_left _ _ (by decide : 0 < base), Nat.div_eq_of_lt h₀,Nat.zero_add]
      exact ih i _ (by omega) (fun j hj => bounded (j+1) (by omega))

theorem add (n : Nat) (f g : Nat → Nat) :
    pack n f + pack n g = pack n (fun j => f j+g j) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack,← ih,Nat.mul_add]
    omega

theorem mul (n k : Nat) (f : Nat → Nat) :
    k*pack n f = pack n (fun j => k*f j) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,Nat.mul_add,← ih]
    grind

theorem ext (n : Nat) (f g : Nat → Nat) (h : ∀ i<n, f i = g i) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [h 0 (by omega), ih _ _ (fun i hi => h (i+1) (by omega))]

theorem sub (n : Nat) (f g : Nat → Nat) (h : ∀ i<n, g i ≤ f i) :
    pack n f - pack n g = pack n (fun i => f i-g i) := by
  have t := add n (fun i => f i-g i) g
  have b := ext n (fun i => f i-g i+g i) f (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

theorem digitBit (p i k : Nat) (bound : k<20) :
    (digit p i).testBit k = p.testBit (20*i+k) := by
  unfold digit
  change ((p >>> (20*i)) % (2^20)).testBit k = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [bound]


theorem digitAnd (a b i : Nat) : digit (a &&& b) i = digit a i &&& digit b i := by
  unfold digit
  rw [Nat.shiftRight_and_distrib]
  exact Nat.and_mod_two_pow (n:=20)

theorem digitOr (a b i : Nat) : digit (a ||| b) i = digit a i ||| digit b i := by
  unfold digit
  rw [Nat.shiftRight_or_distrib]
  exact Nat.or_mod_two_pow (n:=20)

theorem digitR (v k i : Nat) : digit (v >>> (20*k)) i = digit v (k+i) := by
  unfold digit
  rw [← Nat.shiftRight_add, Nat.mul_add]

theorem digitL (v k i : Nat) : digit (v <<< (20*k)) i = if k ≤ i then digit v (i-k) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j<20
  · rw [digitBit _ _ _ small,Nat.testBit_shiftLeft]
    split
    next ok =>
      rw [digitBit _ _ _ small]
      have h : 20*k ≤ 20*i+j := by omega
      simp only [h,decide_true,Bool.true_and]
      congr 1
      omega
    next bad =>
      have h : ¬20*k ≤ 20*i+j := by omega
      simp [h]
  · have bound (z a : Nat) : digit z a < 2^20 := Nat.mod_lt _ (by decide)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
    split
    next => exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound _ _) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    next => simp

-- If a comparison bit survives in either row, the corresponding scalar
-- direction realizes the required integer lower bound.
theorem scalarGuard (a b target : Nat) (ha : a<guard) (hb : b<guard) (ht : target<guard) :
    (((guard+a-target).testBit 19 || (guard+b-target).testBit 19) = true) ↔
      target ≤ max a b := by
  simp only [Nat.testBit_eq_decide_div_mod_eq,Bool.or_eq_true,decide_eq_true_eq]
  change ( (524288+a-target)/524288%2=1 ∨ (524288+b-target)/524288%2=1) ↔ _
  change a<524288 at ha
  change b<524288 at hb
  change target<524288 at ht
  omega

theorem guardSound (n : Nat) (a b t : Nat → Nat)
    (ha : ∀ i<n, a i<guard) (hb : ∀ i<n, b i<guard) (ht : ∀ i<n, t i<guard)
    (pass : (((pack n (fun _ => guard) + pack n a - pack n t) |||
      (pack n (fun _ => guard) + pack n b - pack n t)) &&& pack n (fun _ => guard)) =
      pack n (fun _ => guard)) :
    ∀ i<n, t i ≤ max (a i) (b i) := by
  intro i hi
  have one (v : Nat → Nat) (hv : ∀ j<n, v j<guard) :
      (pack n (fun _ => guard) + pack n v - pack n t).testBit (20*i+19) =
        (guard+v i-t i).testBit 19 := by
    rw [add,sub _ _ _ (fun j hj => by have := ht j hj; omega), ← digitBit _ i _ (by decide)]
    rw [unpack _ _ _ hi]
    intro j hj
    have := hv j hj
    change v j < 524288 at this
    change 524288+v j-t j < 1048576
    omega
  have flag : (pack n (fun _ => guard)).testBit (20*i+19) = true := by
    rw [← digitBit _ i _ (by decide),unpack _ _ _ hi (fun _ _ => by decide)]
    decide
  have hh := congrArg (fun z : Nat => z.testBit (20*i+19)) pass
  simp only [Nat.testBit_and,Nat.testBit_or,flag,Bool.and_true,one a ha,one b hb] at hh
  exact (scalarGuard _ _ _ (ha i hi) (hb i hi) (ht i hi)).mp hh

end Lanes
#print axioms Lanes.guardSound
