import Init

namespace Strike

-- Words are stored newest letter first. Each constructor carries an actual
-- matching witness, including its order on both tapes.
inductive Hit : List Bool → List Bool → Nat → Prop where
  | nil : Hit x y 0
  | xskip : Hit x y n → Hit (a :: x) y n
  | yskip : Hit x y n → Hit x (b :: y) n
  | take : Hit x y n → Hit (b :: x) (b :: y) (n+1)

theorem Hit.subsequence (p : Hit x y n) :
    ∃ z : List Bool, z.length = n ∧ z.Sublist x ∧ z.Sublist y := by
  induction p with
  | nil => exact ⟨[],rfl,List.nil_sublist _,List.nil_sublist _⟩
  | xskip _ ih =>
    obtain ⟨z,h,a,b⟩ := ih
    exact ⟨z,h,.cons _ a,b⟩
  | yskip _ ih =>
    obtain ⟨z,h,a,b⟩ := ih
    exact ⟨z,h,a,.cons _ b⟩
  | take _ ih =>
    obtain ⟨z,h,a,b⟩ := ih
    exact ⟨_::z,by simp [h],.cons_cons _ a,.cons_cons _ b⟩

-- A true score bit means that the next column has one extra point.
inductive Front : List Bool → List Bool → List (Bool × Bool) → Nat → Prop where
  | nil : Hit x y z → Front x y [] z
  | cons : Hit x y z → Front (a::x) y tail (z+s.toNat) →
      Front x y ((a,s)::tail) z

theorem Front.here (h : Front x y cells z) : Hit x y z := by
  cases h <;> assumption

theorem Front.extend (h : Front x y cells z) (b : Bool) :
    Front x y (cells ++ [(b,false)]) z := by
  induction h with
  | nil p => exact .cons p (.nil (.xskip p))
  | cons p _ ih => exact .cons p ih

theorem Front.advanceX (h : Front x y ((a,s)::tail) z) (b : Bool) :
    Front (a::x) y (tail ++ [(b,false)]) (z+s.toNat) := by
  cases h with | cons _ p => exact p.extend b

def scan (b gain : Bool) : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | (a,s)::rest =>
    let top := gain || s || (a == b)
    (a, top && !gain) :: scan b (top && !s) rest

theorem Front.advanceYFrom (h : Front x y cells z) (b gain : Bool)
    (left : Hit x (b::y) (z+gain.toNat)) :
    Front x (b::y) (scan b gain cells) (z+gain.toNat) := by
  induction h generalizing gain with
  | nil => exact .nil left
  | @cons x y z a tail s old rest ih =>
    have up := rest.here
    cases a <;> cases b <;> cases s <;> cases gain <;>
      simp only [scan, Bool.toNat, Bool.false_or, Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, beq_self_eq_true] at * <;>
      first
      | exact .cons left (ih _ (Hit.yskip up))
      | exact .cons left (ih _ (Hit.xskip left))
      | exact .cons left (ih _ (Hit.take old))

theorem Front.advanceY (h : Front x y cells z) (b : Bool) :
    Front x (b::y) (scan b false cells) z :=
  h.advanceYFrom b false (.yskip h.here)

-- All sums are unnormalized sums over the 2^t equiprobable histories.
def sumTree {S : Type} (step : S → Bool → S) (f : S → Int) : Nat → S → Int
 | 0,s => f s
 | n+1,s => sumTree step f n (step s false) + sumTree step f n (step s true)

def rewardSum {S : Type} (step : S → Bool → S) (reward : S → Int) : Nat → S → Int
 | 0,_ => 0
 | n+1,s => 2^(n+1)*reward s + rewardSum step reward n (step s false)
     + rewardSum step reward n (step s true)

theorem telescope {S : Type} (step : S → Bool → S) (r v : S → Int) (p q : Int)
    (localBound : ∀ s, p + 2*v s ≤ 2*q*r s + v (step s false) + v (step s true))
    (n : Nat) (s : S) :
    (2:Int)^n*((n:Int)*p + 2*v s) ≤ 2*q*rewardSum step r n s + 2*sumTree step v n s := by
  induction n generalizing s with
  | zero => simp [sumTree,rewardSum]
  | succ n ih =>
    have ha := ih (step s false)
    have hb := ih (step s true)
    have hc := Int.mul_le_mul_of_nonneg_left (localBound s) (Int.pow_nonneg (m:=n) (by decide : (0:Int) ≤ 2))
    simp only [rewardSum, sumTree, Int.pow_succ, Int.natCast_succ]
    grind


theorem Hit.swap (p : Hit x y n) : Hit y x n := by
  induction p with
  | nil => exact .nil
  | xskip _ h => exact .yskip h
  | yskip _ h => exact .xskip h
  | take _ h => exact .take h

-- Drop the most recently read symbols first when a tape exceeds length N.
theorem Hit.cutX (p : Hit x y n) (k : Nat) :
    ∃ r, Hit (x.drop k) y r ∧ n ≤ r+k := by
  induction p generalizing k with
  | nil => exact ⟨0,.nil,by omega⟩
  | xskip h ih =>
    cases k with
    | zero => exact ⟨_,.xskip h,by omega⟩
    | succ k =>
      obtain ⟨r,hh,hn⟩ := ih k
      exact ⟨r,hh,by omega⟩
  | yskip _ ih =>
    obtain ⟨r,hh,hn⟩ := ih k
    exact ⟨r,.yskip hh,hn⟩
  | take h ih =>
    cases k with
    | zero => exact ⟨_,.take h,by omega⟩
    | succ k =>
      obtain ⟨r,hh,hn⟩ := ih k
      exact ⟨r,.yskip hh,by omega⟩

theorem Hit.cutY (p : Hit x y n) (k : Nat) :
    ∃ r, Hit x (y.drop k) r ∧ n ≤ r+k := by
  obtain ⟨r,h,b⟩ := p.swap.cutX k
  exact ⟨r,h.swap,b⟩

theorem Hit.append (h : Hit a b n) (g : Hit x y m) : Hit (a++x) (b++y) (n+m) := by
  induction h with
  | @nil a b =>
    have left (u : List Bool) : Hit (u++x) y m := by
      induction u with
      | nil => exact g
      | cons _ _ ih => exact .xskip ih
    have both (v : List Bool) : Hit (a++x) (v++y) m := by
      induction v with
      | nil => exact left a
      | cons _ _ ih => exact .yskip ih
    simpa using both b
  | xskip _ ih => exact .xskip ih
  | yskip _ ih => exact .yskip ih
  | take _ ih => simpa [Nat.succ_add] using Hit.take ih

-- Exact unnormalized second moment over independent fair block orientations.
def signMass (f : Int → Int) : List Int → Int → Int
  | [],z => f z
  | d::ds,z => signMass f ds (z+d) + signMass f ds (z-d)

def energy : List Int → Int
  | [] => 0
  | d::ds => d*d+energy ds

theorem signMoment (ds : List Int) (z : Int) :
    signMass (fun a => a*a) ds z = 2^ds.length * (z*z+energy ds) := by
  induction ds generalizing z with
  | nil => simp [signMass,energy]
  | cons d ds ih =>
    simp only [signMass,energy,List.length_cons,Int.pow_succ,ih]
    grind

theorem energyBound (ds : List Int) (L : Int) (h : ∀ d ∈ ds, d*d ≤ L*L) :
    energy ds ≤ (ds.length:Int)*L*L := by
  induction ds with
  | nil => simp [energy]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [energy,List.length_cons,Int.natCast_succ]
    grind

theorem massBound (ds : List Int) (f g : Int → Int) (s c : Int)
    (h : ∀ z, s*f z ≤ g z+c) (z : Int) :
    s*signMass f ds z ≤ signMass g ds z + 2^ds.length*c := by
  induction ds generalizing z with
  | nil => simpa [signMass] using h z
  | cons d ds ih =>
    have h₁ := ih (z+d)
    have h₂ := ih (z-d)
    simp only [signMass,List.length_cons,Int.pow_succ]
    grind

-- Conditioning on unoriented transcripts leaves only fair orientation coins.
-- Taking m=t² blocks, s=t*L below gives mean absolute imbalance ≤ t*L.
theorem meanImbalance (ds : List Int) (L t : Int) (hm : (ds.length:Int)=t*t)
    (hp : 0<t*L) (h : ∀ d ∈ ds, d*d ≤ L*L) :
    signMass (fun z => (z.natAbs:Int)) ds 0 ≤ 2^ds.length*(t*L) := by
  let s := t*L
  have hpoint (z : Int) : (2*s)*(z.natAbs:Int) ≤ z*z+s*s := by
    have a : 0 ≤ ((z.natAbs:Int)-s)*((z.natAbs:Int)-s) := by
      rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
    have b := Int.natAbs_mul_self' z
    grind
  have bound := massBound ds _ _ (2*s) (s*s) hpoint 0
  rw [signMoment] at bound
  have he := energyBound ds L h
  rw [hm] at he
  have htwo := Int.pow_nonneg (m:=ds.length) (by decide : (0:Int) ≤ 2)
  have hmule := Int.mul_le_mul_of_nonneg_left he htwo
  have hh : (2*s)*signMass (fun z => (z.natAbs:Int)) ds 0 ≤ (2*s)*(2^ds.length*s) := by
    dsimp [s] at *
    grind only
  exact Int.le_of_mul_le_mul_left hh (by dsimp [s]; omega)


-- The two queues record unretired cells and Y lookahead. An empty X window
-- falls back to a Y move, which also makes the definitions total.
structure State where
  cells : List (Bool × Bool)
  head : Bool
  tail : List Bool

def State.pushY (s : State) (b : Bool) : State :=
  match s.tail with
  | [] => ⟨scan s.head false s.cells,b,[]⟩
  | t::ts => ⟨scan s.head false s.cells,t,ts++[b]⟩

def State.next (s : State) (chooseX newBit : Bool) : State :=
  match chooseX,s.cells with
  | true, _::cs => { s with cells := cs++[(newBit,false)] }
  | _,_ => s.pushY newBit

def State.r (s : State) (chooseX : Bool) : Nat :=
  match chooseX,s.cells with
  | true, (_,v)::_ => v.toNat
  | _,_ => 0

-- Absolute tape prefixes contain retired letters only. Lookahead has already
-- been read, so appending it later cannot invalidate an obtained witness.
def State.tapes (s : State) (chooseX : Bool) (x y : List Bool) :=
  match chooseX,s.cells with
  | true,(a,_)::_ => (a::x,y)
  | _,_ => (x,s.head::y)

theorem stepFront (s : State) (a b : Bool) (h : Front x y s.cells z) :
    Front (s.tapes a x y).1 (s.tapes a x y).2 (s.next a b).cells (z+s.r a) := by
  obtain ⟨cells,head,tail⟩ := s
  cases a <;> cases cells <;> cases tail <;>
    simp only [State.tapes,State.next,State.pushY,State.r,Nat.add_zero] at * <;>
    first | exact h.advanceY _ | exact h.advanceX b

def run (choose : State → Bool) (x y : List Bool) (s : State) (z : Nat) :
    List Bool → List Bool × List Bool × State × Nat
  | [] => (x,y,s,z)
  | b::bs =>
    let a := choose s
    let (u,v) := s.tapes a x y
    run choose u v (s.next a b) (z+s.r a) bs

theorem runHit (choose : State → Bool) (h : Front x y s.cells z) (draws : List Bool) :
    let (u,v,_,score) := run choose x y s z draws
    Hit u v score := by
  induction draws generalizing x y s z with
  | nil => exact h.here
  | cons b bs ih =>
    simp only [run]
    exact ih (stepFront s (choose s) b h)

theorem initFront (cells : List Bool) : Front [] [] (cells.map (fun a => (a,false))) 0 := by
  suffices aux : ∀ (cs x : List Bool), Front x [] (cs.map (fun a => (a,false))) 0 from aux cells []
  intro cs
  induction cs with
  | nil => intro x; exact .nil .nil
  | cons a cs ih => intro x; exact .cons .nil (ih (a::x))

theorem beatsLedger : 6497*1000000000 > 792665992*8192 := by decide

end Strike
#print axioms Strike.Front.advanceY
#print axioms Strike.Hit.subsequence
#print axioms Strike.telescope
#print axioms Strike.meanImbalance
#print axioms Strike.Hit.cutX
#print axioms Strike.runHit
