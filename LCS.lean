import Bridge
namespace Strike
-- Counts the optimum on two tapes written most recent bit first.
def lcs : List Bool → List Bool → Nat
  | [], _ => 0
  | _::_, [] => 0
  | a::x,b::y => max (max (lcs x (b::y)) (lcs (a::x) y)) (if a=b then lcs x y+1 else 0)

theorem skipX (x y : List Bool) (a : Bool) : lcs x y ≤ lcs (a::x) y := by
  cases y with
  | nil => cases x <;> simp [lcs]
  | cons b y => rw [lcs]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem skipY (x y : List Bool) (b : Bool) : lcs x y ≤ lcs x (b::y) := by
  cases x with
  | nil => simp [lcs]
  | cons a x =>
    rw [lcs.eq_3 a x b y]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

theorem Hit.leLcs (h : Hit x y n) : n≤lcs x y := by
  induction h with
  | nil => omega
  | xskip _ ih => exact Nat.le_trans ih (skipX _ _ _)
  | yskip _ ih => exact Nat.le_trans ih (skipY _ _ _)
  | take _ ih => rw [lcs,ite_eq_left rfl]; exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_max_right _ _)

theorem attained (x y : List Bool) : Hit x y (lcs x y) := by
  match x,y with
  | [],_ => rw [lcs]; exact .nil
  | _::_,[] => rw [lcs]; exact .nil
  | a::x,b::y =>
    rw [lcs]
    have choose {p q : Nat} (l : Hit (a::x) (b::y) p) (r : Hit (a::x) (b::y) q) :
        Hit (a::x) (b::y) (max p q) := by
      by_cases h : q≤p
      · rwa [Nat.max_eq_left h]
      · rwa [Nat.max_eq_right (by omega)]
    apply choose (choose (.xskip (attained x (b::y))) (.yskip (attained (a::x) y)))
    split
    next h => subst b; exact .take (attained x y)
    next => exact .nil
termination_by x.length+y.length
decreasing_by all_goals simp_all <;> omega

theorem lcsAppend (a b x y : List Bool) :
    lcs a b + lcs x y ≤ lcs (a++x) (b++y) := ((attained a b).append (attained x y)).leLcs

theorem lcsCut (x y : List Bool) (a b : Nat) :
    lcs x y ≤ lcs (x.drop a) (y.drop b) + a+b := by
  obtain ⟨z,h,hz⟩ := (attained x y).cutX a
  obtain ⟨z',h',hz'⟩ := h.cutY b
  have := h'.leLcs
  omega

-- Unnormalized expectation and its exact denominator.
def expectedMass (n : Nat) := wordMass n (fun x=>wordMass n (fun y=>(lcs x y:Int)))
def expectedDen (n : Nat) := n*4^n
end Strike
#print axioms Strike.attained
#print axioms Strike.lcsCut
