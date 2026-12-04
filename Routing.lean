import Lanes
import Witness

namespace Routing
open Lanes
-- One layer of the packed carry transducer. The full checker specializes
-- these equations at j=13,...,0. The law below identifies which scalar
-- table entry each branch refers to, for either value of the carry.
def selectPacked (stride lo hi a b : Nat) (eq : Bool) : Nat × Nat :=
  (if eq then (a &&& hi) ||| ((b >>> (20*stride)) &&& lo) else a,
   (b &&& lo) ||| ((a &&& lo) <<< (20*stride)))

theorem masked (v mask i : Nat) (yes : Bool)
    (h : digit mask i = (if yes then base-1 else 0)) :
    digit (v &&& mask) i = (if yes then digit v i else 0) := by
  rw [digitAnd,h]
  cases yes
  · simp
  · simp only [ite_true]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=20) (Nat.mod_lt _ (by decide : 0<base))

theorem selectAt (step lo hi a b i : Nat) (e c bit : Bool)
    (low : digit lo i = if !bit then base-1 else 0)
    (high : digit hi i = if bit then base-1 else 0)
    (back : bit = true → step ≤ i)
    (previous : step ≤ i → digit lo (i-step) = if bit then base-1 else 0) :
    digit (if c then (selectPacked step lo hi a b e).2 else (selectPacked step lo hi a b e).1) i =
    (if c then (if bit then digit a (i-step) else digit b i)
     else if e && !bit then digit b (i+step) else digit a i) := by
  cases c <;> simp only [selectPacked,ite_true,Bool.false_eq_true,ite_false]
  · cases e
    · simp
    · simp only [ite_true,digitOr,masked a hi i bit high,masked _ lo i (!bit) low,digitR]
      cases bit <;> simp [Nat.add_comm]
  · rw [digitOr,masked b lo i (!bit) low,digitL]
    cases bit
    · simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
      split
      next h => rw [masked a lo (i-step) false (previous h)]; simp
      next => simp
    · have h := back rfl
      simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true,h,masked a lo (i-step) true (previous h)]
      simp

-- Bit-level identity between this gather and the scalar recurrence in Witness.scan.
-- h = current horizontal increment, c = incoming vertical increment and e = equality.
theorem carryTruth (e c h : Bool) :
    let t := c || h || e
    (t && !c, t && !h) =
    (if c then (false,!h) else if e && !h then (true,true) else (h,false)) := by
  cases e <;> cases c <;> cases h <;> rfl

end Routing
#print axioms Routing.selectAt
