import Fast
import Stripes
import Routing

set_option exponentiation.threshold 500000
set_option maxRecDepth 20000
namespace MaskLaws
open Lanes Stripes
noncomputable def low : Nat → Nat
  | 0 => low0
  | 1 => low1
  | 2 => low2
  | 3 => low3
  | 4 => low4
  | 5 => low5
  | 6 => low6
  | 7 => low7
  | 8 => low8
  | 9 => low9
  | 10 => low10
  | 11 => low11
  | 12 => low12
  | 13 => low13
  | _ => 0

theorem lowIsStripe (j : Nat) (hj : j<14) : low j = stripe j (13-j) := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | _+14 => omega

theorem lowDigit (i j : Nat) (hj : j<14) : digit (low j) i =
    if i<16384 ∧ i.testBit j=false then base-1 else 0 := by
  rw [lowIsStripe j hj,stripeDigit,show j+1+(13-j)=14 by omega]

theorem highDigit (i j : Nat) (hj : j<14) : digit (full14 ^^^ low j) i =
    if i<16384 ∧ i.testBit j=true then base-1 else 0 := by
  have dx (x y : Nat) : digit (x ^^^ y) i = digit x i ^^^ digit y i := by
    unfold digit
    rw [Nat.shiftRight_xor_distrib]
    exact Nat.xor_mod_two_pow (n:=20)
  rw [dx,show full14 = band 14 by rfl,bandDigit,lowDigit i j hj]
  change ((if i<16384 then base-1 else 0) ^^^ _) = _
  cases b : i.testBit j <;> by_cases k : i<16384 <;> simp [k]

theorem stepBound (i j : Nat) (h : i.testBit j=true) : 2^j ≤ i := by
  apply Classical.byContradiction
  intro bad
  have := Nat.testBit_lt_two_pow (show i<2^j by omega)
  simp_all

theorem subtractFlips (i j : Nat) (h : 2^j ≤ i) :
    (i-2^j).testBit j = !(i.testBit j) := by
  rw [show i=(i-2^j)+2^j by omega] at ⊢
  simp only [Nat.add_sub_cancel]
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.add_div_right _ (Nat.two_pow_pos _)]
  by_cases even : (i-2^j)/2^j%2=0 <;> simp [show ((i-2^j)/2^j+1)%2=1 ↔ (i-2^j)/2^j%2=0 by omega,even] <;> omega

theorem select (i j a b : Nat) (eq c : Bool) (hi : i<16384) (hj : j<14) :
    digit (if c then (Routing.selectPacked (2^j) (low j) (full14 ^^^ low j) a b eq).2
           else (Routing.selectPacked (2^j) (low j) (full14 ^^^ low j) a b eq).1) i =
    (if c then (if i.testBit j then digit a (i-2^j) else digit b i)
     else if eq && !(i.testBit j) then digit b (i+2^j) else digit a i) := by
  apply Routing.selectAt
  · rw [lowDigit i j hj]
    cases i.testBit j <;> simp [hi]
  · rw [highDigit i j hj]
    simp [hi]
  · exact stepBound i j
  · intro h
    rw [lowDigit _ j hj,subtractFlips i j h]
    cases i.testBit j <;> simp [Nat.lt_of_le_of_lt (Nat.sub_le i (2^j)) hi]
end MaskLaws
#print axioms MaskLaws.select
