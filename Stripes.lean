import Lanes
namespace Stripes
open Lanes

def band (j : Nat) := (2^(20*2^j))-1

theorem bandBit (j m : Nat) : (band j).testBit m = decide (m < 20*2^j) :=
  Nat.testBit_two_pow_sub_one _ _

theorem bandDigit (j i : Nat) : digit (band j) i = if i<2^j then base-1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k<20
  · rw [digitBit _ _ _ hk,bandBit]
    split
    next h =>
      change decide (20*i+k < 20*2^j) = ((2^20-1:Nat).testBit k)
      rw [Nat.testBit_two_pow_sub_one]
      simp [hk,show 20*i+k<20*2^j by omega]
    next h => simp [show ¬ 20*i+k<20*2^j by omega]
  · have dd : digit (band j) i < 2^20 := Nat.mod_lt _ (by decide : 0<base)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le dd (Nat.pow_le_pow_right (by decide) (by omega)))]
    split
    next => exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : base-1<2^20) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    next => simp

-- The low lanes in each 2^(j+1)-lane group consist of its first 2^j lanes.
def stripe (j : Nat) : Nat → Nat
  | 0 => band j
  | k+1 => let a := stripe j k; a ||| (a <<< (20*2^(j+1+k)))

theorem wrapBit (i j k : Nat) (hi : 2^(j+1+k) ≤ i) :
    (i-2^(j+1+k)).testBit j = i.testBit j := by
  suffices h : (i-2^(j+1+k))%2^(j+1) = i%2^(j+1) by
    have e := congrArg (fun x : Nat => x.testBit j) h
    simpa only [Nat.testBit_mod_two_pow,Nat.lt_succ_self,decide_true,Bool.true_and] using e
  rw [show i = (i-2^(j+1+k))+2^(j+1+k) by omega] at ⊢
  simp only [Nat.add_sub_cancel]
  rw [Nat.pow_add 2 (j+1) k, Nat.add_mul_mod_self_left]

theorem stripeDigit (j k i : Nat) : digit (stripe j k) i =
    if i < 2^(j+1+k) ∧ i.testBit j = false then base-1 else 0 := by
  induction k generalizing i with
  | zero =>
    rw [stripe,bandDigit]
    simp only [Nat.add_zero,Nat.pow_succ]
    by_cases h : i<2^j
    · have small := Nat.testBit_lt_two_pow h
      simp [h,small,show i<2^j*2 by omega]
    · by_cases hi : i<2^j*2
      · have p : 0<2^j := Nat.two_pow_pos _
        have e : i/2^j=1 := by
          apply Nat.div_eq_of_lt_le (k:=1) <;> omega
        simp [h,hi,Nat.testBit_eq_decide_div_mod_eq,e]
      · simp [h,hi]
  | succ k ih =>
    rw [stripe,digitOr,digitL]
    by_cases h : 2^(j+1+k) ≤ i
    · have shift := wrapBit i j k h
      rw [ite_eq_left h,ih i,ih (i-2^(j+1+k)),shift]
      simp only [Nat.add_succ,Nat.pow_succ]
      have upper : i-2^(j+1+k)<2^(j+1+k) ↔ i<2^(j+1+k)*2 := by omega
      simp [show ¬i<2^(j+1+k) by omega,upper] <;> rfl
    · rw [ite_eq_right h,ih]
      simp only [Nat.or_zero,Nat.add_succ,Nat.pow_succ]
      simp [show i<2^(j+1+k) by omega,show i<2^(j+1+k)*2 by omega]

end Stripes
