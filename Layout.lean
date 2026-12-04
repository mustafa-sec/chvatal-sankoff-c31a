import Spread
namespace Layout
open Lanes
theorem reconstruct (x n : Nat) :
    pack n (digit x) + base^n*(x/base^n) = x := by
  induction n generalizing x with
  | zero => simp [pack]
  | succ n ih =>
    have eq := congrArg (fun z => x%base+base*z) (ih (x/base))
    rw [Nat.mod_add_div] at eq
    rw [pack,show (fun i => digit x (i+1)) = digit (x/base) from funext (digit_succ x)]
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    simpa only [digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.mul_add,
      Nat.mul_assoc,Nat.add_assoc,Nat.mul_comm (base^n) base,Nat.div_div_eq_div_mul] using eq

theorem exactPack (x n : Nat) (bound : x < base^n) :
    pack n (digit x) = x := by simpa [Nat.div_eq_of_lt bound] using reconstruct x n

theorem packLt (n : Nat) (f : Nat → Nat) (hb : ∀ i<n, f i<base) :
    pack n f < base^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := ih (fun i=>f (i+1)) (fun i hi=>hb _ (by omega))
    have h0 := hb 0 (by omega)
    have h' := Nat.mul_le_mul_left base (show pack n (fun i=>f (i+1))+1 ≤ base^n by omega)
    rw [Nat.mul_succ] at h'
    rw [pack,Nat.pow_succ,Nat.mul_comm (base^n) base]
    omega

-- Removing any number of whole rows above the low n lanes preserves their bits.
theorem summandLow (x high n i : Nat) (hi : i<n) :
    digit (x + base^n*high) i = digit x i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j<20
  · rw [digitBit _ _ _ small,digitBit _ _ _ small]
    have k : 20*i+j<20*n := by omega
    have e := Nat.testBit_mod_two_pow (x+base^n*high) (20*n) (20*i+j)
    have f := Nat.testBit_mod_two_pow x (20*n) (20*i+j)
    have pow : base^n=2^(20*n) := (Nat.pow_mul 2 20 n).symm
    rw [← pow,Nat.add_mul_mod_self_left] at e
    rw [← pow] at f
    simp [k] at e f
    exact e.symm.trans f
  · have zeros (z a : Nat) : (digit z a).testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<base))
        (Nat.pow_le_pow_right (n:=2) (i:=20) (by decide) (by omega)))
    rw [zeros,zeros]

theorem packMono (n : Nat) (f g : Nat → Nat) (h : ∀ i<n,f i ≤ g i) :
    pack n f ≤ pack n g := by
  induction n generalizing f g with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    apply Nat.add_le_add (h 0 (by omega))
    apply Nat.mul_le_mul_left
    exact ih _ _ (fun i hi => h _ (by omega))

theorem sumDigit {n a b : Nat} (sa : a<base^n) (sb : b<base^n)
    (h : ∀ i<n, digit a i+digit b i<base) (i : Nat) (hi : i<n) :
    digit (a+b) i=digit a i+digit b i := by
  calc
    digit (a+b) i = digit (pack n (digit a) + pack n (digit b)) i := by rw [exactPack a n sa,exactPack b n sb]
    _ = _ := by rw [add,unpack _ _ _ hi h]

end Layout
