import Layout
import BoundAux
namespace Scalar
open Lanes Layout
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 400000
abbrev n := 16384

-- Prove the repeated-lane pattern by algebra on geometric series.
theorem packConst (k y : Nat) : pack k (fun _ => y)*(base-1) = (base^k-1)*y := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    have hp : 0<base^k := Nat.pow_pos (by decide)
    have hp' : base^k*base=(base^k-1)*base+base := by
      rw [← Nat.succ_mul,show (base^k-1).succ=base^k by omega]
    have rhs : base^k*base-1=(base^k-1)*base+(base-1) := by rw [hp', Nat.add_sub_assoc (by decide : 1≤base)]
    change (y+base*pack k (fun _ => y))*(base-1) = (base^(k+1)-1)*y
    rw [Nat.pow_succ,rhs,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,ih]
    grind only

theorem ones : pack n (fun _=>1) = ones14 := by
  have eq := packConst n 1
  rw [Nat.mul_one] at eq
  have h : pack n (fun _=>1) = (base^n-1)/(base-1) :=
    (Nat.div_eq_of_eq_mul_left (by decide : 0<base-1) eq.symm).symm
  exact h.trans (by rfl)

attribute [local irreducible] Lanes.pack

theorem cap : rowCap = pack n (fun _=>131071) := by
  calc rowCap = 131071*ones14 := Nat.mul_comm _ _
       _ = 131071*pack n (fun _=>1) := congrArg (131071*·) ones.symm
       _ = pack n (fun _=>131071*1) := mul n 131071 _
       _ = _ := rfl

theorem support {x : Nat} (ok : Well x) : x < base^n := by
  have l : x ≤ x ||| rowCap := Nat.left_le_or
  rw [ok,cap] at l
  exact Nat.lt_of_le_of_lt l (packLt n _ (fun _ _=>by decide))

theorem laneBound {x : Nat} (ok : Well x) {i : Nat} (hi : i<n) :
    digit x i ≤ 131071 := by
  have h := congrArg (fun a=>digit a i) ok
  change digit (x ||| rowCap) i = digit rowCap i at h
  rw [digitOr,cap,unpack _ _ _ hi (fun _ _ => by decide)] at h
  exact h ▸ (Nat.left_le_or (n:=digit x i) (m:=131071))

end Scalar
