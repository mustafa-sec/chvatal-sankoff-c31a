import Distribution
import Conclusion
namespace Conclusion
open Strike
-- This is the rational-cut formulation of a lower bound for liminf.
-- It applies at every sufficiently large ordinary equal tape length.
def EventuallyAbove (a b : Nat) := ∃ n₀ : Nat, ∀ n ≥ n₀,
    (a:Int)*n*4^n < (b:Int)*expectedMass n

private theorem ratio (D B a b s r F j n : Nat) (eqn : n=j*s+r)
    (gain : a*s*B<b*F) (slack : a*r*B<j) (blocks : j*D*F≤B*numer) (hd : 0<D) (hb : 0<B) :
    a*n*D<b*numer := by
  have hl := Nat.mul_le_mul_left j (show a*s*B+1≤b*F by omega)
  have prep : a*n*B < j*b*F := by
    subst n
    rw [show a*(j*s+r)*B=j*(a*s*B)+a*r*B by grind only,show j*b*F=j*(b*F) by grind only]
    rw [Nat.mul_add,Nat.mul_one] at hl
    omega
  have lifted := Nat.mul_lt_mul_of_pos_right prep hd
  have up := Nat.mul_le_mul_left b blocks
  have eq1 : a*n*B*D = B*(a*n*D) := by ac_rfl
  have eq2 : j*b*F*D = b*(j*D*F) := by ac_rfl
  have eq3 : b*(B*numer)=B*(b*numer) := by ac_rfl
  rw [eq1,eq2] at lifted
  rw [eq3] at up
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le lifted up)

theorem binaryChvatalSankoff (a b : Nat) (cut : a*8192<b*6497) : EventuallyAbove a b := by
  obtain ⟨s0,hs⟩ := rationalCut a b cut
  let s := s0+1
  let B := 4^s
  let F := (expectedMass s).toNat
  change a*(s*B)<b*F at hs
  have pos : 0<s := by dsimp [s]; omega
  refine ⟨s*(a*s*B+1),?_⟩
  intro n hn
  let j:=n/s
  let r:=n%s
  have eqn : n=j*s+r := by dsimp [j,r]; rw [Nat.mul_comm,Nat.div_add_mod]
  have hr : r<s := Nat.mod_lt _ pos
  have bj : a*s*B+1≤j := (Nat.le_div_iff_mul_le pos).mpr (by simpa only [Nat.mul_comm] using hn)
  have slack : a*r*B<j := by
    have h := Nat.mul_le_mul_right B (Nat.mul_le_mul_left a (Nat.le_of_lt hr))
    omega
  have boot := Distribution.lowerBlocks s r j
  rw [show s*j+r=n by rw [show s*j=j*s by ac_rfl,←eqn]] at boot
  have fresh := Int.toNat_of_nonneg (Distribution.nonneg n)
  have old := Int.toNat_of_nonneg (Distribution.nonneg s)
  have nboot : j*4^n*F≤ B*(expectedMass n).toNat := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int,F,B,fresh,old] using boot
  have result := ratio (4^n) B a b s r F j n eqn (by simpa only [Nat.mul_assoc] using hs)
      slack nboot (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hi := Int.ofNat_lt.mpr result
  simpa only [Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int,fresh] using hi
end Conclusion
#print axioms Conclusion.binaryChvatalSankoff
