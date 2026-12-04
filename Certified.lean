import Machine
import AllRows
namespace Certified
open Strike Machine
noncomputable def advance (s : Sized) := step s (takeX s)
noncomputable def reward (s : Sized) : Int := s.val.r (takeX s)
noncomputable def potential (s : Sized) : Int := val s
theorem localDrift (s : Sized) : 6497+2*potential s ≤ 2*8192*reward s +
    potential (advance s false)+potential (advance s true) := by
  have h := Int.ofNat_le.mpr (localBound everyPackedRow s)
  simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] at h
  unfold advance potential reward
  omega
theorem horizon (h : Nat) (s : Sized) :
    (2:Int)^h*((h:Int)*6497+2*potential s) ≤
      2*8192*rewardSum advance reward h s + 2*sumTree advance potential h s :=
  telescope advance reward potential 6497 8192 localDrift h s
end Certified
#print axioms Certified.horizon
