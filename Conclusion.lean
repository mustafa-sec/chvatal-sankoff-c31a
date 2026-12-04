import Block
import Moments
import Distribution
import Rate
namespace Conclusion
open Strike Episodes Rate
theorem estimate (H t : Nat) (ht : 0<t) :
    let L := H+16
    let n := 2*t*t*L
    4^n*((2*(t:Int))*(2*t)*((H:Int)*6497-2097152)-8192*(2*t)*L) ≤ 16384*expectedMass n := by
  let L := H+16
  let T := 2*t
  let m := T*T
  let n := 2*t*t*L
  let p := Block.block H
  let k := (L+1)*m
  have ht' : 0<T := by dsimp [T]; omega
  have size : L*m=2*n := by dsimp [n,m,T]; grind only
  have hk : n≤k := by dsimp [k]; rw [Nat.add_mul]; omega
  have valid := Block.valid H
  have good : Good (reps (sym p) m) (2*n) := size ▸ goodReps (goodSym valid) m
  have clip := finiteClip _ good hk
  have one := Block.bound H
  have symBound : 2^(L+1)*((H:Int)*6497-2097152)≤16384*mass (sym p) (fun z=>(z.score:Int)) := by
    rw [symScore,Int.pow_succ]
    change (2:Int)^L*((H:Int)*6497-2097152)≤16384*mass p (fun z=>(z.score:Int)) at one
    have aux (a b c : Int) (h : a*b≤16384*c) : a*2*b≤16384*(2*c) := by grind only
    exact aux _ _ _ one
  have gain := scores (sym p) _ _ symBound m
  have dev := absMass valid T ht' (by omega)
  let q := reps (sym p) m
  have split : mass q (fun z=>2*(z.score:Int)-(z.diff.natAbs:Int)) =
      2*mass q (fun z=>(z.score:Int))-mass q (fun z=>(z.diff.natAbs:Int)) := by
    have lin := linear q (fun z=>(z.score:Int)) (fun z=>(-1)*(z.diff.natAbs:Int)) 2 0
    rw [mulMass q (-1) (fun z=>(z.diff.natAbs:Int))] at lin
    simpa only [Int.neg_mul,Int.one_mul,Int.add_zero,Int.mul_zero,Int.sub_eq_add_neg] using lin
  change 4^n*mass q _ ≤ 2^k*(2*expectedMass n) at clip
  rw [split] at clip
  change 2^k*((m:Int)*_)≤16384*mass q _ at gain
  change mass q _ ≤2^k*((T:Int)*L) at dev
  simp only [m,Int.natCast_mul] at gain
  have h := combine _ _ _ _ _ _ _ _ (Int.pow_pos (by decide : (0:Int)<2))
    (Int.pow_nonneg (by decide : (0:Int)≤4)) gain dev clip
  simpa only [T,Int.natCast_mul,Int.cast_ofNat_Int] using h

def num (j : Nat) := (expectedMass (j+1)).toNat
def den (j : Nat) := (j+1)*4^(j+1)

theorem rationalCut : LowerCut num den 6497 8192 := by
  apply cutsOfFiniteBounds _ _ _ _ 16 1048576 (by decide)
  · intro n; exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  intro H t _ ht
  let L:=H+16
  let n:=2*t*t*L
  have hn : 0<n := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ht) ht) (by dsimp [L]; omega)
  refine ⟨n-1,?_⟩
  simp only [num,den,show n-1+1=n by omega]
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow,Int.cast_ofNat_Int,Int.toNat_of_nonneg (Distribution.nonneg n)]
  have he := estimate H t ht
  change 4^n*_ ≤ _ at he
  have final := scaled (t:Int) (L:Int) (H:Int) _ (4^n) (by omega) (by dsimp [L]; omega)
      (Int.pow_nonneg (by decide : (0:Int)≤4)) he
  simpa only [n,L,Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int,show (2:Int)*1048576=2097152 by decide] using final
end Conclusion
#print axioms Conclusion.rationalCut
