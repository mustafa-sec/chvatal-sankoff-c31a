import Trace
namespace Episodes
theorem mulMass {k : Nat} (p : Tree A k) (b : Int) (f : A→Int) :
    mass p (fun z=>b*f z)=b*mass p f := by
  simpa only [Int.add_zero,constant,Int.mul_zero] using linear p f (fun _=>0) b 0

theorem addMass {k : Nat} (p : Tree A k) (f : A→Int) (b : Int) :
    mass p (fun z=>f z+b)=mass p f +2^k*b := by
  simpa only [Int.add_zero,constant,Int.mul_zero,Int.one_mul] using linear p f (fun _=>0) 1 b

theorem plusMass {k : Nat} (p : Tree A k) (f g : A→Int) :
    mass p (fun z=>f z+g z)=mass p f+mass p g := by
  simpa only [Int.add_zero,Int.mul_zero,Int.one_mul] using linear p f g 1 0

theorem scores {k : Nat} (p : Tree Pay k) (c b : Int) (one : 2^k*b≤c*mass p (fun z=>(z.score:Int))) (m : Nat) :
    2^(k*m)*((m:Int)*b) ≤ c*mass (reps p m) (fun z=>(z.score:Int)) := by
  induction m with
  | zero => simp [reps,mass]
  | succ m ih =>
    simp only [reps,bindMass,mapMass,Pay.add,Int.natCast_add]
    simp only [addMass]
    have lin := linear p (fun z=>(z.score:Int)) (fun _=>0) (2^(k*m)) (mass (reps p m) (fun z=>(z.score:Int)))
    simp only [Int.add_zero,constant,Int.mul_zero] at lin
    have e (z : Pay) : mass (reps p m) (fun v=>(v.score:Int))+2^(k*m)*(z.score:Int) =
        2^(k*m)*(z.score:Int)+mass (reps p m) (fun v=>(v.score:Int)) := Int.add_comm _ _
    have eq := (congrArg (mass p) (funext e)).trans lin
    change _ ≤ c*mass p (fun z=>mass (reps p m) (fun v=>(v.score:Int))+2^(k*m)*(z.score:Int))
    rw [eq]
    have h1 := Int.mul_le_mul_of_nonneg_left one (Int.pow_nonneg (m:=k*m) (by decide : (0:Int)≤2))
    have h2 := Int.mul_le_mul_of_nonneg_left ih (Int.pow_nonneg (m:=k) (by decide : (0:Int)≤2))
    rw [show (2:Int)^(k*(m+1))=2^(k*m)*2^k by rw [Nat.mul_succ,Int.pow_add]]
    simp only [Int.natCast_succ]
    generalize (2:Int)^(k*m)=A at h1 h2 ⊢
    generalize (2:Int)^k=B at h1 h2 ⊢
    grind only

theorem symScore {k : Nat} (p : Tree Pay k) :
    mass (sym p) (fun z=>(z.score:Int))=2*mass p (fun z=>(z.score:Int)) := by
  simp only [sym,mass,mapMass,mirrorMass,Pay.swap]
  omega

theorem pairMoment {k L : Nat} {p : Tree Pay k} (hp : Good p L) (u : Int) :
    mass (sym p) (fun z=>(u+z.diff)*(u+z.diff)) ≤ 2^(k+1)*(u*u+(L:Int)*L) := by
  simp only [sym,mass,mapMass,mirrorMass,← plusMass]
  rw [Int.pow_succ,Int.mul_assoc,← constant p (2*(u*u+(L:Int)*L))]
  apply massOn _ [] []
  apply traceImp _ _ _ hp
  rintro a b v ⟨_,_,hv,_⟩
  have cast : (L:Int)=(v.x:Int)+v.y := by omega
  rw [cast]
  have nx : 0 ≤ (v.x:Int) := Int.natCast_nonneg _
  have ny : 0 ≤ (v.y:Int) := Int.natCast_nonneg _
  have pos := Int.mul_nonneg nx ny
  dsimp [Pay.swap,Pay.diff]
  grind only

theorem moments {k L : Nat} {p : Tree Pay k} (hp : Good p L) (m : Nat) (u : Int) :
    mass (reps (sym p) m) (fun z=>(u+z.diff)*(u+z.diff)) ≤
      2^((k+1)*m)*(u*u+(m:Int)*L*L) := by
  induction m generalizing u with
  | zero => simp [reps,mass,Pay.diff]
  | succ m ih =>
    simp only [reps,bindMass,mapMass]
    have shift (z w : Pay) : u+(z.add w).diff = (u+z.diff)+w.diff := by
      simp only [Pay.add,Pay.diff,Int.natCast_add]; omega
    simp only [shift]
    have h1 := monotone (sym p) _ _ (fun z=>ih (u+z.diff))
    rw [mulMass,addMass] at h1
    apply Int.le_trans h1
    have bound := Int.mul_le_mul_of_nonneg_left
      (Int.add_le_add_right (pairMoment hp u) (2^(k+1)*((m:Int)*L*L)))
      (Int.pow_nonneg (m:=(k+1)*m) (by decide : (0:Int)≤2))
    apply Int.le_trans bound
    have exp : (2:Int)^((k+1)*(m+1))=2^((k+1)*m)*2^(k+1) := by
      rw [Nat.mul_succ,Int.pow_add]
    have eq (A B x ell j : Int) : A*(B*(x*x+ell*ell)+B*(j*ell*ell)) =
        A*B*(x*x+(j+1)*ell*ell) := by grind only
    rw [exp,Int.natCast_succ,eq]; exact Int.le_refl _

theorem absMass {k L : Nat} {p : Tree Pay k} (hp : Good p L) (t : Nat) (ht : 0<t) (hl : 0<L) :
    mass (reps (sym p) (t*t)) (fun z=>(z.diff.natAbs:Int)) ≤ 2^((k+1)*(t*t))*((t:Int)*L) := by
  let s : Int := (t:Int)*L
  have hs : 0<s := Int.mul_pos (by omega) (by omega)
  let q := reps (sym p) (t*t)
  have ht2 := moments hp (t*t) 0
  have point (z : Pay) : (2*s)*(z.diff.natAbs:Int) ≤ z.diff*z.diff+s*s := by
    have square := Int.natAbs_mul_self' z.diff
    have pos : 0≤((z.diff.natAbs:Int)-s)*((z.diff.natAbs:Int)-s) := by
      rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
    grind only
  have hm := monotone q _ _ point
  rw [mulMass,addMass] at hm
  simp only [Int.zero_add,Int.zero_mul,Int.natCast_mul] at ht2
  change mass q _ ≤ _ at ht2
  have fin : (2*s)*mass q (fun z=>(z.diff.natAbs:Int))≤(2*s)*(2^((k+1)*(t*t))*s) := by
    dsimp [s] at *
    grind only
  exact Int.le_of_mul_le_mul_left fin (by omega)
end Episodes
#print axioms Episodes.absMass
