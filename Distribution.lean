import Clip
namespace Distribution
open Strike Episodes

theorem appendSum (n m : Nat) (f : List Bool→Int) :
    wordMass (n+m) f = wordMass n (fun a=>wordMass m (fun x=>f (a++x))) := by
  induction n generalizing f with
  | zero => simp [wordMass]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [wordMass,List.cons_append]
    rw [ih (fun x=>f (false::x)),ih (fun x=>f (true::x))]

theorem exchange (n m : Nat) (f : List Bool→List Bool→Int) :
    wordMass n (fun x=>wordMass m (f x))=wordMass m (fun y=>wordMass n (fun x=>f x y)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [wordMass,wordAdd]
    rw [ih (fun x y=>f (false::x) y),ih (fun x y=>f (true::x) y)]

theorem factor (n m : Nat) :
    expectedMass (n+m) = wordMass n (fun a=>wordMass n (fun b=>wordMass m (fun x=>wordMass m (fun y=>
      (lcs (a++x) (b++y):Int))))) := by
  unfold expectedMass
  rw [appendSum n m]
  apply congrArg (wordMass n)
  funext a
  have inner (x : List Bool) := appendSum n m (fun y=>(lcs (a++x) y:Int))
  simp only [inner]
  exact exchange m n _

theorem superadd (n m : Nat) :
    4^m*expectedMass n +4^n*expectedMass m≤expectedMass (n+m) := by
  have h := wordMono n _ _ (fun a _=>wordMono n _ _ (fun b _=>wordMono m _ _ (fun x _=>wordMono m _ _
    (fun y _=>show (lcs a b:Int)+(lcs x y:Int) ≤ (lcs (a++x) (b++y):Int) from by
      have := lcsAppend a b x y; omega))))
  rw [← factor] at h
  simp only [wordAdd,wordConst,scalarMass] at h
  have four (j : Nat) : (4:Int)^j=2^j*2^j := by rw [←Int.mul_pow]; rfl
  simpa only [expectedMass, four,Int.mul_assoc] using h

theorem nonneg (n : Nat) : 0≤ expectedMass n := by
  have nat (x : List Bool) : 0≤wordMass n (fun y=>(lcs x y:Int)) := by
    have h:=wordMono n (fun _=>0) (fun y=>(lcs x y:Int)) (fun _ _=>Int.natCast_nonneg _)
    simpa only [wordConst,Int.mul_zero] using h
  have h:=wordMono n (fun _=>0) _ (fun x _=>nat x)
  simpa only [wordConst,Int.mul_zero,expectedMass] using h

private theorem factorI (A B C F G H E M : Int) (hc : 0≤C) (hb : 0≤B)
    (ih : M*C*F≤B*G) (step : B*G+C*F≤H) (eb : E=B*C) :
    (M+1)*E*F ≤ B*H := by
  subst E
  rw [show (M+1)*(B*C)*F=B*(M*C*F+C*F) by grind only]
  exact Int.mul_le_mul_of_nonneg_left (Int.le_trans (Int.add_le_add_right ih _) step) hb

theorem lowerBlocks (b r j : Nat) :
    (j:Int)*4^(b*j+r)*expectedMass b ≤ 4^b*expectedMass (b*j+r) := by
  induction j with
  | zero =>
    simp only [Int.natCast_zero,Int.zero_mul,Nat.mul_zero,Nat.zero_add]
    exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (nonneg _)
  | succ j ih =>
    have add := superadd (b*j+r) b
    have idx : b*(j+1)+r=b*j+r+b := by rw [Nat.mul_succ]; omega
    rw [idx,Int.natCast_succ]
    exact factorI 0 _ _ _ _ _ _ _ (Int.pow_nonneg (by decide : (0:Int)≤4))
      (Int.pow_nonneg (by decide : (0:Int)≤4)) ih add (by rw [Int.pow_add,Int.mul_comm])

end Distribution
#print axioms Distribution.lowerBlocks
