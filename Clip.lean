import Trace
namespace Episodes
open Strike
theorem reverseHit (h : Hit x y n) : Hit x.reverse y.reverse n := by
  induction h with
  | nil => exact .nil
  | @xskip a _ _ b _ ih =>
    simpa using ih.append (Hit.nil : Hit [b] [] 0)
  | @yskip _ _ _ b _ ih =>
    simpa using ih.append (Hit.nil : Hit [] [b] 0)
  | @take _ _ _ b _ ih =>
    simpa using ih.append (Hit.take (Hit.nil : Hit [] [] 0) (b:=b))

theorem lcsRev (x y : List Bool) : lcs x.reverse y.reverse=lcs x y := by
  apply Nat.le_antisymm
  · simpa using (reverseHit (attained x.reverse y.reverse)).leLcs
  · exact (reverseHit (attained x y)).leLcs

theorem clipped (x y u v : List Bool) (n k : Nat) (h : Hit x y k)
    (ht : x.length+y.length=2*n) :
    2*(k:Int) ≤ 2*(lcs ((x.reverse++u).take n) ((y.reverse++v).take n):Int)+
      (((x.length:Int)-y.length).natAbs:Int) := by
  let a:=x.length-n
  let b:=y.length-n
  obtain ⟨r,hx,hr⟩ := h.cutX a
  obtain ⟨z,hy,hz⟩ := hx.cutY b
  have pad (w extra : List Bool) : ∃ tail, ((w.reverse++extra).take n).reverse =
      tail ++ w.drop (w.length-n) := by
    refine ⟨(extra.take (n-w.length)).reverse,?_⟩
    simp only [List.take_append,List.reverse_append,List.reverse_take,List.reverse_reverse,List.length_reverse]
  obtain ⟨p,hp⟩ := pad x u
  obtain ⟨s,hs⟩ := pad y v
  have lower := (Hit.append (Hit.nil : Hit p s 0) hy).leLcs
  rw [← hp,← hs,lcsRev] at lower
  dsimp [a,b] at hr hz
  omega

theorem readSound {k : Nat} (p : Tree A k) (x y X Y O : List Bool)
    (f : List Bool→List Bool→A→Prop) (h : trace p x y f)
    (sx : k≤X.length) (sy : k≤Y.length) (so : k≤O.length) :
    ∃ a b u v, a.reverse++u=x.reverse++X ∧ b.reverse++v=y.reverse++Y ∧
      f a b (read p X Y O) := by
  induction p generalizing x y X Y O with
  | leaf z => exact ⟨x,y,X,Y,rfl,rfl,h⟩
  | @read k t l r il ir =>
    cases t
    · cases X with
      | nil => simp at sx
      | cons bit rest =>
        cases bit <;> simp only [read,List.headD_cons,List.tail_cons,ite_true,ite_false,Bool.false_eq_true]
        · simpa [List.append_assoc] using il _ _ rest Y O h.1 (by simpa using sx) (by omega) (by omega)
        · simpa [List.append_assoc] using ir _ _ rest Y O h.2 (by simpa using sx) (by omega) (by omega)
    · cases Y with
      | nil => simp at sy
      | cons bit rest =>
        cases bit <;> simp only [read,List.headD_cons,List.tail_cons,ite_true,ite_false,Bool.false_eq_true]
        · simpa [List.append_assoc] using il _ _ X rest O h.1 (by omega) (by simpa using sy) (by omega)
        · simpa [List.append_assoc] using ir _ _ X rest O h.2 (by omega) (by simpa using sy) (by omega)
    · cases O with
      | nil => simp at so
      | cons bit rest =>
        cases bit <;> simp only [read,List.headD_cons,List.tail_cons,ite_true,ite_false,Bool.false_eq_true]
        · exact il _ _ X Y rest h.1 (by omega) (by omega) (by simpa using so)
        · exact ir _ _ X Y rest h.2 (by omega) (by omega) (by simpa using so)

theorem readClip {k n : Nat} (p : Tree Pay k) (h : Good p (2*n)) (x y o : List Bool)
    (sx : k≤x.length) (sy : k≤y.length) (so : k≤o.length) :
    let z:=read p x y o
    2*(z.score:Int)-(z.diff.natAbs:Int) ≤ 2*(lcs (x.take n) (y.take n):Int) := by
  obtain ⟨a,b,u,v,hx,hy,hz⟩ := readSound p [] [] x y o _ h sx sy so
  obtain ⟨ha,hb,ht,hit⟩ := hz
  simp only [List.reverse_nil,List.nil_append] at hx hy
  rw [ha,hb] at ht
  have hbnd := clipped a b u v n _ hit ht
  rw [hx,hy,← ha,← hb] at hbnd
  unfold Pay.diff
  omega

theorem wordMono (n : Nat) (f g : List Bool→Int) (h : ∀ w, w.length=n→f w≤g w) : wordMass n f≤wordMass n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply Int.add_le_add
    · exact ih _ _ (fun w hw=>h (false::w) (by simp [hw]))
    · exact ih _ _ (fun w hw=>h (true::w) (by simp [hw]))

theorem prefixMass (n d : Nat) (f : List Bool→Int) : wordMass (n+d) (fun x=>f (x.take n)) =
    2^d*wordMass n f := by
  induction n generalizing f with
  | zero => simp [wordMass,wordConst]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [wordMass,List.take_succ_cons,Int.mul_add]
    rw [ih (fun w=>f (false::w)),ih (fun w=>f (true::w))]

theorem finiteClip {k n : Nat} (p : Tree Pay k) (h : Good p (2*n)) (hk : n≤k) :
    4^n * mass p (fun z=>2*(z.score:Int)-(z.diff.natAbs:Int)) ≤ 2^k*(2*expectedMass n) := by
  let g := fun z : Pay=>2*(z.score:Int)-(z.diff.natAbs:Int)
  have av := cylinders p 0 0 0 g
  simp only [Nat.add_zero] at av
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
  have ineq := wordMono k _ _ (fun x hx=>wordMono k _ _ (fun y hy=>wordMono k _ _ (fun o ho=>
    readClip p h x y o (by omega) (by omega) (by omega))))
  change wordMass k (fun x=>wordMass k (fun y=>wordMass k (fun o=>g (read p x y o)))) ≤ _ at ineq
  rw [av] at ineq
  simp only [wordConst] at ineq
  have pref (f : List Bool→Int) : wordMass k (fun x=>f (x.take n))=2^d*wordMass n f := by
    rw [hd,prefixMass]
  simp only [scalarMass] at ineq
  have ypref (x : List Bool) := pref (fun y=>(lcs (x.take n) y:Int))
  have proj : wordMass k (fun x=>wordMass k (fun y=>(lcs (x.take n) (y.take n):Int))) =
      2^d*(2^d*expectedMass n) := calc
    _ = wordMass k (fun x=>2^d*wordMass n (fun y=>(lcs (x.take n) y:Int))) :=
      congrArg (wordMass k) (funext ypref)
    _ = _ := by rw [scalarMass, pref (fun x=>wordMass n (fun y=>(lcs x y:Int)))]; rfl
  rw [proj] at ineq
  have four : (4:Int)^n=2^n*2^n := by rw [← Int.mul_pow]; rfl
  change 4^n*mass p g ≤ 2^k*(2*expectedMass n)
  rw [four]
  have pos : (0:Int)<2^d*2^d := Int.mul_pos (Int.pow_pos (by decide : (0:Int)<2)) (Int.pow_pos (by decide : (0:Int)<2))
  apply Int.le_of_mul_le_mul_left (a:=2^d*2^d) _ pos
  have e : (2:Int)^k=2^n*2^d := by rw [hd,Int.pow_add]
  rw [show (2:Int)^(2*k)=2^k*2^k by rw [← Int.pow_add,show k+k=2*k by omega],e] at ineq
  rw [e]
  generalize (2:Int)^n=A at ineq ⊢
  generalize (2:Int)^d=B at ineq ⊢
  grind only
end Episodes
#print axioms Episodes.finiteClip
