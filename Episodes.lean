import LCS
namespace Episodes
open Strike
inductive Source | x | y | orientation deriving DecidableEq
inductive Tree (A : Type) : Nat → Type
  | leaf (v : A) : Tree A 0
  | read (source : Source) (left right : Tree A k) : Tree A (k+1)

def mass {k : Nat} (p : Tree A k) (f : A → Int) : Int :=
  match p with
  | .leaf a => f a
  | .read _ a b => mass a f+mass b f

theorem linear {k : Nat} (p : Tree A k) (f g : A → Int) (m b : Int) :
    mass p (fun a=>m*f a+g a+b)=m*mass p f+mass p g+2^k*b := by
  induction p with
  | leaf => simp [mass]
  | read i l r ihl ihr => simp only [mass,ihl,ihr,Int.pow_succ]; grind only

theorem constant {k : Nat} (p : Tree A k) (b : Int) : mass p (fun _=>b)=2^k*b := by
  induction p with
  | leaf => simp [mass]
  | read i l r ihl ihr => simp only [mass,ihl,ihr,Int.pow_succ]; grind only

theorem monotone {k : Nat} (p : Tree A k) (f g : A → Int) (h : ∀ a, f a≤g a) :
    mass p f≤mass p g := by
  induction p with
  | leaf => exact h _
  | read _ _ _ l r => exact Int.add_le_add l r

def map {k : Nat} (p : Tree A k) (f : A → B) : Tree B k :=
  match p with
  | .leaf a => .leaf (f a)
  | .read t l r => .read t (map l f) (map r f)

theorem mapMass {k : Nat} (p : Tree A k) (f : A→B) (g : B→Int) :
    mass (map p f) g = mass p (fun v=>g (f v)) := by
  induction p with | leaf => rfl | read _ _ _ h j => simp only [map,mass,h,j]

def bind {k m : Nat} (p : Tree A k) (f : A → Tree B m) : Tree B (m+k) :=
  match p with
  | .leaf a => f a
  | .read t l r => .read t (bind l f) (bind r f)

theorem bindMass {k m : Nat} (p : Tree A k) (f : A→Tree B m) (g : B→Int) :
    mass (bind p f) g = mass p (fun a=>mass (f a) g) := by
  induction p with | leaf => rfl | read _ _ _ h j => simp only [bind,mass,h,j]

def mirror {k : Nat} (p : Tree A k) : Tree A k :=
  match p with
  | .leaf a => .leaf a
  | .read t l r => .read (match t with | .x=>.y | .y=>.x | .orientation=>.orientation) (mirror l) (mirror r)

theorem mirrorMass {k : Nat} (p : Tree A k) (f : A→Int) : mass (mirror p) f = mass p f := by
  induction p with | leaf => rfl | read _ _ _ h j => simp only [mirror,mass,h,j]

-- Input lists are consumed oldest bit first. An empty tape has a default
-- bit only to totalize evaluation. The coupling theorem supplies enough bits.
def read {k : Nat} (p : Tree A k) (x y o : List Bool) : A :=
  match p with
  | .leaf a => a
  | .read .x l r => read (if x.headD false then r else l) x.tail y o
  | .read .y l r => read (if y.headD false then r else l) x y.tail o
  | .read .orientation l r => read (if o.headD false then r else l) x y o.tail

theorem scalarMass (k : Nat) (m : Int) (f : List Bool → Int) :
    wordMass k (fun x=>m*f x)=m*wordMass k f := by
  induction k generalizing f with
  | zero => rfl
  | succ n ih => simp only [wordMass,ih,Int.mul_add]

theorem cylinders {k : Nat} (p : Tree A k) (a b c : Nat) (f : A → Int) :
    wordMass (k+a) (fun x=>wordMass (k+b) (fun y=>wordMass (k+c) (fun o=>
      f (read p x y o)))) = 2^(2*k+a+b+c)*mass p f := by
  induction p generalizing a b c with
  | leaf v =>
    simp only [Nat.mul_zero,Nat.zero_add,read,mass,wordConst,Int.pow_add,Int.mul_assoc]
  | @read k t l r il ir =>
    cases t
    · rw [Nat.succ_add,wordMass]
      simp only [read,List.headD_cons,List.tail_cons,ite_true,ite_false,Bool.false_eq_true]
      rw [show k+1+b=k+(b+1) by omega,show k+1+c=k+(c+1) by omega,
        il a (b+1) (c+1),ir a (b+1) (c+1)]
      simp only [mass,Int.mul_add,show 2*(k+1)+a+b+c=2*k+a+(b+1)+(c+1) by omega]
    · rw [Nat.succ_add k b]
      simp only [wordMass,read,List.headD_cons,List.tail_cons,ite_true,ite_false,Bool.false_eq_true]
      rw [wordAdd,show k+1+a=k+(a+1) by omega,show k+1+c=k+(c+1) by omega,
        il (a+1) b (c+1),ir (a+1) b (c+1)]
      simp only [mass,Int.mul_add,show 2*(k+1)+a+b+c=2*k+(a+1)+b+(c+1) by omega]
    · rw [Nat.succ_add k c]
      simp only [wordMass,read,List.headD_cons,List.tail_cons,ite_true,ite_false,Bool.false_eq_true]
      simp only [wordAdd]
      rw [show k+1+a=k+(a+1) by omega,show k+1+b=k+(b+1) by omega,
        il (a+1) (b+1) c,ir (a+1) (b+1) c]
      simp only [mass,Int.mul_add,show 2*(k+1)+a+b+c=2*k+(a+1)+(b+1)+c by omega]
end Episodes
#print axioms Episodes.cylinders
