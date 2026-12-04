import Episodes
namespace Episodes
open Strike
structure Pay where
  score : Nat
  x : Nat
  y : Nat
def Pay.swap (v : Pay) : Pay := ⟨v.score,v.y,v.x⟩
def Pay.add (v w : Pay) : Pay := ⟨w.score+v.score,w.x+v.x,w.y+v.y⟩
def Pay.diff (v : Pay) : Int := (v.x:Int)-v.y

def trace {k : Nat} (p : Tree A k) (x y : List Bool) (f : List Bool→List Bool→A→Prop) : Prop :=
  match p with
  | .leaf v => f x y v
  | .read .x l r => trace l (false::x) y f ∧ trace r (true::x) y f
  | .read .y l r => trace l x (false::y) f ∧ trace r x (true::y) f
  | .read .orientation l r => trace l x y f ∧ trace r x y f

theorem traceImp {k : Nat} (p : Tree A k) (x y : List Bool) {f g : List Bool→List Bool→A→Prop}
    (h : trace p x y f) (imp : ∀ a b z, f a b z → g a b z) : trace p x y g := by
  induction p generalizing x y with
  | leaf z => exact imp x y z h
  | read t l r il ir => cases t <;> exact ⟨il _ _ h.1,ir _ _ h.2⟩

theorem traceMap {k : Nat} (p : Tree A k) (f : A→B) (x y : List Bool) (g : List Bool→List Bool→B→Prop) :
    trace (map p f) x y g ↔ trace p x y (fun a b z=>g a b (f z)) := by
  induction p generalizing x y with
  | leaf => rfl
  | read t l r il ir => cases t <;> simp only [map,trace,il,ir]

theorem traceOffset {k : Nat} (p : Tree A k) (x y a b : List Bool) (g : List Bool→List Bool→A→Prop) :
    trace p (x++a) (y++b) g ↔ trace p x y (fun u v z=>g (u++a) (v++b) z) := by
  induction p generalizing x y with
  | leaf => rfl
  | read t l r il ir =>
    cases t <;> simp only [trace, ← List.cons_append,il,ir]

theorem traceMirror {k : Nat} (p : Tree A k) (x y : List Bool) (g : List Bool→List Bool→A→Prop) :
    trace (mirror p) x y g ↔ trace p y x (fun a b z=>g b a z) := by
  induction p generalizing x y with
  | leaf => rfl
  | read t l r il ir => cases t <;> simp only [mirror,trace,il,ir]

theorem traceBind {k m : Nat} (p : Tree A k) (f : A→Tree B m) (x y : List Bool) (g : List Bool→List Bool→B→Prop) :
    trace (bind p f) x y g ↔ trace p x y (fun a b z=>trace (f z) a b g) := by
  induction p generalizing x y with
  | leaf => rfl
  | read t l r il ir => cases t <;> simp only [bind,trace,il,ir]

def GoodAt (L : Nat) (x y : List Bool) (v : Pay) := v.x=x.length ∧ v.y=y.length ∧ v.x+v.y=L ∧ Hit x y v.score
def Good {k : Nat} (p : Tree Pay k) (L : Nat) := trace p [] [] (GoodAt L)
def sym {k : Nat} (p : Tree Pay k) := Tree.read .orientation p (map (mirror p) Pay.swap)

theorem goodSym {k L : Nat} {p : Tree Pay k} (h : Good p L) : Good (sym p) L := by
  refine ⟨h,?_⟩
  rw [traceMap,traceMirror]
  apply traceImp _ _ _ h
  rintro a b z ⟨hx,hy,hs,hit⟩
  exact ⟨hy,hx,by simpa [Pay.swap,Nat.add_comm] using hs,hit.swap⟩

def reps {k : Nat} (p : Tree Pay k) : (m : Nat) → Tree Pay (k*m)
  | 0 => .leaf ⟨0,0,0⟩
  | m+1 => bind p (fun z=>map (reps p m) (Pay.add z))

theorem goodReps {k L : Nat} {p : Tree Pay k} (h : Good p L) (m : Nat) : Good (reps p m) (L*m) := by
  induction m with
  | zero => exact ⟨rfl,rfl,rfl,.nil⟩
  | succ m ih =>
    change trace (bind p _) [] [] _
    rw [traceBind]
    apply traceImp _ _ _ h
    rintro a b z ⟨hx,hy,hs,hit⟩
    rw [traceMap,← List.nil_append a,← List.nil_append b,traceOffset]
    apply traceImp _ _ _ ih
    rintro c d w ⟨cx,dy,ws,hh⟩
    exact ⟨by simp [Pay.add,hx,cx],by simp [Pay.add,hy,dy],
      by simp only [Pay.add,Nat.mul_succ]; omega,hh.append hit⟩

theorem massOn {k : Nat} (p : Tree A k) (x y : List Bool) (f g : A→Int)
    (h : trace p x y (fun _ _ z=>f z≤g z)) : mass p f ≤ mass p g := by
  induction p generalizing x y with
  | leaf => exact h
  | read t l r il ir => cases t <;> exact Int.add_le_add (il _ _ h.1) (ir _ _ h.2)

end Episodes
