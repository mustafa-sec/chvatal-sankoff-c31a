import Certified
import Trace
namespace Block
open Strike Machine Certified Episodes
noncomputable section
def fullX (s : Sized) (x : List Bool) := (s.val.cells.map Prod.fst).reverse++x
def fullY (s : Sized) (y : List Bool) := (s.val.head::s.val.tail).reverse++y
def grow (s : Sized) (x y : List Bool) (z : Nat) : (h : Nat) → Tree Pay h
  | 0 => .leaf ⟨z,(fullX s x).length,(fullY s y).length⟩
  | h+1 =>
    let a := takeX s
    let (u,v) := s.val.tapes a x y
    let next := fun b=>grow (step s a b) u v (z+s.val.r a) h
    .read (if a then .x else .y) (next false) (next true)

theorem nextFull (s : Sized) (a b : Bool) (x y : List Bool) :
    (fullX (step s a b) (s.val.tapes a x y).1,fullY (step s a b) (s.val.tapes a x y).2) =
      (if a then (b::fullX s x,fullY s y) else (fullX s x,b::fullY s y)) := by
  obtain ⟨⟨cs,j,ts⟩,hc,ht⟩ := s
  cases cs with
  | nil => simp at hc
  | cons c cs =>
    cases ts with
    | nil => simp at ht
    | cons t ts =>
      cases a <;> simp [step,fullX,fullY,State.tapes,State.next,State.pushY,Encoding.scanX,List.append_assoc]

theorem growGood (h : Nat) (s : Sized) (x y : List Bool) (z : Nat) (hf : Front x y s.val.cells z) :
    trace (grow s x y z h) (fullX s x) (fullY s y)
      (GoodAt (h+((fullX s x).length+(fullY s y).length))) := by
  induction h generalizing s x y z with
  | zero =>
    have hh := Hit.append (Hit.nil : Hit (s.val.cells.map Prod.fst).reverse (s.val.head::s.val.tail).reverse 0) hf.here
    exact ⟨rfl,rfl,(Nat.zero_add _).symm,by simpa only [fullX,fullY,Nat.zero_add] using hh⟩
  | succ h ih =>
    have go (b : Bool) := ih (advance s b) _ _ _ (stepFront s.val (takeX s) b hf)
    cases ha : takeX s with
    | true =>
      simp only [grow,ha,ite_true,trace]
      have nx (b : Bool) := nextFull s true b x y
      simp only [ite_true,Prod.mk.injEq] at nx
      simp only [advance,ha,(nx _).1,(nx _).2,List.length_cons] at go
      simpa only [Nat.succ_add,Nat.add_succ] using And.intro (go false) (go true)
    | false =>
      simp only [grow,ha,Bool.false_eq_true,ite_false,trace]
      have nx (b : Bool) := nextFull s false b x y
      simp only [Bool.false_eq_true,ite_false,Prod.mk.injEq] at nx
      simp only [advance,ha,(nx _).1,(nx _).2,List.length_cons] at go
      simpa only [Nat.succ_add,Nat.add_succ] using And.intro (go false) (go true)

def score (v : Pay) : Int := v.score
private theorem comb (D H V V0 V1 Z R A B : Int)
    (l : D*(H*6497+2*V0-2097152+16384*(Z+R))≤16384*A)
    (r : D*(H*6497+2*V1-2097152+16384*(Z+R))≤16384*B)
    (hb : D*(6497+2*V)≤D*(16384*R+V0+V1)) :
    D*2*((H+1)*6497+2*V-2097152+16384*Z)≤16384*(A+B) := by grind only
theorem growMass (h : Nat) (s : Sized) (x y : List Bool) (z : Nat) :
    2^h*((h:Int)*6497+2*potential s-2097152+16384*z) ≤
      16384*mass (grow s x y z h) score := by
  induction h generalizing s x y z with
  | zero =>
    have hv : val s<1048576 := Nat.mod_lt _ (by decide)
    simp only [grow,mass,score,Int.pow_zero,Int.one_mul,Int.natCast_zero,Int.zero_mul,Int.zero_add,potential]
    omega
  | succ h ih =>
    skip
    have l := ih (advance s false) (s.val.tapes (takeX s) x y).1 (s.val.tapes (takeX s) x y).2 (z+s.val.r (takeX s))
    have r := ih (advance s true) (s.val.tapes (takeX s) x y).1 (s.val.tapes (takeX s) x y).2 (z+s.val.r (takeX s))
    have hb := Int.mul_le_mul_of_nonneg_left (localDrift s) (Int.pow_nonneg (m:=h) (by decide : (0:Int)≤2))
    simp only [advance,Int.natCast_add] at l r
    simp only [advance,reward] at hb
    simp only [grow,mass,Int.pow_succ,Int.natCast_succ]
    exact comb _ _ _ _ _ _ _ _ _ l r hb


abbrev Bits (k : Nat) := {w : List Bool // w.length=k}
def put (b : Bool) (v : Bits k) : Bits (k+1) := ⟨b::v.val,by simp [v.property]⟩
def bits (src : Source) : (k : Nat)→Tree (Bits k) k
  | 0 => .leaf ⟨[],rfl⟩
  | k+1 => .read src (map (bits src k) (put false)) (map (bits src k) (put true))

theorem bitsX (k : Nat) (a b : List Bool) :
    trace (bits .x k) a b (fun u v z=>u=z.val.reverse++a ∧ v=b) := by
  induction k generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have branch (c : Bool) := ih (c::a)
    simp only [bits,trace,traceMap,put,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨branch false,branch true⟩

def initS (w : Bits 14) (j k : Bool) : Sized :=
  ⟨⟨w.val.map (fun b=>(b,false)),j,[k]⟩, by simp [w.property],rfl⟩
def start (h : Nat) (w : Bits 14) (j k : Bool) := grow (initS w j k) [] [] 0 h
def block (h : Nat) : Tree Pay ((h+2)+14) :=
  bind (bits .x 14) (fun w=> .read .y
    (.read .y (start h w false false) (start h w false true))
    (.read .y (start h w true false) (start h w true true)))

theorem valid (h : Nat) : Good (block h) (h+16) := by
  unfold Good block
  rw [traceBind]
  apply traceImp _ _ _ (bitsX 14 [] [])
  rintro a b w ⟨hx,hy⟩
  subst a; subst b
  have hh (j k : Bool) := growGood h (initS w j k) [] [] 0 (initFront w.val)
  simp [fullX,fullY,initS,List.map_map,Function.comp_def,w.property] at hh
  simpa only [trace,start,initS,List.append_nil] using hh

theorem bound (h : Nat) : 2^((h+2)+14)*((h:Int)*6497-2097152) ≤
    16384*mass (block h) score := by
  have base (w : Bits 14) (j k : Bool) : 2^h*((h:Int)*6497-2097152) ≤ 16384*mass (start h w j k) score := by
    have hr := growMass h (initS w j k) [] [] 0
    have vp : 0 ≤ potential (initS w j k) := Int.natCast_nonneg _
    have mul := Int.mul_le_mul_of_nonneg_left vp (Int.pow_nonneg (m:=h) (by decide : (0:Int)≤2))
    change _ ≤ 16384*mass (grow _ _ _ _ _) score
    simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero] at hr
    grind only
  let f := fun w:Bits 14=>mass (start h w false false) score+mass (start h w false true) score+
      (mass (start h w true false) score+mass (start h w true true) score)
  have weak (w : Bits 14) : 2^(h+2)*((h:Int)*6497-2097152) ≤ 16384*f w := by
    have a:=base w false false; have b:=base w false true
    have c:=base w true false; have d:=base w true true
    dsimp [f]; simp only [Int.pow_succ]; grind only
  have hh := monotone (bits .x 14) _ _ weak
  rw [constant] at hh
  have lin := linear (bits .x 14) f (fun _=>0) 16384 0
  simp only [constant,Int.mul_zero,Int.add_zero] at lin
  rw [lin] at hh
  simpa only [block,bindMass,mass,Int.pow_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using hh
end
end Block
#print axioms Block.valid
#print axioms Block.bound
