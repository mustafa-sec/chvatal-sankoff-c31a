import CertState
import Encoding
namespace Machine
open Strike Encoding Cert
abbrev Sized := {s : State // s.cells.length=14 ∧ s.tail.length=1}
def xs (s : State) := word (s.cells.map Prod.fst)
def profile (s : State) := word (s.cells.map Prod.snd)
def queue (s : State) := word (s.head::s.tail)
noncomputable def val (s : Sized) := V (xs s.val) (queue s.val) (profile s.val)
noncomputable def takeX (s : Sized) : Bool :=
  decide (Y (xs s.val) (queue s.val) (profile s.val) ≤ X (xs s.val) (queue s.val) (profile s.val))

theorem nextSize (s : Sized) (a b : Bool) :
    (s.val.next a b).cells.length=14 ∧ (s.val.next a b).tail.length=1 := by
  obtain ⟨⟨cs,h,ts⟩,hc,ht⟩ := s
  cases cs with
  | nil => simp at hc
  | cons c cs =>
    cases ts with
    | nil => simp at ht
    | cons t ts =>
      have w : cs.length=13 := by simpa using hc
      have t0 : ts=[] := by simpa using ht
      subst ts
      cases a <;> simp [State.next,State.pushY,scanLen,w]

def step (s : Sized) (a b : Bool) : Sized := ⟨s.val.next a b,nextSize s a b⟩

theorem sizes (s : Sized) : xs s.val<16384 ∧ queue s.val<4 ∧ profile s.val<16384 := by
  have x := bound (s.val.cells.map Prod.fst)
  have g := bound (s.val.cells.map Prod.snd)
  have y := bound (s.val.head::s.val.tail)
  simpa [xs,profile,queue,List.length_map,s.property.1,s.property.2] using And.intro x (And.intro y g)

theorem fitBit (s : Sized) (i : Nat) (hi : i<s.val.cells.length) :
    (E (xs s.val) (queue s.val)).testBit (0+i) = (s.val.cells[i].1 == s.val.head) := by
  have hx := (sizes s).1
  have get : (xs s.val).testBit i = s.val.cells[i].1 := by
    unfold xs
    rw [bitAt _ i (by simpa using hi)]
    exact List.getElem_map Prod.fst
  have even : queue s.val % 2=s.val.head.toNat := by
    unfold queue
    rw [word,Nat.add_mul_mod_self_left]
    cases s.val.head <;> rfl
  have hh : i<14 := by rwa [← s.property.1]
  simp only [E,even,Nat.zero_add]
  cases b : s.val.head
  · simp only [Bool.toNat_false,ite_true]
    rw [show 16383-xs s.val=2^14-(xs s.val+1) by change 16383-xs s.val=16384-(xs s.val+1); omega]
    rw [Nat.testBit_two_pow_sub_succ hx,get]
    cases s.val.cells[i].1 <;> simp [hh]
  · simp [get]

theorem nextVX (s : Sized) (b : Bool) :
    val (step s true b)=V ((xs s.val)/2+8192*b.toNat) (queue s.val) ((profile s.val)/2) := by
  obtain ⟨⟨cs,h,ts⟩,hc,ht⟩ := s
  cases cs with
  | nil => simp at hc
  | cons c cs =>
    have width : cs.length=13 := by simpa using hc
    simp [val,step,State.next,xs,profile,queue,List.map_append,appendBit,word,half,width]

theorem nextVY (s : Sized) (b : Bool) :
    val (step s false b)=V (xs s.val) ((queue s.val)/2+2*b.toNat)
        (nextY (xs s.val) (queue s.val) (profile s.val)) := by
  have sc := scanWord s.val.cells s.val.head false 0 _ (fitBit s)
  rw [s.property.1] at sc
  obtain ⟨⟨cs,h,ts⟩,hc,ht⟩ := s
  cases ts with
  | nil => simp at ht
  | cons t ts =>
    obtain rfl : ts=[] := by simpa using ht
    simp only [xs,profile,queue] at sc
    simp only [val,step,State.next,State.pushY,xs,profile,queue,scanX,nextY,word,half,
      List.nil_append,List.cons_append,List.append_nil,Nat.mul_zero,Nat.add_zero] at *
    rw [sc]

theorem rewardX (s : Sized) : s.val.r true = ((profile s.val).testBit 0).toNat := by
  obtain ⟨⟨cs,h,ts⟩,hc,ht⟩ := s
  cases cs with
  | nil => simp at hc
  | cons c cs =>
    change c.2.toNat = ((c.2.toNat+2*word (cs.map Prod.snd)).testBit 0).toNat
    rw [bitZero]

theorem localBound (rows : ∀ r, r<32768 → passed r) (s : Sized) :
    2*val s+6497 ≤ 16384*s.val.r (takeX s) + val (step s (takeX s) false)+val (step s (takeX s) true) := by
  have h := allStates rows _ _ _ (sizes s).1 (sizes s).2.1 (sizes s).2.2
  by_cases hxy : Y (xs s.val) (queue s.val) (profile s.val) ≤ X (xs s.val) (queue s.val) (profile s.val)
  · simp only [takeX,hxy,decide_true,nextVX,rewardX,Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    rw [Nat.max_eq_left hxy] at h
    unfold X at h
    rw [Nat.add_comm 8192 _] at h
    unfold val
    omega
  · simp only [takeX,decide_eq_false hxy,nextVY,State.r,Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.zero_add]
    rw [Nat.max_eq_right (by omega)] at h
    unfold Y at h
    rw [Nat.add_comm 2 (_ / 2)] at h
    exact h

end Machine
#print axioms Machine.localBound
