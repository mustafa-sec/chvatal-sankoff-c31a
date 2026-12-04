import Gather
namespace Encoding
open Strike
def word : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*word bs

theorem bitZero (b : Bool) (w : Nat) : (b.toNat+2*w).testBit 0 = b := by
  cases b <;> simp [Bool.toNat,Nat.testBit_eq_decide_div_mod_eq]

theorem half (b : Bool) (w : Nat) : (b.toNat+2*w)/2=w := by cases b <;> simp [Bool.toNat] <;> omega

theorem bitAt (v : List Bool) (j : Nat) (hj : j<v.length) :
    (word v).testBit j = v[j] := by
  induction v generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero => exact bitZero _ _
    | succ j => rw [Nat.testBit_add_one,word,half,ih j (by simpa using hj)]; rfl

theorem bound (w : List Bool) : word w<2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    have hb : b.toNat≤1 := by cases b <;> decide
    simp only [word,List.length_cons,Nat.pow_succ]
    omega

theorem appendBit (xs : List Bool) (b : Bool) :
    word (xs++[b]) = word xs + 2^xs.length*b.toNat := by
  induction xs with
  | nil => simp [word]
  | cons c cs ih =>
    simp only [List.cons_append,word,ih,List.length_cons,Nat.pow_succ]
    grind only

theorem scanLen (cells : List (Bool×Bool)) (b c : Bool) : (scan b c cells).length=cells.length := by
  induction cells generalizing c with
  | nil => rfl
  | cons h t ih => simp [scan,ih]

theorem scanX (cells : List (Bool×Bool)) (b c : Bool) :
    (scan b c cells).map Prod.fst=cells.map Prod.fst := by
  induction cells generalizing c with
  | nil => rfl
  | cons h t ih => simp [scan,ih]

theorem scanWord (cells : List (Bool×Bool)) (b c : Bool) (j e : Nat)
    (eqs : ∀ i (hi : i<cells.length), e.testBit (j+i) = (cells[i].1 == b)) :
    word ((scan b c cells).map Prod.snd) =
      Gather.address e j (word (cells.map Prod.snd)) c cells.length := by
  induction cells generalizing j c with
  | nil => cases c <;> rfl
  | cons h t ih =>
    have eb := eqs 0 (by simp)
    have next (i : Nat) (hi : i<t.length) : e.testBit (j+1+i)=(t[i].1==b) := by
      have hh := eqs (i+1) (by simpa using hi)
      change e.testBit (j+(i+1))=(t[i].1==b) at hh
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using hh
    simp only [Nat.add_zero,List.getElem_cons_zero] at eb
    simp only [scan,List.map_cons,word,List.length_cons,Gather.address,bitZero,half,eb,ih _ _ next]

end Encoding
#print axioms Encoding.scanWord
