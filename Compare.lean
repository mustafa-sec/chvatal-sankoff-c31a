import Scalar
namespace Compare
open Lanes Layout Scalar
attribute [local irreducible] Lanes.pack
theorem sumAny (a b n i : Nat) (hi : i<n) (bound : ∀ j<n,digit a j+digit b j<base) :
    digit (a+b) i=digit a i+digit b i := by
  have e : a+b=pack n (digit a)+pack n (digit b)+base^n*(a/base^n+b/base^n) := by
    have a' := reconstruct a n
    have b' := reconstruct b n
    rw [Nat.mul_add]
    omega
  rw [e,summandLow _ _ _ _ hi,add,unpack _ _ _ hi bound]

theorem spreadAll (v i : Nat) (hi : i<n) :
    let a := Spread.stages v 0 13
    digit (a ||| (a <<< 20)) i = digit v (i/2) := by
  intro a
  rw [digitOr, show 20=20*1 by decide,digitL]
  have even (z : Nat) (hz : z<8192) : digit a (2*z)=digit v z := by
    simpa [a] using Spread.read v 0 13 z 0 (by decide) hz (by decide)
  have odd (z : Nat) (hz : z%2=1) : digit a z=0 := by
    apply Spread.zeroAt _ _ _ _ (by decide)
    simpa [Nat.testBit_eq_decide_div_mod_eq] using hz
  change i<16384 at hi
  rcases Nat.mod_two_eq_zero_or_one i with he|ho
  · rw [show i=2*(i/2) by omega] at ⊢
    rw [even _ (by omega)]
    split
    next h => rw [odd _ (by omega),Nat.or_zero]; congr 1; omega
    next => simp
  · have h : 1≤i := by omega
    rw [ite_eq_left h,odd i ho,Nat.zero_or,show i-1=2*(i/2) by omega,even _ (by omega)]

theorem addressBound (eq j s n : Nat) (c : Bool) (hs : s<2^n) :
    Gather.address eq j s c n < 2^n := by
  induction n generalizing j s c with
  | zero => exact hs
  | succ n ih =>
    rw [Nat.pow_succ] at hs ⊢
    simp only [Gather.address]
    have h := ih (j+1) (s/2) ((c || s.testBit 0 || eq.testBit j) && !(s.testBit 0)) (by omega)
    have single (v : Bool) : v.toNat≤1 := by cases v <;> decide
    have b := single ((c || s.testBit 0 || eq.testBit j) && !c)
    omega

theorem yy (eq row i : Nat) (hi : i<n) :
    digit (Gather.layers eq row 0 14).1 i = digit row (Gather.address eq 0 i false 14) := by
  simpa using Gather.read eq row 0 14 i 0 false (by decide) hi (by decide)

noncomputable def oddOnes := ones14 &&& (full14 ^^^ MaskLaws.low 0)
theorem oddAt (i : Nat) (hi : i<n) : digit oddOnes i = (i.testBit 0).toNat := by
  have one : digit ones14 i=1 := by rw [← ones,unpack _ _ _ hi (fun _ _=>by decide)]
  rw [oddOnes,Routing.masked ones14 _ i (i.testBit 0) (by rw [MaskLaws.highDigit _ _ (by decide)]; simp [hi]),one]
  cases i.testBit 0 <;> rfl

theorem bonus (i : Nat) (hi : i<n) : digit (16384*oddOnes) i=16384*(i.testBit 0).toNat := by
  have supp : oddOnes < base^n :=
    Nat.lt_of_le_of_lt Nat.and_le_left (ones ▸ packLt n (fun _=>1) (fun _ _=>by decide))
  have e : 16384*oddOnes = pack n (fun j => 16384*digit oddOnes j) :=
    (congrArg (16384*·) (exactPack _ _ supp).symm).trans (mul _ _ _)
  rw [e,unpack _ _ _ hi,oddAt _ hi]
  intro j hj
  rw [oddAt _ hj]
  cases j.testBit 0 <;> decide

theorem guardAny (x y : Nat) (t : Nat → Nat)
    (hx : ∀ i<n,digit x i<guard) (hy : ∀ i<n,digit y i<guard) (ht : ∀ i<n,t i<guard)
    (pass : let g := pack n (fun _=>guard)
            (((g+x-pack n t) ||| (g+y-pack n t)) &&& g) = g) :
    ∀ i<n, t i≤max (digit x i) (digit y i) := by
  intro i hi
  let g := pack n (fun _=>guard)
  have gt : pack n t ≤ g := packMono n _ _ (fun j hj=>Nat.le_of_lt (ht j hj))
  have one (v : Nat) (hv : ∀ j<n,digit v j<guard) :
      (g+v-pack n t).testBit (20*i+19) = (guard+digit v i-t i).testBit 19 := by
    have r := reconstruct v n
    have e : g+v-pack n t = (g+pack n (digit v)-pack n t)+base^n*(v/base^n) := by omega
    rw [e,← digitBit _ i _ (by decide),summandLow _ _ _ _ hi]
    dsimp only [g]
    rw [add,sub _ _ _ (fun j hj=>by have := ht j hj; omega),unpack _ _ _ hi]
    intro j hj
    have b := hv j hj
    change digit v j<524288 at b
    change 524288+digit v j-t j<1048576
    omega
  have flag : g.testBit (20*i+19)=true := by
    rw [← digitBit _ i _ (by decide),unpack _ _ _ hi (fun _ _=>by decide)]
    decide
  have h := congrArg (fun z : Nat => z.testBit (20*i+19)) pass
  change (((g+x-pack n t) ||| (g+y-pack n t)) &&& g).testBit (20*i+19) = g.testBit (20*i+19) at h
  simp only [Nat.testBit_and,Nat.testBit_or,flag,Bool.and_true,one x hx,one y hy] at h
  exact (scalarGuard _ _ _ (hx i hi) (hy i hi) (ht i hi)).mp h
end Compare
