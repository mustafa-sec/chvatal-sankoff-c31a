import Gather
namespace Spread
open Lanes
noncomputable def stages (v j : Nat) : Nat → Nat
  | 0 => v &&& MaskLaws.low j
  | n+1 =>
    let prev := stages v (j+1) n
    (prev ||| (prev <<< (20*2^j))) &&& MaskLaws.low j

theorem zeroAt (v j n i : Nat) (hj : j<14) (h : i.testBit j=true) :
    digit (stages v j n) i = 0 := by
  cases n <;> simp [stages,digitAnd,MaskLaws.lowDigit i j hj,h]

theorem maskEven (v j n s lo : Nat) (hl : lo<2^j) (hs : s<2^n) (size : j+n=13) :
    digit (v &&& MaskLaws.low j) (lo+2^j*(2*s)) = digit v (lo+2^j*(2*s)) := by
  have small : lo+2^j*(2*s)<16384 :=
    Gather.bounds _ _ _ (n+1) hl (by rw [Nat.pow_succ]; omega) (by omega)
  have bit : (lo+2^j*(2*s)).testBit j=false := by
    rw [Gather.lowBit _ _ _ hl,Nat.testBit_eq_decide_div_mod_eq]; simp
  have low : digit (MaskLaws.low j) (lo+2^j*(2*s)) = base-1 := by
    simp [MaskLaws.lowDigit (lo+2^j*(2*s)) j (by omega),small,bit]
  exact Routing.masked _ _ _ true low

theorem read (v j n s lo : Nat) (hl : lo<2^j) (hs : s<2^n) (size : j+n=13) :
    digit (stages v j n) (lo+2^j*(2*s)) = digit v (lo+2^j*s) := by
  induction n generalizing j s lo with
  | zero =>
    have : s=0 := by simpa using hs
    subst s
    simpa [stages] using maskEven v j 0 0 lo hl (by decide) size
  | succ n ih =>
    let u := s/2
    let d := stages v (j+1) n
    have hu : u<2^n := by dsimp [u]; rw [Nat.pow_succ] at hs; omega
    have hp := Nat.two_pow_pos j
    have sp : j+1+n=13 := by omega
    have hll : lo<2^(j+1) := by rw [Nat.pow_succ]; omega
    have hlh : lo+2^j<2^(j+1) := by rw [Nat.pow_succ]; omega
    rw [stages,maskEven _ _ _ _ _ hl hs size,digitOr,digitL]
    change (digit d _ ||| (if _ then digit d _ else 0)) = _
    rcases Nat.mod_two_eq_zero_or_one s with even|odd
    · have ss : s=2*u := by dsimp [u]; omega
      have idx : lo+2^j*(2*s) = lo+2^(j+1)*(2*u) := by rw [ss,Nat.pow_succ]; grind only
      have tgt : lo+2^j*s = lo+2^(j+1)*u := by rw [ss,Nat.pow_succ]; grind only
      have left := ih (j+1) u lo hll hu sp
      rw [idx,tgt,left]
      split
      next ok =>
        have upos : 0<u := by
          apply Classical.byContradiction
          intro hu0
          have uz : u=0 := by omega
          rw [uz] at ok
          simp only [Nat.mul_zero,Nat.add_zero] at ok
          omega
        have hm : lo+2^(j+1)*(2*u)-2^j = (lo+2^j)+2^(j+1)*(2*(u-1)+1) := by
          have he : u=(u-1)+1 := by omega
          have hh := congrArg (fun x => lo+2^(j+1)*(2*x)) he
          simp only [Nat.mul_add,Nat.mul_one,Nat.pow_succ] at hh ⊢
          omega
        rw [hm]
        have hb : ((lo+2^j)+2^(j+1)*(2*(u-1)+1)).testBit (j+1) = true := by
          rw [Gather.lowBit _ _ _ hlh,Nat.testBit_eq_decide_div_mod_eq]; simp
        rw [zeroAt _ _ _ _ (by omega) hb,Nat.or_zero]
      next => simp
    · have ss : s=2*u+1 := by dsimp [u]; omega
      have idx : lo+2^j*(2*s) = lo+2^(j+1)*(2*u+1) := by rw [ss,Nat.pow_succ]; grind only
      have back : lo+2^j*(2*s)-2^j = (lo+2^j)+2^(j+1)*(2*u) := by
        have hh : lo+2^j*(2*s) = ((lo+2^j)+2^(j+1)*(2*u))+2^j := by rw [ss,Nat.pow_succ]; grind only
        rw [hh,Nat.add_sub_cancel]
      have tgt : lo+2^j*s = (lo+2^j)+2^(j+1)*u := by rw [ss,Nat.pow_succ]; grind only
      have ok : 2^j≤lo+2^j*(2*s) := by
        have := Nat.mul_le_mul_left (2^j) (show 1≤2*s by omega)
        simpa using Nat.le_trans this (Nat.le_add_left _ _)
      have hb : (lo+2^(j+1)*(2*u+1)).testBit (j+1) = true := by
        rw [Gather.lowBit _ _ _ hll,Nat.testBit_eq_decide_div_mod_eq]; simp
      rw [ite_eq_left ok,back,idx,tgt,zeroAt _ _ _ _ (by omega) hb,Nat.zero_or]
      exact ih (j+1) u (lo+2^j) hlh hu sp
end Spread
#print axioms Spread.read
