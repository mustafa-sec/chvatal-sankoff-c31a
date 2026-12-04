import MaskLaws
namespace Gather
open Lanes
-- n remaining columns starting at j. Apply the lowest carry after all high-side transforms.
noncomputable def layers (eq row j : Nat) : Nat → Nat × Nat
  | 0 => (row,row)
  | n+1 =>
    let more := layers eq row (j+1) n
    Routing.selectPacked (2^j) (MaskLaws.low j) (full14 ^^^ MaskLaws.low j)
      more.1 more.2 (eq.testBit j)

def address (eq j s : Nat) (c : Bool) : Nat → Nat
  | 0 => s
  | n+1 =>
    let h := s.testBit 0
    let t := c || h || eq.testBit j
    (t && !c).toNat + 2 * address eq (j+1) (s/2) (t && !h) n

theorem bounds (lo j s n : Nat) (hl : lo<2^j) (hs : s<2^n) (size : j+n≤14) :
    lo+2^j*s<16384 := by
  have a := Nat.mul_le_mul_left (2^j) (show s+1≤2^n by omega)
  have b := Nat.pow_le_pow_right (n:=2) (by decide) size
  rw [Nat.pow_add] at b
  rw [Nat.mul_succ] at a
  change _ ≤ 16384 at b
  omega

theorem lowBit (lo j s : Nat) (hl : lo<2^j) :
    (lo+2^j*s).testBit j = s.testBit 0 := by
  rw [Nat.add_comm,Nat.testBit_mul_two_pow_add_eq,Nat.testBit_lt_two_pow hl]
  simp [Nat.testBit_eq_decide_div_mod_eq]

theorem read (eq row j n s lo : Nat) (c : Bool) (hl : lo<2^j) (hs : s<2^n) (size : j+n≤14) :
    digit (if c then (layers eq row j n).2 else (layers eq row j n).1) (lo+2^j*s) =
      digit row (lo+2^j*address eq j s c n) := by
  induction n generalizing j lo s c with
  | zero => cases c <;> rfl
  | succ n ih =>
    let e := eq.testBit j
    let h := s.testBit 0
    let t := c || h || e
    let u := (t && !c).toNat
    let nxt := t && !h
    have pp := Nat.two_pow_pos j
    have decomp : s = h.toNat+2*(s/2) := by
      dsimp [h]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.pow_zero,Nat.div_one]
      cases Nat.mod_two_eq_zero_or_one s <;> (rename_i he; simp [he]; omega)
    have us : u≤1 := by cases b : (t && !c) <;> simp [u,b]
    have small : lo+2^j*u<2^(j+1) := by
      rw [Nat.pow_succ]
      have a := Nat.mul_le_mul_left (2^j) us
      omega
    have more := ih (j+1) (s/2) (lo+2^j*u) nxt small
      (by rw [Nat.pow_succ] at hs; omega) (by omega)
    rw [Nat.pow_succ] at more
    rw [layers,MaskLaws.select _ _ _ _ _ _ (bounds _ _ _ _ hl hs size) (by omega),lowBit _ _ _ hl]
    change _ = digit row (lo+2^j*(u+2*address eq (j+1) (s/2) nxt n))
    rw [show lo+2^j*(u+2*address eq (j+1) (s/2) nxt n) =
        (lo+2^j*u)+(2^j*2)*address eq (j+1) (s/2) nxt n by grind only]
    rw [← more]
    change (if c then (if h then _ else _) else if e && !h then _ else _) = _
    have aligned := congrArg (fun z : Nat => lo+2^j*z) decomp
    simp only [Nat.mul_add,← Nat.mul_assoc] at aligned
    cases hc : c <;> cases hh : h <;> cases he : e <;>
      simp only [hc,hh,he,Bool.toNat,Bool.cond_true,Bool.cond_false,Bool.not_true,Bool.not_false,
        Bool.true_or,Bool.false_or,Bool.and_true,Bool.and_false,ite_true,ite_false,
        Bool.false_eq_true,t,u,nxt,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at * <;>
      congr 1 <;> omega
end Gather
#print axioms Gather.read
