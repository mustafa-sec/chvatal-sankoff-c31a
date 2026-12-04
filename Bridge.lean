import Witness

namespace Strike
-- Sum over all binary words of length n. Each summand has mass 2^(-n).
def wordMass : Nat → (List Bool → Int) → Int
  | 0, f => f []
  | n+1,f => wordMass n (fun w => f (false::w)) + wordMass n (fun w => f (true::w))

theorem wordConst (n : Nat) (c : Int) : wordMass n (fun _ => c) = 2^n*c := by
  induction n with
  | zero => simp [wordMass]
  | succ n ih => simp only [wordMass,ih,Int.pow_succ]; grind

theorem wordAdd (n : Nat) (f g : List Bool → Int) :
    wordMass n (fun w => f w+g w) = wordMass n f+wordMass n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [wordMass]
    rw [ih (fun w => f (false::w)) (fun w => g (false::w)),
        ih (fun w => f (true::w)) (fun w => g (true::w))]
    omega

def readAdaptive {S : Type} (which : S → Bool) (step : S → Bool → S) :
    Nat → S → List Bool → List Bool → S
  | 0,s,_,_ => s
  | n+1,s,x,y =>
    if which s then readAdaptive which step n (step s (x.headD false)) x.tail y
    else readAdaptive which step n (step s (y.headD false)) x y.tail

-- The default bit for exhausted tapes in the total function is unreachable:
-- both supplied words have at least n bits. This identity proves the exact
-- stopped-prefix coupling for *every* state-dependent nonanticipating chooser.
theorem cylinderLaw {S : Type} (which : S → Bool) (step : S → Bool → S) (f : S → Int)
    (n a b : Nat) (s : S) :
    wordMass (n+a) (fun x => wordMass (n+b) (fun y =>
      f (readAdaptive which step n s x y))) = 2^(n+a+b)*sumTree step f n s := by
  induction n generalizing a b s with
  | zero =>
    simp only [Nat.zero_add,readAdaptive,sumTree,wordConst,Int.pow_add,Int.mul_assoc]
  | succ n ih =>
    cases h : which s with
    | true =>
      rw [Nat.succ_add,wordMass]
      simp only [readAdaptive,h,ite_true,List.headD_cons,List.tail_cons]
      rw [show n+1+b=n+(b+1) by omega,ih a (b+1) (step s false),ih a (b+1) (step s true)]
      rw [show (n+a).succ+b=n+a+(b+1) by omega]
      simp only [sumTree,Int.mul_add]
    | false =>
      rw [Nat.succ_add n b]
      simp only [wordMass,readAdaptive,h,Bool.false_eq_true,ite_false,List.headD_cons,List.tail_cons]
      rw [wordAdd,show n+1+a=n+(a+1) by omega,ih (a+1) b (step s false),ih (a+1) b (step s true)]
      simp only [sumTree,Int.mul_add]

end Strike
#print axioms Strike.cylinderLaw

namespace Strike
-- Exact rational lower-bound convention for a superadditive sequence of
-- expected scores: every rational cut below p/q is exceeded at a finite n.
-- The analytic passage to the standard limit uses the elementary blocking
-- argument in BRIDGE.md. No real arithmetic library is imported.
def LowerCut (num den : Nat → Nat) (p q : Nat) : Prop :=
  ∀ a b : Nat, a*q < b*p → ∃ n, a*den n < b*num n

-- Isolate the two limiting choices in the pencil-and-paper bridge.
-- H and t are chosen explicitly below from the requested rational cut.
-- The hypothesis is the cross-multiplied finite-n estimate (one choice
-- of n per block configuration). It does not assume existence of the limit.
theorem cutsOfFiniteBounds (num den : Nat → Nat) (p q overhead osc : Nat)
    (_hq : 0 < q) (dpos : ∀ n, 0 < den n)
    (finite : ∀ H t : Nat, H>0 → t>0 → ∃ n,
      (p*H*t)*den n ≤ (q*(H+overhead)*t)*num n +
        (2*osc*t+q*(H+overhead))*den n) :
    LowerCut num den p q := by
  intro a b cut
  let H := b*(2*osc+a*q*overhead+1)+a*q*overhead+1
  let t := b*q*(H+overhead)+1
  have hH : H>0 := by dsimp [H]; omega
  have ht : t>0 := by dsimp [t]; omega
  obtain ⟨n,hn⟩ := finite H t hH ht
  refine ⟨n,?_⟩
  have prod := Nat.mul_le_mul_right H (show a*q+1 ≤ b*p by omega)
  have gain : a*q*(H+overhead)+2*b*osc+1 ≤ b*p*H := by
    dsimp [H] at *
    grind only
  have scaled := Nat.mul_le_mul_right t gain
  have positive : a*(q*(H+overhead)*t) + b*(2*osc*t+q*(H+overhead)) < b*(p*H*t) := by
    have tEq : b*q*(H+overhead)+1 = t := rfl
    grind only
  apply Classical.byContradiction
  intro bad
  have weak : b*num n ≤ a*den n := by omega
  have h₁ := Nat.mul_le_mul_right b hn
  have h₂ := Nat.mul_le_mul_left (q*(H+overhead)*t) weak
  have h₃ := Nat.mul_lt_mul_of_pos_right positive (dpos n)
  grind only

end Strike
#print axioms Strike.cutsOfFiniteBounds
