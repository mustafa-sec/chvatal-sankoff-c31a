import LCS
namespace Strike
-- Ordinary (possibly noncontiguous) subsequences in both tapes.
theorem Hit.ofSublist {z x y : List Bool} (a : z.Sublist x) (b : z.Sublist y) :
    Hit x y z.length := by
  cases a with
  | slnil => exact .nil
  | cons _ shorter => exact .xskip (Hit.ofSublist shorter b)
  | cons_cons _ shorter =>
    cases b with
    | cons _ tail => exact .yskip (Hit.ofSublist (.cons_cons _ shorter) tail)
    | cons_cons _ tail => exact .take (Hit.ofSublist shorter tail)
termination_by x.length+y.length
decreasing_by all_goals simp_all <;> omega

theorem optimum (x y : List Bool) :
    (∃ z : List Bool, z.length=lcs x y ∧ z.Sublist x ∧ z.Sublist y) ∧
    (∀ z : List Bool, z.Sublist x → z.Sublist y → z.length≤lcs x y) :=
  ⟨(attained x y).subsequence,fun _ hx hy=>(Hit.ofSublist hx hy).leLcs⟩
end Strike
#print axioms Strike.optimum
