import CConvexGromov.Standard.SignedDistance.Basic

namespace CConvexGromov.Paper

open CConvexGromov.Standard.SignedDistance
open Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

/-- `[lem:R-normal-unique]` A unit vector with two-sided tangent balls at `p` is unique
(independently of the radii). -/
theorem lem_18_18_3 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Ω : Set F}
    {p ν ν' : F} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : IsOuterNormal Ω p ν r)
    (h' : IsOuterNormal Ω p ν' r') : ν = ν' := by
  have hdis : Disjoint (ball (p - r' • ν') r') (ball (p + r • ν) r) :=
    Set.disjoint_left.2 fun z hz hz' => h.2.1 hz' (subset_closure (h'.2.2 hz))
  have hd := (disjoint_ball_ball_iff hr' hr).1 hdis
  have e : dist (p - r' • ν') (p + r • ν) = ‖r' • ν' + r • ν‖ := by
    rw [dist_eq_norm, ← norm_neg]
    congr 1
    abel
  have hn : ‖r' • ν'‖ = r' := by
    rw [norm_smul, h'.1, mul_one, Real.norm_eq_abs, abs_of_pos hr']
  have key := eq_norm_smul_of_le_norm_add h.1 hr (u := r' • ν') (by rw [hn, ← e]; exact hd)
  rw [hn] at key
  exact (smul_right_injective F hr'.ne' key).symm

end CConvexGromov.Paper

