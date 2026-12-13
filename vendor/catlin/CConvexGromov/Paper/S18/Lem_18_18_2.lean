import CConvexGromov.Standard.SignedDistance.Basic

namespace CConvexGromov.Paper

open CConvexGromov.Standard.SignedDistance
open Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

/-- `[lem:R-ray]` Along the normal line through a boundary point `p` with two-sided tangent balls
of radius `r`, the signed distance of `p + t ν` is `t` for `|t| < r`. -/
theorem lem_18_18_2 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Ω : Set F}
    (hΩ : IsOpen Ω) {p ν : F} {r : ℝ} (hp : p ∈ frontier Ω) (hν : IsOuterNormal Ω p ν r)
    {t : ℝ} (ht : |t| < r) : sdist Ω (p + t • ν) = t := by
  obtain ⟨h1, hout, hin⟩ := hν
  have hpt : dist (p + t • ν) p = |t| := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_eq_abs]
  have hle : infDist (p + t • ν) (frontier Ω) ≤ |t| := hpt ▸ infDist_le_dist_of_mem hp
  have hlt := abs_lt.1 ht
  rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
  · have hc : dist (p + t • ν) (p - r • ν) = t + r := by
      rw [dist_eq_norm, show p + t • ν - (p - r • ν) = (t + r) • ν by rw [add_smul]; abel,
        norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hx : p + t • ν ∈ Ω := hin (by rw [mem_ball, hc]; linarith)
    rw [sdist_of_mem (subset_closure hx)]
    have hge : -t ≤ infDist (p + t • ν) (frontier Ω) := by
      refine (le_infDist ⟨p, hp⟩).2 fun q hq => ?_
      have hqΩ : q ∉ Ω := by
        rw [hΩ.frontier_eq] at hq
        exact hq.2
      have hq' : q ∉ ball (p - r • ν) r := fun h => hqΩ (hin h)
      rw [mem_ball, not_lt] at hq'
      have := dist_triangle q (p + t • ν) (p - r • ν)
      rw [dist_comm q (p + t • ν)] at this
      linarith
    rw [abs_of_neg ht0] at hle
    linarith
  · subst ht0
    rw [zero_smul, add_zero, sdist_of_mem (frontier_subset_closure hp), infDist_zero_of_mem hp,
      neg_zero]
  · have hc : dist (p + t • ν) (p + r • ν) = r - t := by
      rw [dist_eq_norm, show p + t • ν - (p + r • ν) = (t - r) • ν by rw [sub_smul]; abel,
        norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    have hx : p + t • ν ∉ closure Ω := hout (by rw [mem_ball, hc]; linarith)
    rw [sdist_of_notMem hx]
    have hge : t ≤ infDist (p + t • ν) (frontier Ω) := by
      refine (le_infDist ⟨p, hp⟩).2 fun q hq => ?_
      have hq' : q ∉ ball (p + r • ν) r := fun h => hout h (frontier_subset_closure hq)
      rw [mem_ball, not_lt] at hq'
      have := dist_triangle q (p + t • ν) (p + r • ν)
      rw [dist_comm q (p + t • ν)] at this
      linarith
    rw [abs_of_pos ht0] at hle
    linarith

end CConvexGromov.Paper

