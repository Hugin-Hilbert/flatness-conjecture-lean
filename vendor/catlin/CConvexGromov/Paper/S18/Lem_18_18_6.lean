import CConvexGromov.Paper.S18.Lem_18_18_1
import CConvexGromov.Paper.S18.Lem_18_18_2

namespace CConvexGromov.Paper

open CConvexGromov.Standard.SignedDistance
open Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

/-- `[lem:R-grad]` Where the signed distance is differentiable on the normal line through a
boundary point with two-sided tangent balls, its derivative is the inner product with the
outer normal. -/
theorem lem_18_18_6 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} (hΩ : IsOpen Ω) {y ν : F} {r s : ℝ}
    (hy : y ∈ frontier Ω) (hν : IsOuterNormal Ω y ν r) (hs : |s| < r)
    (hd : DifferentiableAt ℝ (sdist Ω) (y + s • ν)) :
    fderiv ℝ (sdist Ω) (y + s • ν) = innerSL ℝ ν := by
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ (sdist Ω) (y + s • ν) := ⟨_, rfl⟩
  rw [← hA]
  have hline : HasDerivAt (fun h : ℝ => (y + s • ν) + h • ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add (y + s • ν)
  have hA' : HasFDerivAt (sdist Ω) A ((y + s • ν) + (0 : ℝ) • ν) := by
    rw [zero_smul, add_zero, hA]
    exact hd.hasFDerivAt
  have h1 : HasDerivAt (fun h : ℝ => sdist Ω ((y + s • ν) + h • ν)) (A ν) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun h : ℝ => (y + s • ν) + h • ν) 0 hA' hline
  have h2 : HasDerivAt (fun h : ℝ => s + h) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add s
  have hev : (fun h : ℝ => sdist Ω ((y + s • ν) + h • ν)) =ᶠ[𝓝 0] fun h => s + h := by
    have hc : ContinuousAt (fun h : ℝ => |s + h|) 0 := by fun_prop
    have : ∀ᶠ h : ℝ in 𝓝 0, |s + h| < r :=
      hc.eventually (gt_mem_nhds (by simpa using hs))
    filter_upwards [this] with h hh
    rw [add_assoc, ← add_smul]
    exact lem_18_18_2 hΩ hy hν hh
  have hAν : A ν = 1 := h1.unique (h2.congr_of_eventuallyEq hev)
  have hnorm : ‖A‖ ≤ 1 := by
    have := norm_fderiv_le_of_lipschitz ℝ (lem_18_18_1 Ω) (x₀ := y + s • ν)
    rw [← hA] at this
    simpa using this
  have hg1 : ⟪gradVec A, ν⟫ = 1 := by rw [inner_gradVec, hAν]
  have hg2 : ‖gradVec A‖ ≤ 1 := by rw [norm_gradVec]; exact hnorm
  have hg : gradVec A = ν := by
    have h4 : ‖gradVec A - ν‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hg1, hν.1]
      nlinarith [norm_nonneg (gradVec A)]
    have h5 : ‖gradVec A - ν‖ = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp h5)
  ext w
  rw [innerSL_apply_apply, ← hg, inner_gradVec]

end CConvexGromov.Paper

