import CConvexGromov.Standard.Mkh.PartEChart

/-!
# The coefficient field of a normal chart (Part E, first half of `lem:R-transfer-laplace`)
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section ChartBHelpers

variable {ρ : E → ℝ} {p e : E} {c₀ r : ℝ} {Φ : E ≃ₜ E}

omit [FiniteDimensional ℝ E] in
/-- `y ↦ DΦ(Φ⁻¹ y)` is smooth. -/
private theorem contDiff_fderiv_comp_symm (hΦ : IsNormalChart ρ p e c₀ r Φ) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ Φ (Φ.symm y)) :=
  (hΦ.smooth.fderiv_right (by simp)).comp hΦ.smooth_symm

omit [FiniteDimensional ℝ E] in
private theorem chartJ_eq_inner (hΦ : IsNormalChart ρ p e c₀ r Φ) (y : E) :
    chartJ Φ y = (inner ℝ (fderiv ℝ Φ (Φ.symm y) e) e)⁻¹ := by
  rw [chartJ, hΦ.det_eq]

omit [FiniteDimensional ℝ E] in
/-- The Jacobian factor is smooth. -/
private theorem contDiff_chartJ (hΦ : IsNormalChart ρ p e c₀ r Φ) :
    ContDiff ℝ ∞ (chartJ Φ) := by
  have h : chartJ Φ = fun y => (inner ℝ (fderiv ℝ Φ (Φ.symm y) e) e)⁻¹ :=
    funext (chartJ_eq_inner hΦ)
  rw [h]
  refine ContDiff.inv ?_ ?_
  · exact ((contDiff_fderiv_comp_symm hΦ).clm_apply contDiff_const).inner ℝ contDiff_const
  · intro y
    rw [← hΦ.det_eq]
    have := hΦ.det_lb (Φ.symm y)
    exact ne_of_gt (by linarith)

omit [FiniteDimensional ℝ E] in
/-- The Jacobian factor is at least `1/2`. -/
private theorem half_le_chartJ (hΦ : IsNormalChart ρ p e c₀ r Φ) (y : E) :
    (1 / 2 : ℝ) ≤ chartJ Φ y := by
  have hd1 := hΦ.det_lb (Φ.symm y)
  have hd2 := hΦ.det_ub (Φ.symm y)
  unfold chartJ
  rw [one_div]
  exact inv_anti₀ (by linarith) hd2

/-- The coefficient field is smooth. -/
private theorem contDiff_chartB (hΦ : IsNormalChart ρ p e c₀ r Φ) :
    ContDiff ℝ ∞ (chartB Φ) := by
  have hA := contDiff_fderiv_comp_symm hΦ
  show ContDiff ℝ ∞ (fun y => chartJ Φ y •
    ∑ i, (innerSL ℝ (fderiv ℝ Φ (Φ.symm y) (stdOrthonormalBasis ℝ E i))).smulRight
      (fderiv ℝ Φ (Φ.symm y) (stdOrthonormalBasis ℝ E i)))
  refine (contDiff_chartJ hΦ).smul (ContDiff.sum fun i _ => ?_)
  have hi : ContDiff ℝ ∞ (fun y => fderiv ℝ Φ (Φ.symm y) (stdOrthonormalBasis ℝ E i)) :=
    hA.clm_apply contDiff_const
  have hi' : ContDiff ℝ ∞
      (fun y => innerSL ℝ (fderiv ℝ Φ (Φ.symm y) (stdOrthonormalBasis ℝ E i))) :=
    (innerSL ℝ (E := E)).contDiff.comp hi
  exact hi'.smulRight hi

omit [FiniteDimensional ℝ E] in
/-- Where `Φ` is the translation `x ↦ x - p`, its derivative is the identity. -/
private theorem fderiv_eq_id_of_far {R : ℝ} (hR : ∀ x, R ≤ ‖x - p‖ → Φ x = x - p) {x : E}
    (hx : R < ‖x - p‖) : fderiv ℝ Φ x = ContinuousLinearMap.id ℝ E := by
  have hopen : IsOpen {x : E | R < ‖x - p‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have heq : (Φ : E → E) =ᶠ[𝓝 x] fun x => x - p := by
    filter_upwards [hopen.mem_nhds hx] with x' hx' using hR x' (le_of_lt hx')
  rw [heq.fderiv_eq]
  exact ((hasFDerivAt_id x).sub_const p).fderiv

/-- Far away the coefficient field is the identity. -/
private theorem chartB_eq_id_of_far (hΦ : IsNormalChart ρ p e c₀ r Φ) {R : ℝ}
    (hR : ∀ x, R ≤ ‖x - p‖ → Φ x = x - p) {y : E} (hy : R < ‖Φ.symm y - p‖) :
    chartB Φ y = ContinuousLinearMap.id ℝ E := by
  have hA := fderiv_eq_id_of_far hR hy
  have hJ : chartJ Φ y = 1 := by
    rw [chartJ_eq_inner hΦ, hA]
    simp [hΦ.norm_e]
  ext v
  rw [chartB_apply, hJ, hA, one_smul]
  simpa using (stdOrthonormalBasis ℝ E).sum_repr' v

/-- The coefficient field and its derivative are bounded. -/
private theorem chartB_bounds (hΦ : IsNormalChart ρ p e c₀ r Φ) :
    ∃ MB : ℝ, (∀ y, ‖chartB Φ y‖ ≤ MB) ∧ ∀ y, ‖fderiv ℝ (chartB Φ) y‖ ≤ MB := by
  obtain ⟨R, hR⟩ := hΦ.far
  have hsm := contDiff_chartB hΦ
  have hKc : IsCompact (Φ '' Metric.closedBall p R) :=
    (isCompact_closedBall p R).image Φ.continuous
  have hfar : ∀ y, y ∉ Φ '' Metric.closedBall p R → R < ‖Φ.symm y - p‖ := by
    intro y hy
    by_contra h
    refine hy ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact not_lt.mp h
  obtain ⟨C₁, hC₁⟩ := hKc.exists_bound_of_continuousOn hsm.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ :=
    hKc.exists_bound_of_continuousOn (hsm.continuous_fderiv (by simp)).continuousOn
  refine ⟨max (max C₁ C₂) 1, fun y => ?_, fun y => ?_⟩
  · by_cases hy : y ∈ Φ '' Metric.closedBall p R
    · exact (hC₁ y hy).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [chartB_eq_id_of_far hΦ hR (hfar y hy)]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)
  · by_cases hy : y ∈ Φ '' Metric.closedBall p R
    · exact (hC₂ y hy).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have heq : chartB Φ =ᶠ[𝓝 y] fun _ => ContinuousLinearMap.id ℝ E := by
        filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hy] with y' hy'
          using chartB_eq_id_of_far hΦ hR (hfar y' hy')
      have h0 : fderiv ℝ (chartB Φ) y = 0 := by
        rw [heq.fderiv_eq]
        simp
      calc ‖fderiv ℝ (chartB Φ) y‖ = 0 := by
            rw [h0]
            exact ContinuousLinearMap.opNorm_zero
        _ ≤ max (max C₁ C₂) 1 := zero_le_one.trans (le_max_right _ _)

/-- The coefficient field is symmetric. -/
private theorem chartB_symm (Φ : E ≃ₜ E) (y ξ ζ : E) :
    inner ℝ (chartB Φ y ξ) ζ = inner ℝ ξ (chartB Φ y ζ) := by
  rw [chartB_apply, chartB_apply, real_inner_smul_left, real_inner_smul_right, sum_inner,
    inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (fderiv ℝ Φ (Φ.symm y) (stdOrthonormalBasis ℝ E i)) ξ]
  ring

/-- The quadratic form of the coefficient field. -/
private theorem inner_chartB_self (Φ : E ≃ₜ E) (y ξ : E) :
    inner ℝ (chartB Φ y ξ) ξ = chartJ Φ y *
      ∑ i, inner ℝ (fderiv ℝ Φ (Φ.symm y) (stdOrthonormalBasis ℝ E i)) ξ ^ 2 := by
  rw [chartB_apply, real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, pow_two]

/-- Uniform ellipticity of the coefficient field. -/
private theorem chartB_elliptic (hΦ : IsNormalChart ρ p e c₀ r Φ) (y ξ : E) :
    (1 / 8 : ℝ) * ‖ξ‖ ^ 2 ≤ inner ℝ (chartB Φ y ξ) ξ := by
  rw [inner_chartB_self]
  have hcomp : fderiv ℝ Φ (Φ.symm y) (fderiv ℝ Φ.symm y ξ) = ξ := by
    have h1 : HasFDerivAt (Φ ∘ Φ.symm)
        ((fderiv ℝ Φ (Φ.symm y)).comp (fderiv ℝ Φ.symm y)) y :=
      ((hΦ.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
        ((hΦ.smooth_symm.differentiable (by simp)).differentiableAt.hasFDerivAt)
    have h2 : (Φ ∘ Φ.symm : E → E) = id := funext fun y => Φ.apply_symm_apply y
    rw [h2] at h1
    have h3 := h1.unique (hasFDerivAt_id y)
    have h4 := congrArg (fun L : E →L[ℝ] E => L ξ) h3
    simpa using h4
  have hznorm : ‖fderiv ℝ Φ.symm y ξ‖ ≤ 2 * ‖ξ‖ :=
    ((fderiv ℝ Φ.symm y).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right (hΦ.fderiv_symm_le y) (norm_nonneg _))
  generalize fderiv ℝ Φ.symm y ξ = z at hcomp hznorm
  generalize fderiv ℝ Φ (Φ.symm y) = A at hcomp
  have hAz : A z = ∑ i, inner ℝ (stdOrthonormalBasis ℝ E i) z • A (stdOrthonormalBasis ℝ E i) := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' z]
    simp [map_sum]
  have hexp : ‖ξ‖ ^ 2 = ∑ i, inner ℝ (stdOrthonormalBasis ℝ E i) z *
      inner ℝ (A (stdOrthonormalBasis ℝ E i)) ξ := by
    calc ‖ξ‖ ^ 2 = inner ℝ ξ ξ := (real_inner_self_eq_norm_sq ξ).symm
      _ = inner ℝ (A z) ξ := by rw [hcomp]
      _ = _ := by
        rw [hAz, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_left]
  have hpars : ∑ i, inner ℝ (stdOrthonormalBasis ℝ E i) z ^ 2 = ‖z‖ ^ 2 := by
    have := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right z
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => inner ℝ (stdOrthonormalBasis ℝ E i) z)
    (fun i => inner ℝ (A (stdOrthonormalBasis ℝ E i)) ξ)
  rw [← hexp, hpars] at hCS
  set S := ∑ i, inner ℝ (A (stdOrthonormalBasis ℝ E i)) ξ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hz2 : ‖z‖ ^ 2 ≤ 4 * ‖ξ‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg z) hznorm
    nlinarith [this]
  have ht0 : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
  have hkey : ‖ξ‖ ^ 2 ≤ 4 * S := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have hpos : 0 < ‖ξ‖ ^ 2 := lt_of_le_of_lt (by linarith) hcon
    have h1 : (‖ξ‖ ^ 2) ^ 2 ≤ 4 * ‖ξ‖ ^ 2 * S :=
      hCS.trans (mul_le_mul_of_nonneg_right hz2 hS0)
    nlinarith [mul_lt_mul_of_pos_left hcon hpos]
  have hJ := half_le_chartJ hΦ y
  calc (1 / 8 : ℝ) * ‖ξ‖ ^ 2 = (1 / 2) * (‖ξ‖ ^ 2 / 4) := by ring
    _ ≤ chartJ Φ y * S := mul_le_mul hJ (by linarith) (by positivity) (by linarith)

end ChartBHelpers

/-- The coefficient field `chartB Φ` of a normal chart is smooth, bounded with bounded derivative,
symmetric and uniformly elliptic: the hypotheses `hB`, `hB1`, `hB2`, `hBs`, `hBe` of
`thm_18_23_30`. -/
theorem IsNormalChart.chartB_props {ρ : E → ℝ} {p e : E} {c₀ r : ℝ} {Φ : E ≃ₜ E}
    (hΦ : IsNormalChart ρ p e c₀ r Φ) :
    ContDiff ℝ ∞ (chartB Φ) ∧
    (∃ MB : ℝ, (∀ y, ‖chartB Φ y‖ ≤ MB) ∧ ∀ y, ‖fderiv ℝ (chartB Φ) y‖ ≤ MB) ∧
    (∀ y ξ ζ, inner ℝ (chartB Φ y ξ) ζ = inner ℝ ξ (chartB Φ y ζ)) ∧
    (∀ y ξ, (1 / 8 : ℝ) * ‖ξ‖ ^ 2 ≤ inner ℝ (chartB Φ y ξ) ξ) :=
  ⟨contDiff_chartB hΦ, chartB_bounds hΦ, chartB_symm Φ, chartB_elliptic hΦ⟩

end CConvexGromov.Standard.Mkh
