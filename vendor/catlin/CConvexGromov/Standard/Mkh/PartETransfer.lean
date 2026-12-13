import CConvexGromov.Standard.Mkh.PartEChart
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Change of variables along a normal chart (Part E)

For a normal chart `Φ` (`IsNormalChart`, a global diffeomorphism with Jacobian in `[1/2, 2]`):

* `IsNormalChart.integral_comp`: `∫ g = ∫ det DΦ(x) • g(Φ x) dx`;
* `IsNormalChart.integral_comp_chartJ`: `∫ G(Φ x) dx = ∫ J(y) • G(y) dy`;
* `IsNormalChart.integral_pull`: `∫ F(Φ x) h(x) dx = ∫ F(y) (J(y) h(Φ⁻¹ y)) dy`;
* `IsNormalChart.ae_comp_symm`: a property holding a.e. holds a.e. after composition with `Φ⁻¹`;
* `IsNormalChart.memLp_comp_symm`: `h ∈ L²` implies `h ∘ Φ⁻¹ ∈ L²`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ρ : E → ℝ} {p e : E} {c₀ r : ℝ} {Φ : E ≃ₜ E}

namespace IsNormalChart

theorem hasFDerivAt (hΦ : IsNormalChart ρ p e c₀ r Φ) (x : E) :
    HasFDerivAt Φ (fderiv ℝ Φ x) x :=
  (hΦ.smooth.differentiable (by simp) x).hasFDerivAt

theorem det_pos (hΦ : IsNormalChart ρ p e c₀ r Φ) (x : E) : 0 < (fderiv ℝ Φ x).det := by
  linarith [hΦ.det_lb x]

theorem chartJ_pos (hΦ : IsNormalChart ρ p e c₀ r Φ) (y : E) : 0 < chartJ Φ y :=
  inv_pos.2 (hΦ.det_pos _)

theorem chartJ_le (hΦ : IsNormalChart ρ p e c₀ r Φ) (y : E) : chartJ Φ y ≤ 2 := by
  unfold chartJ
  have h1 := hΦ.det_lb (Φ.symm y)
  have h2 := hΦ.det_pos (Φ.symm y)
  rw [inv_le_comm₀ h2 (by norm_num)]
  linarith

theorem half_le_chartJ (hΦ : IsNormalChart ρ p e c₀ r Φ) (y : E) : 1 / 2 ≤ chartJ Φ y := by
  unfold chartJ
  have h1 := hΦ.det_ub (Φ.symm y)
  have h2 := hΦ.det_pos (Φ.symm y)
  rw [one_div]
  exact inv_anti₀ h2 h1

theorem chartJ_apply (Φ : E ≃ₜ E) (x : E) : chartJ Φ (Φ x) = ((fderiv ℝ Φ x).det)⁻¹ := by
  simp [chartJ]

theorem det_mul_chartJ (hΦ : IsNormalChart ρ p e c₀ r Φ) (x : E) :
    (fderiv ℝ Φ x).det * chartJ Φ (Φ x) = 1 := by
  rw [chartJ_apply]
  exact mul_inv_cancel₀ (hΦ.det_pos x).ne'

theorem continuous_det (hΦ : IsNormalChart ρ p e c₀ r Φ) :
    Continuous fun x => (fderiv ℝ Φ x).det := by
  have h : (fun x => (fderiv ℝ Φ x).det) = fun x => inner ℝ (fderiv ℝ Φ x e) e := by
    funext x; exact hΦ.det_eq x
  rw [h]
  have hc : Continuous fun x => fderiv ℝ Φ x :=
    hΦ.smooth.continuous_fderiv (by simp)
  exact (hc.clm_apply continuous_const).inner continuous_const

theorem contDiff_chartJ (hΦ : IsNormalChart ρ p e c₀ r Φ) : ContDiff ℝ ∞ (chartJ Φ) := by
  have h : chartJ Φ = fun y => (inner ℝ (fderiv ℝ Φ (Φ.symm y) e) e)⁻¹ := by
    funext y; unfold chartJ; rw [hΦ.det_eq]
  rw [h]
  have hc : ContDiff ℝ ∞ fun x => fderiv ℝ Φ x := hΦ.smooth.fderiv_right (by simp)
  have h1 : ContDiff ℝ ∞ fun y => fderiv ℝ Φ (Φ.symm y) e :=
    (hc.comp hΦ.smooth_symm).clm_apply contDiff_const
  refine (h1.inner ℝ contDiff_const).inv fun y => ?_
  rw [← hΦ.det_eq]
  exact (hΦ.det_pos _).ne'

variable [MeasurableSpace E] [BorelSpace E]

/-- Change of variables: `∫ g = ∫ det DΦ(x) • g(Φ x) dx`. -/
theorem integral_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΦ : IsNormalChart ρ p e c₀ r Φ) (g : E → F) :
    ∫ y, g y = ∫ x, (fderiv ℝ Φ x).det • g (Φ x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => (hΦ.hasFDerivAt x).hasFDerivWithinAt) Φ.injective.injOn g
  rw [image_univ, Φ.surjective.range_eq, Measure.restrict_univ] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [abs_of_pos (hΦ.det_pos x)]

/-- Change of variables: `∫ G(Φ x) dx = ∫ J(y) • G(y) dy`. -/
theorem integral_comp_chartJ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΦ : IsNormalChart ρ p e c₀ r Φ) (G : E → F) :
    ∫ x, G (Φ x) = ∫ y, chartJ Φ y • G y := by
  rw [hΦ.integral_comp fun y => chartJ Φ y • G y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_smul, hΦ.det_mul_chartJ x, one_smul]

/-- Change of variables for a product: `∫ F(Φ x) h(x) dx = ∫ F(y) (J(y) h(Φ⁻¹ y)) dy`. -/
theorem integral_pull (hΦ : IsNormalChart ρ p e c₀ r Φ) (F h : E → ℂ) :
    ∫ x, F (Φ x) * h x = ∫ y, F y * ((chartJ Φ y : ℂ) * h (Φ.symm y)) := by
  rw [hΦ.integral_comp fun y => F y * ((chartJ Φ y : ℂ) * h (Φ.symm y))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h1 := hΦ.det_mul_chartJ x
  have h2 : (((fderiv ℝ Φ x).det : ℝ) : ℂ) * ((chartJ Φ (Φ x) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, h1, Complex.ofReal_one]
  simp only [Homeomorph.symm_apply_apply, Complex.real_smul]
  calc F (Φ x) * h x = (((fderiv ℝ Φ x).det : ℝ) : ℂ) * ((chartJ Φ (Φ x) : ℝ) : ℂ) *
        (F (Φ x) * h x) := by rw [h2, one_mul]
    _ = _ := by ring

/-- The push-forward of the measure with density `det DΦ` is Lebesgue measure. -/
theorem map_withDensity (hΦ : IsNormalChart ρ p e c₀ r Φ) :
    Measure.map Φ ((volume : Measure E).withDensity
      fun x => ENNReal.ofReal |(fderiv ℝ Φ x).det|) = volume := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E)
    nullMeasurableSet_univ (fun x _ => (hΦ.hasFDerivAt x).hasFDerivWithinAt) Φ.injective.injOn
  rwa [image_univ, Φ.surjective.range_eq, Measure.restrict_univ] at h

/-- A property holding almost everywhere holds almost everywhere after composition with
`Φ⁻¹`. -/
theorem ae_comp_symm (hΦ : IsNormalChart ρ p e c₀ r Φ) {P : E → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ y, P (Φ.symm y) := by
  have hm := hΦ.map_withDensity
  have h1 : ∀ᵐ y ∂(Measure.map Φ ((volume : Measure E).withDensity
      fun x => ENNReal.ofReal |(fderiv ℝ Φ x).det|)), P (Φ.symm y) := by
    rw [Φ.measurableEmbedding.ae_map_iff]
    simp only [Homeomorph.symm_apply_apply]
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  rwa [hm] at h1

/-- `h ∘ Φ⁻¹` is a.e. strongly measurable if `h` is. -/
theorem aestronglyMeasurable_comp_symm {F : Type*} [TopologicalSpace F]
    (hΦ : IsNormalChart ρ p e c₀ r Φ) {h : E → F} (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (fun y => h (Φ.symm y)) volume := by
  have hm := hΦ.map_withDensity
  have h1 : AEStronglyMeasurable (fun y => h (Φ.symm y)) (Measure.map Φ
      ((volume : Measure E).withDensity fun x => ENNReal.ofReal |(fderiv ℝ Φ x).det|)) := by
    rw [Φ.measurableEmbedding.aestronglyMeasurable_map_iff]
    have : (fun y => h (Φ.symm y)) ∘ Φ = h := by funext x; simp
    rw [this]
    exact hh.mono_ac (withDensity_absolutelyContinuous _ _)
  rwa [hm] at h1

/-- `h ∈ L²` implies `h ∘ Φ⁻¹ ∈ L²`. -/
theorem memLp_comp_symm (hΦ : IsNormalChart ρ p e c₀ r Φ) {h : E → ℂ}
    (hh : MemLp h 2 volume) : MemLp (fun y => h (Φ.symm y)) 2 volume := by
  have hm := hΦ.aestronglyMeasurable_comp_symm hh.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hI : Integrable (fun x => ‖h x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => (hΦ.hasFDerivAt x).hasFDerivWithinAt) Φ.injective.injOn
    (fun y => ‖h (Φ.symm y)‖ ^ 2)
  rw [image_univ, Φ.surjective.range_eq, integrableOn_univ, integrableOn_univ] at hiff
  rw [hiff]
  simp only [Homeomorph.symm_apply_apply]
  refine Integrable.mono' (hI.const_mul 2) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (hΦ.continuous_det.abs.aestronglyMeasurable).smul hI.aestronglyMeasurable
  · have h1 := hΦ.det_ub x
    have h2 := hΦ.det_pos x
    rw [abs_of_pos h2, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg h2.le (by positivity))]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

end IsNormalChart

end CConvexGromov.Standard.Mkh
