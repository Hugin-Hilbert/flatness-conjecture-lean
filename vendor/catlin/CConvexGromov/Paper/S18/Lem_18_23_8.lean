import CConvexGromov.Standard.Mkh.PartFAvg
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mollification of an `L²` function is smooth. -/
theorem contDiff_mollify (φ : ContDiffBump (0 : E)) {h : E → ℂ} (hh : MemLp h 2 volume) :
    ContDiff ℝ ∞ (mollify φ h) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed (hh.locallyIntegrable (by norm_num))

/-- The mollification commutes with weak derivatives, pointwise. -/
theorem fderiv_mollify_of_hasWeakDeriv (φ : ContDiffBump (0 : E)) {w : E} {h g : E → ℂ}
    (hw : HasWeakDeriv w h g) (x : E) : fderiv ℝ (mollify φ h) x w = mollify φ g x := by
  have hF : ContDiff ℝ ∞ (mollify φ h) := contDiff_mollify φ hw.1
  have hG : ContDiff ℝ ∞ (mollify φ g) := contDiff_mollify φ hw.2.1
  have hF1 : ContDiff ℝ 1 (mollify φ h) := hF.of_le (by simp)
  have hdF : Continuous (fun y => fderiv ℝ (mollify φ h) y w) :=
    (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hweak : HasWeakDeriv w (mollify φ h) (mollify φ g) :=
    HasWeakDeriv.tavg_bump (ContinuousLinearMap.id ℝ E) φ hw
  have key : ∀ θ : E → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ y, θ y • fderiv ℝ (mollify φ h) y w = ∫ y, θ y • mollify φ g y := by
    intro θ hθ hθc
    set Θ : E → ℂ := fun y => (θ y : ℂ) with hΘ
    have hΘs : ContDiff ℝ ∞ Θ := Complex.ofRealCLM.contDiff.comp hθ
    have hΘc : HasCompactSupport Θ := hθc.comp_left Complex.ofReal_zero
    have hΘ1 : ContDiff ℝ 1 Θ := hΘs.of_le (by simp)
    have hdΘ : Continuous (fun y => fderiv ℝ Θ y w) :=
      (hΘ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h1 := hweak.2.2 Θ hΘs hΘc
    have h2 : ∫ y, mollify φ h y * fderiv ℝ Θ y w = -∫ y, fderiv ℝ (mollify φ h) y w * Θ y := by
      refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
      · exact (hdF.mul hΘs.continuous).integrable_of_hasCompactSupport hΘc.mul_left
      · exact (hF.continuous.mul hdΘ).integrable_of_hasCompactSupport
          (hΘc.fderiv_apply ℝ w).mul_left
      · exact (hF.continuous.mul hΘs.continuous).integrable_of_hasCompactSupport hΘc.mul_left
      · exact fun y _ => (hF1.differentiable one_ne_zero) y
      · exact fun y _ => (hΘ1.differentiable one_ne_zero) y
    have h3 : ∫ y, fderiv ℝ (mollify φ h) y w * Θ y = ∫ y, mollify φ g y * Θ y := by
      have := h2.symm.trans h1
      exact neg_injective this
    simp only [Complex.real_smul]
    simpa only [hΘ, mul_comm] using h3
  have hae := ae_eq_of_integral_contDiff_smul_eq (μ := (volume : Measure E))
    hdF.locallyIntegrable hG.continuous.locallyIntegrable key
  have := (Continuous.ae_eq_iff_eq (volume : Measure E) hdF hG.continuous).mp hae
  exact congrFun this x

/-- The mollification vanishes at distance `≥ rOut` from the essential support. -/
theorem mollify_eq_zero_of_dist (φ : ContDiffBump (0 : E)) {h : E → ℂ} {A : Set E}
    (hA : ∀ᵐ y, y ∉ A → h y = 0) {x : E} (hx : ∀ y ∈ A, φ.rOut ≤ dist x y) :
    mollify φ h x = 0 := by
  have hae : ∀ᵐ t : E, x - t ∉ A → h (x - t) = 0 :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hA
  show ∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed volume t) (h (x - t)) = 0
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with t ht
  by_cases hη : φ.normed (volume : Measure E) t = 0
  · simp [hη]
  · have hlt := norm_lt_of_normed_ne_zero φ hη
    have hnot : x - t ∉ A := by
      intro hmem
      have := hx _ hmem
      rw [dist_eq_norm] at this
      simp at this
      linarith
    simp [ht hnot]

/-- `[lem:R-mollify]` Mollification in `L²`: `h * η` is smooth, `‖h * η‖₂ ≤ ‖h‖₂`, it commutes with
weak derivatives, vanishes away from the essential support of `h`, and `h * η → h` in `L²` as the
radius of the bump tends to `0`. -/
theorem lem_18_23_8 (h : E → ℂ) (hh : MemLp h 2 volume) :
    (∀ φ : ContDiffBump (0 : E),
      ContDiff ℝ ∞ (mollify φ h) ∧ MemLp (mollify φ h) 2 volume ∧
      eLpNorm (mollify φ h) 2 volume ≤ eLpNorm h 2 volume ∧
      (∀ (w : E) (g : E → ℂ), HasWeakDeriv w h g →
        ∀ x, fderiv ℝ (mollify φ h) x w = mollify φ g x) ∧
      (∀ A : Set E, (∀ᵐ y, y ∉ A → h y = 0) →
        ∀ x, (∀ y ∈ A, φ.rOut ≤ dist x y) → mollify φ h x = 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ContDiffBump (0 : E), φ.rOut < δ →
      eLpNorm (mollify φ h - h) 2 volume ≤ ENNReal.ofReal ε) := by
  refine ⟨fun φ => ⟨contDiff_mollify φ hh, tavg_bump_memLp (ContinuousLinearMap.id ℝ E) φ hh,
    eLpNorm_tavg_bump_le (ContinuousLinearMap.id ℝ E) φ hh,
    fun w g hw x => fderiv_mollify_of_hasWeakDeriv φ hw x,
    fun A hA x hx => mollify_eq_zero_of_dist φ hA hx⟩, fun ε hε => ?_⟩
  exact tavg_bump_tendsto (ContinuousLinearMap.id ℝ E) hh hε

end CConvexGromov.Paper
