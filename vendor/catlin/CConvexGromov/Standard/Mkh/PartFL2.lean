-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartFDefs

/-!
# Part F: elementary `L²` facts used throughout

The bilinear pairing `∫ f g` of two `L²` functions, the Cauchy–Schwarz inequality for it, and the
continuity of the pairing and of `∫ ‖f‖²` under convergence in `L²`. Stated for a general measure
`μ` on `E`, so that they apply to `volume.restrict S`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [MeasurableSpace E]

/-- Cauchy–Schwarz for the bilinear pairing of two `L²` functions. -/
theorem norm_integral_mul_le_eLpNorm {μ : Measure E} {f g : E → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ‖∫ y, f y * g y ∂μ‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h1 : eLpNorm (fun y => f y * g y) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := μ)
      hg.aestronglyMeasurable hf.aestronglyMeasurable
    exact this
  have hint : Integrable (fun y => f y * g y) μ := hf.integrable_mul hg
  calc ‖∫ y, f y * g y ∂μ‖ ≤ ∫ y, ‖f y * g y‖ ∂μ := norm_integral_le_integral_norm _
    _ = (∫⁻ y, ‖f y * g y‖ₑ ∂μ).toReal :=
        integral_norm_eq_lintegral_enorm hint.aestronglyMeasurable
    _ = (eLpNorm (fun y => f y * g y) 1 μ).toReal := by rw [eLpNorm_one_eq_lintegral_enorm]
    _ ≤ (eLpNorm f 2 μ * eLpNorm g 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h1
    _ = _ := ENNReal.toReal_mul

/-- `∫ ‖f‖² = ‖f‖₂²`. -/
theorem integral_norm_sq_eq_eLpNorm {μ : Measure E} {f : E → ℂ} (hf : MemLp f 2 μ) :
    ∫ y, ‖f y‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h0 : 0 ≤ ∫ y, ‖f y‖ ^ 2 ∂μ := integral_nonneg fun y => by positivity
  have h3 : ∫ a, ‖f a‖ ^ (2 : ENNReal).toReal ∂μ = ∫ y, ‖f y‖ ^ 2 ∂μ := by
    congr 1; funext y; simp
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), h3,
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

private theorem toReal_eLpNorm_le_add {μ : Measure E} {f g : E → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    (eLpNorm f 2 μ).toReal ≤ (eLpNorm (f - g) 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have h : eLpNorm f 2 μ ≤ eLpNorm (f - g) 2 μ + eLpNorm g 2 μ := by
    have h1 := eLpNorm_add_le (p := 2) (hf.sub hg).aestronglyMeasurable hg.aestronglyMeasurable (by norm_num)
    rwa [sub_add_cancel] at h1
  have := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨(hf.sub hg).eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h
  rwa [ENNReal.toReal_add (hf.sub hg).eLpNorm_ne_top hg.eLpNorm_ne_top] at this

/-- The pairing `∫ f g` is continuous for convergence in `L²` of both factors. -/
theorem tendsto_integral_mul_of_tendsto_eLpNorm {μ : Measure E} {f g : ℕ → E → ℂ}
    {f₀ g₀ : E → ℂ} (hf : ∀ m, MemLp (f m) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hg : ∀ m, MemLp (g m) 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (h : Tendsto (fun m => eLpNorm (f m - f₀) 2 μ) atTop (𝓝 0))
    (h' : Tendsto (fun m => eLpNorm (g m - g₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ y, f m y * g m y ∂μ) atTop (𝓝 (∫ y, f₀ y * g₀ y ∂μ)) := by
  have hr : Tendsto (fun m => (eLpNorm (f m - f₀) 2 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hr' : Tendsto (fun m => (eLpNorm (g m - g₀) 2 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ m, ‖(∫ y, f m y * g m y ∂μ) - ∫ y, f₀ y * g₀ y ∂μ‖ ≤
      (eLpNorm (f m - f₀) 2 μ).toReal *
        ((eLpNorm (g m - g₀) 2 μ).toReal + (eLpNorm g₀ 2 μ).toReal) +
      (eLpNorm f₀ 2 μ).toReal * (eLpNorm (g m - g₀) 2 μ).toReal := by
    intro m
    have e1 : (∫ y, f m y * g m y ∂μ) - ∫ y, f₀ y * g₀ y ∂μ =
        (∫ y, (f m - f₀) y * g m y ∂μ) + ∫ y, f₀ y * (g m - g₀) y ∂μ := by
      have i1 : Integrable (fun y => f m y * g m y) μ := (hf m).integrable_mul (hg m)
      have i2 : Integrable (fun y => f₀ y * g₀ y) μ := hf₀.integrable_mul hg₀
      have i3 : Integrable (fun y => (f m - f₀) y * g m y) μ :=
        ((hf m).sub hf₀).integrable_mul (hg m)
      have i4 : Integrable (fun y => f₀ y * (g m - g₀) y) μ :=
        hf₀.integrable_mul ((hg m).sub hg₀)
      rw [← integral_sub i1 i2, ← integral_add i3 i4]
      congr 1; funext y; simp only [Pi.sub_apply]; ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_integral_mul_le_eLpNorm ((hf m).sub hf₀) (hg m)).trans ?_
      exact mul_le_mul_of_nonneg_left (toReal_eLpNorm_le_add (hg m) hg₀) ENNReal.toReal_nonneg
    · exact norm_integral_mul_le_eLpNorm hf₀ ((hg m).sub hg₀)
  have hlim : Tendsto (fun m => (eLpNorm (f m - f₀) 2 μ).toReal *
        ((eLpNorm (g m - g₀) 2 μ).toReal + (eLpNorm g₀ 2 μ).toReal) +
      (eLpNorm f₀ 2 μ).toReal * (eLpNorm (g m - g₀) 2 μ).toReal) atTop (𝓝 0) := by
    have := (hr.mul (hr'.add_const (eLpNorm g₀ 2 μ).toReal)).add
      (hr'.const_mul (eLpNorm f₀ 2 μ).toReal)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun m => norm_nonneg _) hbound

/-- `∫ ‖f‖²` is continuous for convergence in `L²`. -/
theorem tendsto_integral_norm_sq_of_tendsto_eLpNorm {μ : Measure E} {f : ℕ → E → ℂ}
    {f₀ : E → ℂ} (hf : ∀ m, MemLp (f m) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (h : Tendsto (fun m => eLpNorm (f m - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ y, ‖f m y‖ ^ 2 ∂μ) atTop (𝓝 (∫ y, ‖f₀ y‖ ^ 2 ∂μ)) := by
  have hr : Tendsto (fun m => (eLpNorm (f m - f₀) 2 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hn : Tendsto (fun m => (eLpNorm (f m) 2 μ).toReal) atTop
      (𝓝 (eLpNorm f₀ 2 μ).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun m => norm_nonneg _) (fun m => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := toReal_eLpNorm_le_add (hf m) hf₀
    have h2 := toReal_eLpNorm_le_add hf₀ (hf m)
    rw [eLpNorm_sub_comm] at h2
    constructor <;> linarith
  simp_rw [integral_norm_sq_eq_eLpNorm (hf _), integral_norm_sq_eq_eLpNorm hf₀]
  exact hn.pow 2

end CConvexGromov.Standard.Mkh
