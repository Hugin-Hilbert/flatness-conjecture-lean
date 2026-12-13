-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.KohnNirenberg.WeakDeriv

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fourier transform of a weak `∂/∂z̄_j` derivative in `L²` (helper for node 18.27.4)

* `integrable_l2Fn_mul_schwartz`: `L²` times Schwartz is integrable.
* `dbar_toTemperedDistribution`: if `∫ v ∂ψ/∂z̄_j = -∫ F ψ` for every Schwartz `ψ`, then as tempered
 distributions `F = ½ (∂_{e_j} v + i ∂_{i e_j} v)`.
* `fourier_ae_eq_of_dbar`: under the same hypothesis, `𝓕F(ξ) = π i ξ_j 𝓕v(ξ)` a.e.

Only the complex combination `∂/∂z̄_j` is assumed to be in `L²`; the real derivatives of `v` are
used only as tempered distributions.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform Filter Topology
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap LineDeriv

variable {n : ℕ}

/-- `L²` times a Schwartz function is integrable. -/
lemma integrable_l2Fn_mul_schwartz (v : L2Fn n) (ψ : 𝓢(Cn n, ℂ)) :
    Integrable (fun x => (v : Cn n → ℂ) x * ψ x) :=
  (Lp.memLp v).integrable_mul (SchwartzMap.memLp ψ 2 _)

lemma integrable_l2Fn_mul_fderiv_schwartz (v : L2Fn n) (ψ : 𝓢(Cn n, ℂ)) (m : Cn n) :
    Integrable (fun x => (v : Cn n → ℂ) x * fderiv ℝ ψ x m) := by
  refine (integrable_l2Fn_mul_schwartz v (∂_{m} ψ)).congr (Eventually.of_forall fun x => ?_)
  simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- The pairing of `v ∈ L²` with `-∂_m ψ`. -/
lemma toTemperedDistribution_neg_lineDeriv (v : L2Fn n) (ψ : 𝓢(Cn n, ℂ)) (m : Cn n) :
    ((v : L2Fn n) : 𝓢'(Cn n, ℂ)) (-∂_{m} ψ) = -∫ x, (v : Cn n → ℂ) x * fderiv ℝ ψ x m := by
  rw [Lp.toTemperedDistribution_apply, ← integral_neg]
  congr 1
  ext x
  simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm]

/-- The weak `∂/∂z̄_j` equation, tested against Schwartz functions, as an identity of tempered
distributions. -/
lemma dbar_toTemperedDistribution {v F : L2Fn n} (j : Fin n)
    (h : ∀ ψ : 𝓢(Cn n, ℂ),
      ∫ x, (v : Cn n → ℂ) x * dbarPartial j ψ x = -∫ x, (F : Cn n → ℂ) x * ψ x) :
    ((F : L2Fn n) : 𝓢'(Cn n, ℂ)) = (1 / 2 : ℂ) •
      (∂_{(EuclideanSpace.single j 1 : Cn n)} ((v : L2Fn n) : 𝓢'(Cn n, ℂ)) +
        Complex.I • ∂_{(EuclideanSpace.single j Complex.I : Cn n)}
          ((v : L2Fn n) : 𝓢'(Cn n, ℂ))) := by
  ext ψ
  set e₁ : Cn n := EuclideanSpace.single j 1
  set e₂ : Cn n := EuclideanSpace.single j Complex.I
  have hsplit : ∫ x, (v : Cn n → ℂ) x * dbarPartial j ψ x = (1 / 2 : ℂ) *
      ((∫ x, (v : Cn n → ℂ) x * fderiv ℝ ψ x e₁) +
        Complex.I * ∫ x, (v : Cn n → ℂ) x * fderiv ℝ ψ x e₂) := by
    rw [← integral_const_mul, ← integral_add (integrable_l2Fn_mul_fderiv_schwartz v ψ e₁)
      ((integrable_l2Fn_mul_fderiv_schwartz v ψ e₂).const_mul _), ← integral_const_mul]
    congr 1
    ext x
    simp only [dbarPartial, e₁, e₂]
    ring
  have hFψ : ((F : L2Fn n) : 𝓢'(Cn n, ℂ)) ψ = ∫ x, (F : Cn n → ℂ) x * ψ x := by
    rw [Lp.toTemperedDistribution_apply]
    congr 1
    ext x
    simp [mul_comm]
  have k1 : ∀ m : Cn n, ∫ x, -((∂_{m} ψ) x * (v : Cn n → ℂ) x) =
      -∫ x, (v : Cn n → ℂ) x * fderiv ℝ ψ x m := by
    intro m
    rw [← integral_neg]
    congr 1
    ext x
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm]
  have k2 : ∫ x, ψ x * (F : Cn n → ℂ) x = ∫ x, (F : Cn n → ℂ) x * ψ x := by
    congr 1
    ext x
    ring
  have hψ := h ψ
  rw [hsplit] at hψ
  simp [TemperedDistribution.lineDerivOp_apply_apply]
  rw [k1, k1, k2]
  linear_combination hψ

/-- Fourier transform of a weak `∂/∂z̄_j` derivative: `𝓕F(ξ) = π i ξ_j 𝓕v(ξ)` a.e. -/
theorem fourier_ae_eq_of_dbar {v F : L2Fn n} (j : Fin n)
    (h : ∀ ψ : 𝓢(Cn n, ℂ),
      ∫ x, (v : Cn n → ℂ) x * dbarPartial j ψ x = -∫ x, (F : Cn n → ℂ) x * ψ x) :
    ((𝓕 F : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun ξ =>
      (Real.pi * Complex.I * ξ.ofLp j) * ((𝓕 v : L2Fn n) : Cn n → ℂ) ξ := by
  have hF := congrArg 𝓕 (dbar_toTemperedDistribution j h)
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_add, FourierTransform.fourier_smul, TemperedDistribution.fourier_lineDerivOp_eq,
    TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq] at hF
  have hm : Continuous fun ξ : Cn n => (Real.pi * Complex.I * ξ.ofLp j) := by fun_prop
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (locallyIntegrableOn_univ.mp ((locallyIntegrableOn_univ.mpr
      ((Lp.memLp (𝓕 v : L2Fn n)).locallyIntegrable (by norm_num))).continuousOn_mul
        hm.continuousOn isOpen_univ.isLocallyClosed)) ?_
  intro g hg hgc
  have hG1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hG2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  have hGF := congrArg (fun T : 𝓢'(Cn n, ℂ) => T (hG1.toSchwartzMap hG2)) hF
  have htg1 : Function.HasTemperateGrowth fun x : Cn n =>
      ((inner ℝ x (EuclideanSpace.single j 1 : Cn n) : ℝ) : ℂ) := by fun_prop
  have htg2 : Function.HasTemperateGrowth fun x : Cn n =>
      ((inner ℝ x (EuclideanSpace.single j Complex.I : Cn n) : ℝ) : ℂ) := by fun_prop
  have htg1' : Function.HasTemperateGrowth fun x : Cn n =>
      (((⟪x, (EuclideanSpace.single j 1 : Cn n)⟫_ℂ).re : ℝ) : ℂ) := htg1
  have htg2' : Function.HasTemperateGrowth fun x : Cn n =>
      (((⟪x, (EuclideanSpace.single j Complex.I : Cn n)⟫_ℂ).re : ℝ) : ℂ) := htg2
  simp [SchwartzMap.smulLeftCLM_apply_apply htg1', SchwartzMap.smulLeftCLM_apply_apply htg2',
    HasCompactSupport.toSchwartzMap_toFun, Lp.toTemperedDistribution_apply] at hGF
  have hc : ∀ e : Cn n, Integrable ((fun x : Cn n => (((⟪x, e⟫_ℂ).re : ℝ) : ℂ) * (g x : ℂ) *
      ((𝓕 v : L2Fn n) : Cn n → ℂ) x) : Cn n → ℂ) volume := by
    intro e
    have hφc : Continuous fun x : Cn n => (((⟪x, e⟫_ℂ).re : ℝ) : ℂ) * (g x : ℂ) := by
      have := hg.continuous
      fun_prop
    have hφs : HasCompactSupport fun x : Cn n => (((⟪x, e⟫_ℂ).re : ℝ) : ℂ) * (g x : ℂ) :=
      (hgc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_left
    refine (integrable_l2Fn_mul_compactSupport (𝓕 v) hφc hφs).congr
      (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hx : ∀ x : Cn n, (x.ofLp j : ℂ) =
      (((⟪x, (EuclideanSpace.single j 1 : Cn n)⟫_ℂ).re : ℝ) : ℂ) +
        Complex.I * (((⟪x, (EuclideanSpace.single j Complex.I : Cn n)⟫_ℂ).re : ℝ) : ℂ) := by
    intro x
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
    apply Complex.ext <;> simp
  have hR : (∫ x, g x • ((Real.pi : ℂ) * Complex.I * x.ofLp j * ((𝓕 v : L2Fn n) : Cn n → ℂ) x)) =
      ∫ x, (2⁻¹ * (2 * Real.pi * Complex.I)) *
          ((((⟪x, (EuclideanSpace.single j 1 : Cn n)⟫_ℂ).re : ℝ) : ℂ) * (g x : ℂ) *
            ((𝓕 v : L2Fn n) : Cn n → ℂ) x) +
        (2⁻¹ * (Complex.I * (2 * Real.pi * Complex.I))) *
          ((((⟪x, (EuclideanSpace.single j Complex.I : Cn n)⟫_ℂ).re : ℝ) : ℂ) * (g x : ℂ) *
            ((𝓕 v : L2Fn n) : Cn n → ℂ) x) := by
    congr 1
    ext x
    rw [Complex.real_smul, hx x]
    ring
  have hL : (∫ x, g x • ((𝓕 F : L2Fn n) : Cn n → ℂ) x) =
      ∫ x, (g x : ℂ) * ((𝓕 F : L2Fn n) : Cn n → ℂ) x := by
    simp_rw [Complex.real_smul]
  rw [hR, integral_add ((hc _).const_mul _) ((hc _).const_mul _), integral_const_mul,
    integral_const_mul, hL, hGF]
  ring

end CConvexGromov.Standard.KohnNirenberg
