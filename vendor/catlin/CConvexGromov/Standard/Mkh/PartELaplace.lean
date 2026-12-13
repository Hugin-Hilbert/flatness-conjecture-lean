-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartEChart
import CConvexGromov.Standard.Mkh.PartETransfer
import CConvexGromov.Standard.Mkh.PartEField
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Laplacian in a normal chart (Part E, Step 1 of `lem:R-transfer-laplace`)

For a normal chart `Φ` and a test function `ψ`,
`Δ(ψ ∘ Φ)(x) = det DΦ(x) · div(B ∇ψ)(Φ x)` with `B = chartB Φ`, where both the Laplacian and
`divB` are written with the standard orthonormal basis of `E`.

The proof is by the weak formulation: both sides are continuous, and they have the same integral
against every test function (two integrations by parts and two changes of variables), so no
derivative of the Jacobian has to be computed.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise algebra: `∑_i β(b_i) α(J ∑_m ⟨A b_m, b_i⟩ A b_m) = J ∑_m β(A b_m) α(A b_m)`. -/
private theorem sum_mul_apply_chart {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (α β : E →L[ℝ] ℂ) (A : E →L[ℝ] E) (J : ℝ) :
    ∑ i, β (b i) * α (J • ∑ m, inner ℝ (A (b m)) (b i) • A (b m)) =
      (J : ℂ) * ∑ m, β (A (b m)) * α (A (b m)) := by
  have key : ∀ m, β (A (b m)) = ∑ i, ((inner ℝ (A (b m)) (b i) : ℝ) : ℂ) * β (b i) := by
    intro m
    conv_lhs => rw [← b.sum_repr' (A (b m))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Complex.real_smul, real_inner_comm]
  simp only [map_smul, map_sum, Complex.real_smul]
  simp_rw [key, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Chain rule along a normal chart. -/
private theorem fderiv_comp_chart {ρ : E → ℝ} {p e : E} {c₀ r : ℝ} {Φ : E ≃ₜ E}
    (hΦ : IsNormalChart ρ p e c₀ r Φ) {g : E → ℂ} (hg : ContDiff ℝ ∞ g) (x v : E) :
    fderiv ℝ (fun z => g (Φ z)) x v = fderiv ℝ g (Φ x) (fderiv ℝ Φ x v) := by
  have h := ((hg.differentiable (by simp) (Φ x)).hasFDerivAt.comp x (hΦ.hasFDerivAt x)).fderiv
  rw [show (fun z => g (Φ z)) = g ∘ Φ from rfl, h]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- Integration by parts for a sum of directional derivatives against a test function. -/
private theorem integral_mul_sum_fderiv {ι : Type*} [Fintype ι] {u : E → ℂ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (G : ι → E → ℂ)
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (v : ι → E) :
    ∫ x, u x * ∑ i, fderiv ℝ (G i) x (v i) = - ∫ x, ∑ i, fderiv ℝ u x (v i) * G i x := by
  have hGd : ∀ i, Continuous fun x => fderiv ℝ (G i) x (v i) := fun i =>
    ((hG i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hud : ∀ i, Continuous fun x => fderiv ℝ u x (v i) := fun i =>
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have I1 : ∀ i, Integrable (fun x => u x * fderiv ℝ (G i) x (v i)) volume := fun i =>
    (hu.continuous.mul (hGd i)).integrable_of_hasCompactSupport huc.mul_right
  have I2 : ∀ i, Integrable (fun x => fderiv ℝ u x (v i) * G i x) volume := fun i =>
    ((hud i).mul (hG i).continuous).integrable_of_hasCompactSupport
      (huc.fderiv_apply ℝ (v i)).mul_right
  have I3 : ∀ i, Integrable (fun x => u x * G i x) volume := fun i =>
    (hu.continuous.mul (hG i).continuous).integrable_of_hasCompactSupport huc.mul_right
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => I1 i), integral_finsetSum _ (fun i _ => I2 i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (I2 i) (I1 i) (I3 i)
    (fun x _ => hu.differentiable (by simp) x) (fun x _ => (hG i).differentiable (by simp) x)

/-- The weak form of the identity: both sides have the same integral against `θ ∘ Φ`. -/
private theorem laplace_comp_weak {ρ : E → ℝ} {p e : E} {c₀ r : ℝ} {Φ : E ≃ₜ E}
    (hΦ : IsNormalChart ρ p e c₀ r Φ) (ψ : E → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (θ : E → ℂ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
    ∫ x, θ (Φ x) * ∑ i, fderiv ℝ (fun z => fderiv ℝ (fun z => ψ (Φ z)) z
        (stdOrthonormalBasis ℝ E i)) x (stdOrthonormalBasis ℝ E i) =
      ∫ x, θ (Φ x) * ((((fderiv ℝ Φ x).det : ℝ) : ℂ) * divB (chartB Φ) ψ (Φ x)) := by
  have hu : ContDiff ℝ ∞ (fun x => θ (Φ x)) := hθ.comp hΦ.smooth
  have huc : HasCompactSupport (fun x => θ (Φ x)) := hθc.comp_homeomorph Φ
  have hw : ContDiff ℝ ∞ (fun x => ψ (Φ x)) := hψ.comp hΦ.smooth
  have hB : ContDiff ℝ ∞ (chartB Φ) := hΦ.chartB_props.1
  have h1 := integral_mul_sum_fderiv hu huc
    (fun i z => fderiv ℝ (fun z => ψ (Φ z)) z (stdOrthonormalBasis ℝ E i))
    (fun i => (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    (fun i => stdOrthonormalBasis ℝ E i)
  have h2 := integral_mul_sum_fderiv hθ hθc
    (fun i z => fderiv ℝ ψ z (chartB Φ z (stdOrthonormalBasis ℝ E i)))
    (fun i => (hψ.fderiv_right (m := ∞) (by simp)).clm_apply (hB.clm_apply contDiff_const))
    (fun i => stdOrthonormalBasis ℝ E i)
  have h3 : ∫ x, θ (Φ x) * ((((fderiv ℝ Φ x).det : ℝ) : ℂ) * divB (chartB Φ) ψ (Φ x)) =
      ∫ y, θ y * divB (chartB Φ) ψ y := by
    rw [hΦ.integral_comp (fun y => θ y * divB (chartB Φ) ψ y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.real_smul]
    ring
  rw [h3]
  refine h1.trans ?_
  unfold divB
  rw [h2, hΦ.integral_comp (fun y => ∑ i, fderiv ℝ θ y (stdOrthonormalBasis ℝ E i) *
    fderiv ℝ ψ y (chartB Φ y (stdOrthonormalBasis ℝ E i)))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hdet : (((fderiv ℝ Φ x).det : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (hΦ.det_pos x).ne'
  simp only [fderiv_comp_chart hΦ hθ, fderiv_comp_chart hΦ hψ, chartB_apply,
    Homeomorph.symm_apply_apply, IsNormalChart.chartJ_apply, sum_mul_apply_chart,
    Complex.real_smul, Complex.ofReal_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hdet, one_mul]

/-- The Laplacian of `ψ ∘ Φ` is `det DΦ · div(B ∇ψ) ∘ Φ` (almost everywhere; both sides are
continuous). -/
theorem IsNormalChart.laplace_comp {ρ : E → ℝ} {p e : E} {c₀ r : ℝ} {Φ : E ≃ₜ E}
    (hΦ : IsNormalChart ρ p e c₀ r Φ) (ψ : E → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∀ᵐ x, ∑ i, fderiv ℝ (fun z => fderiv ℝ (fun z => ψ (Φ z)) z (stdOrthonormalBasis ℝ E i)) x
        (stdOrthonormalBasis ℝ E i) =
      (((fderiv ℝ Φ x).det : ℝ) : ℂ) * divB (chartB Φ) ψ (Φ x) := by
  have hw : ContDiff ℝ ∞ (fun x => ψ (Φ x)) := hψ.comp hΦ.smooth
  have hB : ContDiff ℝ ∞ (chartB Φ) := hΦ.chartB_props.1
  have hLc : Continuous fun x => ∑ i, fderiv ℝ (fun z => fderiv ℝ (fun z => ψ (Φ z)) z
      (stdOrthonormalBasis ℝ E i)) x (stdOrthonormalBasis ℝ E i) := by
    refine continuous_finset_sum _ fun i _ => ?_
    have hi : ContDiff ℝ ∞ (fun z => fderiv ℝ (fun z => ψ (Φ z)) z (stdOrthonormalBasis ℝ E i)) :=
      (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdiv : Continuous (divB (chartB Φ) ψ) := by
    unfold divB
    refine continuous_finset_sum _ fun i _ => ?_
    have hi : ContDiff ℝ ∞ (fun z => fderiv ℝ ψ z (chartB Φ z (stdOrthonormalBasis ℝ E i))) :=
      (hψ.fderiv_right (m := ∞) (by simp)).clm_apply (hB.clm_apply contDiff_const)
    exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hRc : Continuous fun x => (((fderiv ℝ Φ x).det : ℝ) : ℂ) * divB (chartB Φ) ψ (Φ x) :=
    (Complex.continuous_ofReal.comp hΦ.continuous_det).mul (hdiv.comp Φ.continuous)
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure E))
    (hLc.sub hRc).locallyIntegrable ?_
  · filter_upwards [hae] with x hx using sub_eq_zero.1 hx
  intro χ hχ hχc
  have hθ : ContDiff ℝ ∞ (fun y => ((χ (Φ.symm y) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hχ).comp hΦ.smooth_symm
  have hχc' : HasCompactSupport (fun x => ((χ x : ℝ) : ℂ)) :=
    hχc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hθc : HasCompactSupport (fun y => ((χ (Φ.symm y) : ℝ) : ℂ)) :=
    hχc'.comp_homeomorph Φ.symm
  have key := laplace_comp_weak hΦ ψ hψ _ hθ hθc
  simp only [Homeomorph.symm_apply_apply] at key
  have hχcont : Continuous (fun x => ((χ x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hχ.continuous
  simp only [Pi.sub_apply, Complex.real_smul, mul_sub]
  have hI1 : Integrable (fun x => ((χ x : ℝ) : ℂ) * ∑ i, fderiv ℝ (fun z =>
      fderiv ℝ (fun z => ψ (Φ z)) z (stdOrthonormalBasis ℝ E i)) x
      (stdOrthonormalBasis ℝ E i)) volume :=
    (hχcont.mul hLc).integrable_of_hasCompactSupport hχc'.mul_right
  have hI2 : Integrable (fun x => ((χ x : ℝ) : ℂ) *
      ((((fderiv ℝ Φ x).det : ℝ) : ℂ) * divB (chartB Φ) ψ (Φ x))) volume :=
    (hχcont.mul hRc).integrable_of_hasCompactSupport hχc'.mul_right
  rw [integral_sub hI1 hI2, key, sub_self]

end CConvexGromov.Standard.Mkh
