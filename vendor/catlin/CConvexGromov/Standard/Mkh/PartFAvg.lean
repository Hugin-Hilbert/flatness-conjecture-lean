-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartFL2
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Part F: averages of translates in `L²`

For a continuous linear map `L : E →L[ℝ] E` and a weight `k`, the operator
`tavg L k v y = ∫ k(τ) • v(y - L τ) dτ`. This file proves the measure-theoretic facts for a general
`L` (so that they apply to the mollifier `L = id` and to the tangential mollifier `L = tproj e`):
measurability on the product, the Schur bound in `L²`, a.e. integrability, a.e. congruence.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology Function
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The shear `(τ, y) ↦ (τ, y - L τ)` preserves the product measure. -/
theorem measurePreserving_shear (L : E →L[ℝ] E) :
    MeasurePreserving (fun p : E × E => (p.1, p.2 - L p.1))
      ((volume : Measure E).prod (volume : Measure E)) ((volume : Measure E).prod volume) := by
  refine (MeasurePreserving.id (volume : Measure E)).skew_product (g := fun τ y => y - L τ) ?_ ?_
  · exact measurable_snd.sub (L.continuous.measurable.comp measurable_fst)
  · exact ae_of_all _ fun τ => (measurePreserving_sub_right volume (L τ)).map_eq

/-- `(y, τ) ↦ y - L τ` is quasi measure preserving from the product to `E`. -/
theorem quasiMeasurePreserving_shift (L : E →L[ℝ] E) :
    Measure.QuasiMeasurePreserving (fun p : E × E => p.1 - L p.2)
      ((volume : Measure E).prod (volume : Measure E)) volume := by
  have h := Measure.quasiMeasurePreserving_snd.comp
    ((measurePreserving_shear L).quasiMeasurePreserving.comp
      (Measure.measurePreserving_swap (μ := (volume : Measure E))
        (ν := (volume : Measure E))).quasiMeasurePreserving)
  exact h

theorem aestronglyMeasurable_shift {F : Type*} [TopologicalSpace F] (L : E →L[ℝ] E) {v : E → F}
    (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (fun p : E × E => v (p.1 - L p.2))
      ((volume : Measure E).prod volume) :=
  hv.comp_quasiMeasurePreserving (quasiMeasurePreserving_shift L)

theorem ae_ae_shift_eq {F : Type*} (L : E →L[ℝ] E) {v v' : E → F} (h : v =ᵐ[volume] v') :
    ∀ᵐ y : E, ∀ᵐ τ : E, v (y - L τ) = v' (y - L τ) :=
  Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_shift L).ae h)

/-- Cauchy–Schwarz with a weight: `(∫ a b)² ≤ (∫ a) (∫ a b²)`. -/
theorem lintegral_mul_sq_le {α : Type*} {m : MeasurableSpace α} (μ : Measure α) {a b : α → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (ha.pow_const (1 / 2 : ℝ))
    ((ha.pow_const (1 / 2 : ℝ)).mul hb)
  have e1 : ∀ x, ((fun x => a x ^ (1 / 2 : ℝ)) * ((fun x => a x ^ (1 / 2 : ℝ)) * b)) x
      = a x * b x := by
    intro x
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ x, (a x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a x := by
    intro x
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ x, (((fun x => a x ^ (1 / 2 : ℝ)) * b) x) ^ (2 : ℝ) = a x * b x ^ 2 := by
    intro x
    simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
  simp only [e1, e2, e3] at h
  calc (∫⁻ x, a x * b x ∂μ) ^ 2
      ≤ ((∫⁻ x, a x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, a x * b x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_two,
          ← ENNReal.rpow_mul]
        norm_num

theorem lintegral_sq_shift_le_of_measurable (L : E →L[ℝ] E) {κ u : E → ℝ≥0∞} (hκ : Measurable κ)
    (hu : Measurable u) :
    ∫⁻ y, (∫⁻ τ, κ τ * u (y - L τ)) ^ 2 ≤ (∫⁻ τ, κ τ) ^ 2 * ∫⁻ y, u y ^ 2 := by
  have hsh : Measurable (fun p : E × E => p.1 - L p.2) :=
    measurable_fst.sub (L.continuous.measurable.comp measurable_snd)
  have hm : Measurable (fun p : E × E => κ p.2 * u (p.1 - L p.2) ^ 2) :=
    (hκ.comp measurable_snd).mul ((hu.comp hsh).pow_const 2)
  calc ∫⁻ y, (∫⁻ τ, κ τ * u (y - L τ)) ^ 2
      ≤ ∫⁻ y, (∫⁻ τ, κ τ) * ∫⁻ τ, κ τ * u (y - L τ) ^ 2 := by
        refine lintegral_mono fun y => ?_
        exact lintegral_mul_sq_le volume hκ.aemeasurable
          (hu.comp (measurable_const.sub L.continuous.measurable)).aemeasurable
    _ = (∫⁻ τ, κ τ) * ∫⁻ y, ∫⁻ τ, κ τ * u (y - L τ) ^ 2 :=
        lintegral_const_mul _ hm.lintegral_prod_right'
    _ = (∫⁻ τ, κ τ) * ∫⁻ τ, ∫⁻ y, κ τ * u (y - L τ) ^ 2 := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = (∫⁻ τ, κ τ) * ∫⁻ τ, κ τ * ∫⁻ y, u y ^ 2 := by
        congr 1
        refine lintegral_congr fun τ => ?_
        have hmτ : Measurable (fun y : E => u (y - L τ) ^ 2) :=
          (hu.comp (measurable_id.sub measurable_const)).pow_const 2
        rw [lintegral_const_mul (κ τ) hmτ]
        congr 1
        exact lintegral_sub_right_eq_self (fun y => u y ^ 2) (L τ)
    _ = (∫⁻ τ, κ τ) ^ 2 * ∫⁻ y, u y ^ 2 := by
        rw [lintegral_mul_const _ hκ, sq, mul_assoc]

/-- The basic estimate: `∫ (∫ κ(τ) u(y - Lτ) dτ)² dy ≤ (∫ κ)² ∫ u²`. -/
theorem lintegral_sq_shift_le (L : E →L[ℝ] E) {κ u : E → ℝ≥0∞} (hκ : AEMeasurable κ volume)
    (hu : AEMeasurable u volume) :
    ∫⁻ y, (∫⁻ τ, κ τ * u (y - L τ)) ^ 2 ≤ (∫⁻ τ, κ τ) ^ 2 * ∫⁻ y, u y ^ 2 := by
  have e1 : ∀ᵐ y : E, ∫⁻ τ, κ τ * u (y - L τ) = ∫⁻ τ, hκ.mk κ τ * hu.mk u (y - L τ) := by
    filter_upwards [ae_ae_shift_eq L hu.ae_eq_mk] with y hy
    refine lintegral_congr_ae ?_
    filter_upwards [hκ.ae_eq_mk, hy] with τ h1 h2
    rw [h1, h2]
  calc ∫⁻ y, (∫⁻ τ, κ τ * u (y - L τ)) ^ 2
      = ∫⁻ y, (∫⁻ τ, hκ.mk κ τ * hu.mk u (y - L τ)) ^ 2 :=
        lintegral_congr_ae (e1.mono fun y hy => congrArg (· ^ 2) hy)
    _ ≤ (∫⁻ τ, hκ.mk κ τ) ^ 2 * ∫⁻ y, hu.mk u y ^ 2 :=
        lintegral_sq_shift_le_of_measurable L hκ.measurable_mk hu.measurable_mk
    _ = (∫⁻ τ, κ τ) ^ 2 * ∫⁻ y, u y ^ 2 := by
        rw [lintegral_congr_ae hκ.ae_eq_mk,
          lintegral_congr_ae (hu.ae_eq_mk.mono fun y hy => congrArg (· ^ 2) hy)]

theorem eLpNorm_two_sq {α : Type*} {m : MeasurableSpace α} {F : Type*} [NormedAddCommGroup F]
    (f : α → F) (μ : Measure α) (_hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

section Schur

variable (L : E →L[ℝ] E) {K : E → E → ℂ} {κ : E → ℝ} {v : E → ℂ}

theorem schur_aestronglyMeasurable (hK : Measurable (uncurry K)) (hv : MemLp v 2 volume) :
    AEStronglyMeasurable (fun p : E × E => K p.1 p.2 * v (p.1 - L p.2))
      ((volume : Measure E).prod volume) :=
  hK.stronglyMeasurable.aestronglyMeasurable.mul
    (aestronglyMeasurable_shift L hv.aestronglyMeasurable)

theorem schur_lintegral (hκ : Integrable κ volume) (hKκ : ∀ y τ, ‖K y τ‖ ≤ κ τ)
    (hv : MemLp v 2 volume) :
    ∫⁻ y, (∫⁻ τ, ‖K y τ * v (y - L τ)‖ₑ) ^ 2 ≤
      ENNReal.ofReal (∫ τ, κ τ) ^ 2 * eLpNorm v 2 volume ^ 2 := by
  have hκ0 : ∀ τ, 0 ≤ κ τ := fun τ => (norm_nonneg _).trans (hKκ 0 τ)
  have h1 : ∀ y, ∫⁻ τ, ‖K y τ * v (y - L τ)‖ₑ ≤ ∫⁻ τ, ENNReal.ofReal (κ τ) * ‖v (y - L τ)‖ₑ := by
    intro y
    refine lintegral_mono fun τ => ?_
    rw [enorm_mul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hKκ y τ)
  calc ∫⁻ y, (∫⁻ τ, ‖K y τ * v (y - L τ)‖ₑ) ^ 2
      ≤ ∫⁻ y, (∫⁻ τ, ENNReal.ofReal (κ τ) * ‖v (y - L τ)‖ₑ) ^ 2 := by
        exact lintegral_mono fun y => pow_le_pow_left' (h1 y) 2
    _ ≤ (∫⁻ τ, ENNReal.ofReal (κ τ)) ^ 2 * ∫⁻ y, ‖v y‖ₑ ^ 2 :=
        lintegral_sq_shift_le L hκ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          hv.aestronglyMeasurable.enorm
    _ = ENNReal.ofReal (∫ τ, κ τ) ^ 2 * eLpNorm v 2 volume ^ 2 := by
        rw [eLpNorm_two_sq _ _ hv.aestronglyMeasurable,
          ofReal_integral_eq_lintegral_ofReal hκ (ae_of_all _ hκ0)]

theorem schur_ae_integrable (hK : Measurable (uncurry K)) (hκ : Integrable κ volume)
    (hKκ : ∀ y τ, ‖K y τ‖ ≤ κ τ) (hv : MemLp v 2 volume) :
    ∀ᵐ y : E, Integrable (fun τ => K y τ * v (y - L τ)) volume := by
  have hm := schur_aestronglyMeasurable L hK hv
  have hfin : ∫⁻ y, (∫⁻ τ, ‖K y τ * v (y - L τ)‖ₑ) ^ 2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (schur_lintegral L hκ hKκ hv)
    exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hv.eLpNorm_lt_top.ne)
  have hae := ae_lt_top' ((hm.enorm.lintegral_prod_right').pow_const 2) hfin
  filter_upwards [hae, hm.prodMk_left] with y hy hy'
  refine ⟨hy', ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  have hy2 : (∫⁻ τ, ‖K y τ * v (y - L τ)‖ₑ) ^ 2 < ⊤ := hy
  rw [hcon] at hy2
  simp at hy2

/-- **Schur bound.** If `‖K y τ‖ ≤ κ τ` with `κ ∈ L¹`, then `y ↦ ∫ K(y,τ) v(y - Lτ) dτ` is in
`L²` with norm at most `‖κ‖₁ ‖v‖₂`. -/
theorem schur_bound (hK : Measurable (uncurry K)) (hκ : Integrable κ volume)
    (hKκ : ∀ y τ, ‖K y τ‖ ≤ κ τ) (hv : MemLp v 2 volume) :
    MemLp (fun y => ∫ τ, K y τ * v (y - L τ)) 2 volume ∧
      eLpNorm (fun y => ∫ τ, K y τ * v (y - L τ)) 2 volume ≤
        ENNReal.ofReal (∫ τ, κ τ) * eLpNorm v 2 volume := by
  have hm := schur_aestronglyMeasurable L hK hv
  have hmeas : AEStronglyMeasurable (fun y => ∫ τ, K y τ * v (y - L τ)) volume :=
    hm.integral_prod_right'
  have hb : eLpNorm (fun y => ∫ τ, K y τ * v (y - L τ)) 2 volume ≤
      ENNReal.ofReal (∫ τ, κ τ) * eLpNorm v 2 volume := by
    have hsq : eLpNorm (fun y => ∫ τ, K y τ * v (y - L τ)) 2 volume ^ 2 ≤
        (ENNReal.ofReal (∫ τ, κ τ) * eLpNorm v 2 volume) ^ 2 := by
      rw [eLpNorm_two_sq _ _ hmeas, mul_pow]
      refine le_trans (lintegral_mono fun y => ?_) (schur_lintegral L hκ hKκ hv)
      exact pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp hsq
  have hlt : eLpNorm (fun y => ∫ τ, K y τ * v (y - L τ)) 2 volume < ⊤ :=
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top)
  exact ⟨⟨hmeas,hlt⟩,hb⟩

end Schur

section Tavg

variable (L : E →L[ℝ] E) {k : E → ℝ} {v v' ζ : E → ℂ}

theorem tavg_eq_integral_mul (k : E → ℝ) (v : E → ℂ) :
    tavg L k v = fun y => ∫ τ, (k τ : ℂ) * v (y - L τ) := by
  funext y
  simp only [tavg, Complex.real_smul]

/-- `tavg L k` maps `L²` to `L²` with norm at most `‖k‖₁`. -/
theorem tavg_bound (hkm : Measurable k) (hk : Integrable k volume) (hv : MemLp v 2 volume) :
    MemLp (tavg L k v) 2 volume ∧
      eLpNorm (tavg L k v) 2 volume ≤ ENNReal.ofReal (∫ τ, |k τ|) * eLpNorm v 2 volume := by
  rw [tavg_eq_integral_mul]
  refine schur_bound L (K := fun _ τ => (k τ : ℂ)) (κ := fun τ => |k τ|) ?_ hk.abs ?_ hv
  · exact (Complex.measurable_ofReal.comp hkm).comp measurable_snd
  · intro y τ
    simp

theorem tavg_memLp (hkm : Measurable k) (hk : Integrable k volume) (hv : MemLp v 2 volume) :
    MemLp (tavg L k v) 2 volume := (tavg_bound L hkm hk hv).1

theorem tavg_ae_integrable (hkm : Measurable k) (hk : Integrable k volume)
    (hv : MemLp v 2 volume) :
    ∀ᵐ y : E, Integrable (fun τ => k τ • v (y - L τ)) volume := by
  have h := schur_ae_integrable L (K := fun _ τ => (k τ : ℂ)) (κ := fun τ => |k τ|)
    ((Complex.measurable_ofReal.comp hkm).comp measurable_snd) hk.abs (fun y τ => by simp) hv
  filter_upwards [h] with y hy
  simpa only [Complex.real_smul] using hy

theorem tavg_congr_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : E → ℝ)
    {u u' : E → F} (h : u =ᵐ[volume] u') : tavg L k u =ᵐ[volume] tavg L k u' := by
  filter_upwards [ae_ae_shift_eq L h] with y hy
  exact integral_congr_ae (hy.mono fun τ hτ => by simp only [hτ])

theorem tavg_sub_ae (hkm : Measurable k) (hk : Integrable k volume) (hv : MemLp v 2 volume)
    (hv' : MemLp v' 2 volume) :
    tavg L k (v - v') =ᵐ[volume] tavg L k v - tavg L k v' := by
  filter_upwards [tavg_ae_integrable L hkm hk hv, tavg_ae_integrable L hkm hk hv'] with y h1 h2
  simp only [tavg, Pi.sub_apply, smul_sub]
  exact integral_sub h1 h2

theorem tavg_eq_zero_of_forall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : E → ℝ)
    (u : E → F) (y : E) (h : ∀ τ, k τ ≠ 0 → u (y - L τ) = 0) : tavg L k u y = 0 := by
  unfold tavg
  refine integral_eq_zero_of_ae (ae_of_all _ fun τ => ?_)
  by_cases hτ : k τ = 0
  · simp [hτ]
  · simp [h τ hτ]

/-- Integrability on the product of `(τ, y) ↦ k(τ) v(y - Lτ) ζ(y)`. -/
theorem integrable_prod_tavg (hkm : Measurable k) (hk : Integrable k volume)
    (hv : MemLp v 2 volume) (hζ : MemLp ζ 2 volume) :
    Integrable (fun p : E × E => (k p.1 : ℂ) * (v (p.2 - L p.1) * ζ p.2))
      ((volume : Measure E).prod volume) := by
  have hvs : AEStronglyMeasurable (fun p : E × E => v (p.2 - L p.1))
      ((volume : Measure E).prod volume) :=
    hv.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp (measurePreserving_shear L).quasiMeasurePreserving)
  have hζs : AEStronglyMeasurable (fun p : E × E => ζ p.2) ((volume : Measure E).prod volume) :=
    hζ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hks : AEStronglyMeasurable (fun p : E × E => (k p.1 : ℂ))
      ((volume : Measure E).prod volume) :=
    ((Complex.measurable_ofReal.comp hkm).comp measurable_fst).aestronglyMeasurable
  have hm := hks.mul (hvs.mul hζs)
  have hsec : ∀ τ : E, Integrable (fun y => (k τ : ℂ) * (v (y - L τ) * ζ y)) volume := fun τ =>
    ((hv.comp_measurePreserving (measurePreserving_sub_right volume (L τ))).integrable_mul
      hζ).const_mul _
  have hv2 : Integrable (fun y => ‖v y‖ ^ 2) volume := MemLp.integrable_sq (MemLp.norm hv)
  have hζ2 : Integrable (fun y => ‖ζ y‖ ^ 2) volume := MemLp.integrable_sq (MemLp.norm hζ)
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ hsec, ?_⟩
  refine Integrable.mono' (g := fun τ => |k τ| * (((∫ y, ‖v y‖ ^ 2) + ∫ y, ‖ζ y‖ ^ 2) / 2))
    (hk.abs.mul_const _) hm.norm.integral_prod_right' (ae_of_all _ fun τ => ?_)
  have hv2τ : Integrable (fun y => ‖v (y - L τ)‖ ^ 2) volume :=
    hv2.comp_sub_right (L τ)
  rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  calc ∫ y, ‖(k τ : ℂ) * (v (y - L τ) * ζ y)‖
      ≤ ∫ y, |k τ| * ((‖v (y - L τ)‖ ^ 2 + ‖ζ y‖ ^ 2) / 2) := by
        refine integral_mono (hsec τ).norm (((hv2τ.add hζ2).div_const 2).const_mul _)
          fun y => ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        nlinarith [sq_nonneg (‖v (y - L τ)‖ - ‖ζ y‖), norm_nonneg (v (y - L τ)),
          norm_nonneg (ζ y)]
    _ = |k τ| * (((∫ y, ‖v y‖ ^ 2) + ∫ y, ‖ζ y‖ ^ 2) / 2) := by
        rw [integral_const_mul, integral_div, integral_add hv2τ hζ2,
          integral_sub_right_eq_self (fun y => ‖v y‖ ^ 2) (L τ)]

/-- Symmetry of the averaging operator: `∫ (A_k v) ζ = ∫ v (A_ǩ ζ)` with `ǩ(τ) = k(-τ)`. -/
theorem integral_tavg_mul (hkm : Measurable k) (hk : Integrable k volume)
    (hv : MemLp v 2 volume) (hζ : MemLp ζ 2 volume) :
    ∫ y, tavg L k v y * ζ y = ∫ y, v y * tavg L (fun τ => k (-τ)) ζ y := by
  have hI1 := integrable_prod_tavg L hkm hk hv hζ
  have hI2 : Integrable (fun p : E × E => (k p.1 : ℂ) * (v p.2 * ζ (p.2 + L p.1)))
      ((volume : Measure E).prod volume) := by
    refine (integrable_prod_tavg (-L) hkm hk hζ hv).congr (ae_of_all _ fun p => ?_)
    simp only [_root_.neg_apply, sub_neg_eq_add]
    ring
  calc ∫ y, tavg L k v y * ζ y
      = ∫ y, ∫ τ, (k τ : ℂ) * (v (y - L τ) * ζ y) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [tavg, Complex.real_smul]
        rw [← integral_mul_const]
        simp only [mul_assoc]
    _ = ∫ τ, ∫ y, (k τ : ℂ) * (v (y - L τ) * ζ y) :=
        integral_integral_swap (f := fun y τ => (k τ : ℂ) * (v (y - L τ) * ζ y)) hI1.swap
    _ = ∫ τ, ∫ y, (k τ : ℂ) * (v y * ζ (y + L τ)) := by
        refine integral_congr_ae (ae_of_all _ fun τ => ?_)
        have h := integral_add_right_eq_self
          (fun y => (k τ : ℂ) * (v (y - L τ) * ζ y)) (L τ) (μ := (volume : Measure E))
        simp only [add_sub_cancel_right] at h
        exact h.symm
    _ = ∫ y, ∫ τ, (k τ : ℂ) * (v y * ζ (y + L τ)) :=
        integral_integral_swap (f := fun τ y => (k τ : ℂ) * (v y * ζ (y + L τ))) hI2
    _ = ∫ y, v y * tavg L (fun τ => k (-τ)) ζ y := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [tavg, Complex.real_smul]
        rw [← integral_const_mul]
        have h := integral_neg_eq_self
          (fun τ => v y * ((k (-τ) : ℂ) * ζ (y - L τ))) (volume : Measure E)
        simp only [neg_neg, map_neg, sub_neg_eq_add] at h
        rw [← h]
        refine integral_congr_ae (ae_of_all _ fun τ => ?_)
        ring

end Tavg

section Bump

variable (L : E →L[ℝ] E) (φ : ContDiffBump (0 : E))

theorem measurable_normed : Measurable (φ.normed (volume : Measure E)) :=
  φ.continuous_normed.measurable

theorem integral_abs_normed : ∫ τ, |φ.normed (volume : Measure E) τ| = 1 := by
  simp only [abs_of_nonneg (φ.nonneg_normed _)]
  exact φ.integral_normed

theorem normed_eq_zero_of_le {τ : E} (hτ : φ.rOut ≤ ‖τ‖) : φ.normed (volume : Measure E) τ = 0 := by
  apply Function.notMem_support.mp
  rw [φ.support_normed_eq]
  simpa using hτ

theorem norm_lt_of_normed_ne_zero {τ : E} (hτ : φ.normed (volume : Measure E) τ ≠ 0) :
    ‖τ‖ < φ.rOut := by
  by_contra h
  exact hτ (normed_eq_zero_of_le φ (not_lt.mp h))

/-- `‖A_η v‖₂ ≤ ‖v‖₂` for a normalised bump `η`. -/
theorem eLpNorm_tavg_bump_le {v : E → ℂ} (hv : MemLp v 2 volume) :
    eLpNorm (tavg L (φ.normed volume) v) 2 volume ≤ eLpNorm v 2 volume := by
  have h := (tavg_bound L (measurable_normed φ) φ.integrable_normed hv).2
  rwa [integral_abs_normed, ENNReal.ofReal_one, one_mul] at h

theorem tavg_bump_memLp {v : E → ℂ} (hv : MemLp v 2 volume) :
    MemLp (tavg L (φ.normed volume) v) 2 volume :=
  tavg_memLp L (measurable_normed φ) φ.integrable_normed hv

theorem integrable_normed_smul_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Continuous g) (y : E) :
    Integrable (fun τ => φ.normed (volume : Measure E) τ • g (y - L τ)) volume :=
  (φ.continuous_normed.smul (hg.comp (continuous_const.sub L.continuous))).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.smul_right

/-- If `g` oscillates by at most `ε'` on the translates `y - L τ`, `‖τ‖ < rOut`, then
`‖A_η g (y) - g(y)‖ ≤ ε'`. -/
theorem norm_tavg_bump_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : E → F} (hg : Continuous g) (y : E) {ε' : ℝ}
    (h : ∀ τ, ‖τ‖ < φ.rOut → ‖g (y - L τ) - g y‖ ≤ ε') :
    ‖tavg L (φ.normed volume) g y - g y‖ ≤ ε' := by
  have h1 : tavg L (φ.normed volume) g y - g y =
      ∫ τ, φ.normed (volume : Measure E) τ • (g (y - L τ) - g y) := by
    have hc : Integrable (fun τ => φ.normed (volume : Measure E) τ • g y) volume :=
      φ.integrable_normed.smul_const _
    simp only [smul_sub]
    rw [integral_sub (integrable_normed_smul_comp L φ hg y) hc, φ.integral_normed_smul volume (g y)]
    rfl
  rw [h1]
  have hb : Integrable (fun τ => φ.normed (volume : Measure E) τ * ε') volume :=
    φ.integrable_normed.mul_const _
  refine (norm_integral_le_of_norm_le hb (ae_of_all _ fun τ => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed _)]
    by_cases hτ : ‖τ‖ < φ.rOut
    · exact mul_le_mul_of_nonneg_left (h τ hτ) (φ.nonneg_normed _)
    · simp [normed_eq_zero_of_le φ (not_lt.mp hτ)]
  · rw [integral_mul_const, φ.integral_normed, one_mul]

end Bump

/-- `A_η v → v` in `L²` as the radius of the bump tends to `0`. -/
theorem tavg_bump_tendsto (L : E →L[ℝ] E) {v : E → ℂ} (hv : MemLp v 2 volume) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ContDiffBump (0 : E), φ.rOut < δ →
      eLpNorm (tavg L (φ.normed volume) v - v) 2 volume ≤ ENNReal.ofReal ε := by
  have hε3 : ENNReal.ofReal (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨g, hgc, hgv, hgcont, hgL⟩ :=
    hv.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hε3
  set c : ℝ := ‖L‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  set K' : Set E := Metric.cthickening c (tsupport g) with hK'def
  have hK' : IsCompact K' := IsCompact.cthickening hgc
  set a : ℝ := ((volume K') ^ ((2 : ℝ≥0∞).toReal⁻¹)).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hafin : (volume K') ^ ((2 : ℝ≥0∞).toReal⁻¹) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by simp) hK'.measure_lt_top.ne
  set ε' : ℝ := ε / 3 / (a + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ', hδ', hδg⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hgcont) ε' hε'0
  refine ⟨min 1 (δ' / (c + 1)), by positivity, fun φ hφ => ?_⟩
  have hr1 : φ.rOut < 1 := lt_of_lt_of_le hφ (min_le_left _ _)
  have hr2 : φ.rOut < δ' / (c + 1) := lt_of_lt_of_le hφ (min_le_right _ _)
  have hLτ : ∀ τ : E, ‖τ‖ < φ.rOut → ‖L τ‖ < δ' ∧ ‖L τ‖ ≤ c := by
    intro τ hτ
    have h1 : ‖L τ‖ ≤ c * ‖τ‖ := L.le_opNorm τ
    have h2 : c * ‖τ‖ ≤ c * φ.rOut := mul_le_mul_of_nonneg_left hτ.le hc0
    have h3 : c * φ.rOut < δ' := by
      have : (c + 1) * φ.rOut < δ' := by
        rw [lt_div_iff₀ (by positivity)] at hr2
        linarith
      nlinarith [φ.rOut_pos]
    refine ⟨by linarith, ?_⟩
    nlinarith [φ.rOut_pos]
  -- pointwise bound for `g`
  have hpt : ∀ y, ‖(tavg L (φ.normed volume) g - g) y‖ ≤ ε' := fun y =>
    norm_tavg_bump_sub_le L φ hgcont y fun τ hτ => by
      have : dist (y - L τ) y < δ' := by
        rw [dist_eq_norm]
        simpa using (hLτ τ hτ).1
      have := hδg this
      rw [dist_eq_norm] at this
      exact this.le
  have hsupp : Function.support (tavg L (φ.normed volume) g - g) ⊆ K' := by
    intro y hy
    by_contra hyK
    apply hy
    have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hyK (Metric.self_subset_cthickening _ h))
    have hA : tavg L (φ.normed volume) g y = 0 :=
      tavg_eq_zero_of_forall L _ g y fun τ hτ => by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        apply hyK
        refine Metric.mem_cthickening_of_dist_le y (y - L τ) c _ hmem ?_
        rw [dist_eq_norm]
        simpa using (hLτ τ (norm_lt_of_normed_ne_zero φ hτ)).2
    simp [hA, hgy]
  have hbm : MemLp (tavg L (φ.normed volume) g - g) 2 volume :=
    (tavg_bump_memLp L φ hgL).sub hgL
  have hAg : eLpNorm (tavg L (φ.normed volume) g - g) 2 volume ≤ ENNReal.ofReal (ε / 3) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
    refine (eLpNorm_le_of_ae_bound (ae_of_all _ hpt)).trans ?_
    rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hafin, ← ha,
      ← ENNReal.ofReal_mul ha0]
    apply ENNReal.ofReal_le_ofReal
    rw [hε']
    have : a * (ε / 3 / (a + 1)) = ε / 3 * (a / (a + 1)) := by ring
    rw [this]
    have h1 : a / (a + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  have hsubm : MemLp (v - g) 2 volume := hv.sub hgL
  have hae : tavg L (φ.normed volume) v - v =ᵐ[volume]
      tavg L (φ.normed volume) (v - g) + (tavg L (φ.normed volume) g - g) - (v - g) := by
    filter_upwards [tavg_sub_ae L (measurable_normed φ) φ.integrable_normed hv hgL] with y hy
    simp only [Pi.sub_apply, Pi.add_apply] at hy ⊢
    rw [hy]
    ring
  rw [eLpNorm_congr_ae hae]
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  calc eLpNorm (tavg L (φ.normed volume) (v - g) + (tavg L (φ.normed volume) g - g) - (v - g))
        2 volume
      ≤ eLpNorm (tavg L (φ.normed volume) (v - g) + (tavg L (φ.normed volume) g - g)) 2 volume
          + eLpNorm (v - g) 2 volume := eLpNorm_sub_le
            (((tavg_bump_memLp L φ hsubm).add hbm).aestronglyMeasurable) hsubm.aestronglyMeasurable h2
    _ ≤ eLpNorm (tavg L (φ.normed volume) (v - g)) 2 volume
          + eLpNorm (tavg L (φ.normed volume) g - g) 2 volume + eLpNorm (v - g) 2 volume := by
        gcongr
        exact eLpNorm_add_le (tavg_bump_memLp L φ hsubm).aestronglyMeasurable hbm.aestronglyMeasurable h2
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
        gcongr
        exact (eLpNorm_tavg_bump_le L φ hsubm).trans hgv
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

section Smooth

variable (L : E →L[ℝ] E)

/-- Differentiation under the integral sign: `D (A_k ψ) = A_k (Dψ)` for `ψ ∈ C_c^1`, `k ∈ L¹`. -/
theorem hasFDerivAt_tavg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : E → ℝ}
    (hk : Integrable k volume) {ψ : E → F} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (y : E) : HasFDerivAt (tavg L k ψ) (∫ τ, k τ • fderiv ℝ ψ (y - L τ)) y := by
  obtain ⟨C, hC⟩ := (hψc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv one_ne_zero)
  obtain ⟨C0, hC0⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have hdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hm : ∀ x : E, AEStronglyMeasurable (fun τ => k τ • ψ (x - L τ)) volume := fun x =>
    hk.aestronglyMeasurable.smul
      (hψ.continuous.comp (continuous_const.sub L.continuous)).aestronglyMeasurable
  show HasFDerivAt (fun y => ∫ τ, k τ • ψ (y - L τ)) _ y
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x τ => k τ • ψ (x - L τ))
    (F' := fun x τ => k τ • fderiv ℝ ψ (x - L τ)) (bound := fun τ => |k τ| * C)
    (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall hm
  · refine (hk.norm.mul_const C0).mono' (hm y) (ae_of_all _ fun τ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC0 _) (norm_nonneg _)
  · exact hk.aestronglyMeasurable.smul
      ((hψ.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub L.continuous)).aestronglyMeasurable
  · refine ae_of_all _ fun τ x _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  · exact hk.abs.mul_const C
  · refine ae_of_all _ fun τ x _ => ?_
    have h1 : HasFDerivAt (fun x => ψ (x - L τ)) (fderiv ℝ ψ (x - L τ)) x := by
      have := (hdiff (x - L τ)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (L τ))
      simpa [Function.comp_def] using this
    exact h1.const_smul (k τ)

theorem integrable_smul_fderiv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : E → ℝ} (hk : Integrable k volume) {ψ : E → F} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (y : E) :
    Integrable (fun τ => k τ • fderiv ℝ ψ (y - L τ)) volume := by
  obtain ⟨C, hC⟩ := (hψc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv one_ne_zero)
  refine (hk.norm.mul_const C).mono' (hk.aestronglyMeasurable.smul
      ((hψ.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub L.continuous)).aestronglyMeasurable) (ae_of_all _ fun τ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem fderiv_tavg_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : E → ℝ}
    (hk : Integrable k volume) {ψ : E → F} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (y w : E) : fderiv ℝ (tavg L k ψ) y w = tavg L k (fun z => fderiv ℝ ψ z w) y := by
  rw [(hasFDerivAt_tavg L hk hψ hψc y).fderiv,
    ContinuousLinearMap.integral_apply (integrable_smul_fderiv_comp L hk hψ hψc y) w]
  rfl

theorem differentiable_tavg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : E → ℝ}
    (hk : Integrable k volume) {ψ : E → F} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    Differentiable ℝ (tavg L k ψ) := fun y => (hasFDerivAt_tavg L hk hψ hψc y).differentiableAt

variable (φ : ContDiffBump (0 : E))

theorem tavg_bump_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F)
    (y : E) (h : ∀ τ, ‖τ‖ < φ.rOut → u (y - L τ) = 0) : tavg L (φ.normed volume) u y = 0 :=
  tavg_eq_zero_of_forall L _ u y fun τ hτ => h τ (norm_lt_of_normed_ne_zero φ hτ)

theorem hasCompactSupport_tavg_bump {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : E → F} (hψc : HasCompactSupport ψ) :
    HasCompactSupport (tavg L (φ.normed volume) ψ) := by
  refine HasCompactSupport.intro (K := Metric.cthickening (‖L‖ * φ.rOut) (tsupport ψ))
    (IsCompact.cthickening hψc) fun y hy => ?_
  refine tavg_bump_eq_zero L φ ψ y fun τ hτ => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  apply hy
  refine Metric.mem_cthickening_of_dist_le y (y - L τ) _ _ hmem ?_
  rw [dist_eq_norm]
  have h1 : ‖L τ‖ ≤ ‖L‖ * ‖τ‖ := L.le_opNorm τ
  have h2 : ‖L‖ * ‖τ‖ ≤ ‖L‖ * φ.rOut := mul_le_mul_of_nonneg_left hτ.le (norm_nonneg _)
  simpa using h1.trans h2

/-- The average with a normalised bump is a convolution with the push-forward of the probability
measure `η dvol` under `L`. -/
theorem tavg_bump_eq_convolution {ψ : E → ℂ} (hψ : Continuous ψ) :
    tavg L (φ.normed volume) ψ =
      MeasureTheory.convolution (fun _ : E => (1 : ℝ)) ψ (ContinuousLinearMap.lsmul ℝ ℝ)
        (Measure.map L ((volume : Measure E).withDensity
          fun τ => ((Real.toNNReal (φ.normed volume τ) : NNReal) : ℝ≥0∞))) := by
  funext y
  unfold MeasureTheory.convolution
  have hcont : Continuous (fun t : E => (ContinuousLinearMap.lsmul ℝ ℝ (1 : ℝ)) (ψ (y - t))) := by
    simp only [ContinuousLinearMap.lsmul_apply, one_smul]
    exact hψ.comp (continuous_const.sub continuous_id)
  rw [integral_map L.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
  have h2 := integral_withDensity_eq_integral_smul (μ := (volume : Measure E))
    (f := fun τ => Real.toNNReal (φ.normed volume τ))
    (measurable_real_toNNReal.comp (measurable_normed φ))
    (fun τ => (ContinuousLinearMap.lsmul ℝ ℝ (1 : ℝ)) (ψ (y - L τ)))
  refine Eq.trans ?_ h2.symm
  unfold tavg
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, one_smul, NNReal.smul_def,
    Real.coe_toNNReal _ (φ.nonneg_normed τ)]

/-- `A_η` maps `C_c^∞` into `C^∞`. -/
theorem contDiff_tavg_bump {ψ : E → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (tavg L (φ.normed volume) ψ) := by
  rw [tavg_bump_eq_convolution L φ hψ.continuous]
  haveI : IsFiniteMeasure ((volume : Measure E).withDensity
      fun τ => ((Real.toNNReal (φ.normed volume τ) : NNReal) : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal φ.integrable_normed.2
  exact hψc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_const (1 : ℝ)).locallyIntegrable hψ

/-- `A_η` commutes with weak derivatives. -/
theorem HasWeakDeriv.tavg_bump {w : E} {v g : E → ℂ} (h : HasWeakDeriv w v g) :
    HasWeakDeriv w (tavg L (φ.normed volume) v) (tavg L (φ.normed volume) g) := by
  obtain ⟨hv, hg, hvg⟩ := h
  refine ⟨tavg_bump_memLp L φ hv, tavg_bump_memLp L φ hg, fun θ hθ hθc => ?_⟩
  have hneg : (fun τ => φ.normed (volume : Measure E) (-τ)) = φ.normed volume :=
    funext fun τ => φ.normed_neg τ
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  have hdθ : MemLp (fun y => fderiv ℝ θ y w) 2 volume :=
    ((hθ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hθc.fderiv_apply ℝ w)
  have hθL : MemLp θ 2 volume := hθ.continuous.memLp_of_hasCompactSupport hθc
  calc ∫ y, tavg L (φ.normed volume) v y * fderiv ℝ θ y w
      = ∫ y, v y * tavg L (fun τ => φ.normed (volume : Measure E) (-τ))
          (fun z => fderiv ℝ θ z w) y :=
        integral_tavg_mul L (measurable_normed φ) φ.integrable_normed hv hdθ
    _ = ∫ y, v y * fderiv ℝ (tavg L (φ.normed volume) θ) y w := by
        rw [hneg]
        simp only [fderiv_tavg_apply L φ.integrable_normed hθ1 hθc]
    _ = -∫ y, g y * tavg L (φ.normed volume) θ y :=
        hvg _ (contDiff_tavg_bump L φ hθ hθc) (hasCompactSupport_tavg_bump L φ hθc)
    _ = -∫ y, tavg L (φ.normed volume) g y * θ y := by
        rw [integral_tavg_mul L (measurable_normed φ) φ.integrable_normed hg hθL, hneg]

end Smooth

end CConvexGromov.Standard.Mkh
