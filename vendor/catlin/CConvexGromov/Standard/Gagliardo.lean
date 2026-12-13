import CConvexGromov.Foundations.Sobolev
import CConvexGromov.Foundations.API.Sobolev
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The Gagliardo–Fourier fractional seminorm identity (`[cite:gagliardo]`)

This file proves the Gagliardo–Fourier fractional seminorm identity on `ℂⁿ ≃ ℝ²ⁿ`
(self-contained blueprint §R.6 `cite:gagliardo`, Di Nezza–Palatucci–Valdinoci 2012, Prop. 3.4;
Gagliardo 1957): for every `n ≥ 1` and `0 < s < 1`, there exists `A > 0` depending only on
`(n, s)` such that for all `f ∈ L²(ℂⁿ)`,
`∬ ‖f(x + h) - f(x)‖² ‖h‖^{-(2n + 2s)} dx dh = A ∫ ‖ξ‖^{2s} ‖𝓕 f(ξ)‖² dξ`
in `[0, ∞]`.
-/

namespace CConvexGromov.Standard

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal Real InnerProductSpace

/-! ### 1. Fourier–Plancherel multiplier representation of `gagliardoSeminormSqFn` -/

private noncomputable def fourierPhase {n : ℕ} (h ξ : Cn n) : ℂ :=
  (Real.fourierChar (@inner ℝ (Cn n) _ h ξ) : ℂ)

private lemma fourierPhase_zero_left {n : ℕ} (ξ : Cn n) :
    fourierPhase 0 ξ = 1 := by
  simp [fourierPhase]

private lemma fourierPhase_zero_right {n : ℕ} (h : Cn n) :
    fourierPhase h 0 = 1 := by
  simp [fourierPhase]

private lemma continuous_fourierPhase_uncurry {n : ℕ} :
    Continuous (fun p : Cn n × Cn n => fourierPhase p.1 p.2) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)))

private lemma continuous_fourierPhase {n : ℕ} (h : Cn n) :
    Continuous (fourierPhase h) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (Complex.continuous_re.comp (continuous_const.inner continuous_id)))

private lemma continuous_fourierPhase_left {n : ℕ} (ξ : Cn n) :
    Continuous (fun h : Cn n => fourierPhase h ξ) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (Complex.continuous_re.comp (continuous_id.inner continuous_const)))

private lemma norm_fourierPhase {n : ℕ} (h ξ : Cn n) :
    ‖fourierPhase h ξ‖ = 1 :=
  Circle.norm_coe _

private noncomputable def translateL2 {n : ℕ} (h : Cn n) : L2Fn n →ₗᵢ[ℂ] L2Fn n :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Cn n => x + h) (measurePreserving_add_right volume h)

private lemma coeFn_translateL2 {n : ℕ} (h : Cn n) (f : L2Fn n) :
    ((translateL2 h f : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + h) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume h)

private lemma memLp_fourierPhase_mul {n : ℕ} (h : Cn n) (g : L2Fn n) :
    MemLp (fun ξ : Cn n => fourierPhase h ξ * ((g : L2Fn n) : Cn n → ℂ) ξ) 2 volume := by
  have hbound : ∀ ξ : Cn n,
      ‖fourierPhase h ξ * ((g : L2Fn n) : Cn n → ℂ) ξ‖ ≤
        1 * ‖((g : L2Fn n) : Cn n → ℂ) ξ‖ := fun ξ => by
    rw [norm_mul, norm_fourierPhase]
  exact (Lp.memLp g).of_le_mul
    ((continuous_fourierPhase h).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall hbound)

private noncomputable def phaseMulL2 {n : ℕ} (h : Cn n) : L2Fn n →ₗᵢ[ℂ] L2Fn n where
  toFun g := (memLp_fourierPhase_mul h g).toLp _
  map_add' g₁ g₂ := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_fourierPhase_mul h (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_fourierPhase_mul h g₁).toLp _) ((memLp_fourierPhase_mul h g₂).toLp _),
      (memLp_fourierPhase_mul h g₁).coeFn_toLp,
      (memLp_fourierPhase_mul h g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂] with ξ h12 hadd hg1 hg2 hg12
    rw [h12, hadd, Pi.add_apply, hg1, hg2, hg12, Pi.add_apply, mul_add]
  map_smul' c g := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_fourierPhase_mul h (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_fourierPhase_mul h g).toLp _),
      (memLp_fourierPhase_mul h g).coeFn_toLp,
      Lp.coeFn_smul c g] with ξ hcg hsmul hg hcg0
    simp only [RingHom.id_apply]
    rw [hcg, hsmul, Pi.smul_apply, hg, hcg0, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' g := by
    have hsq : ‖((memLp_fourierPhase_mul h g).toLp _ : L2Fn n)‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← ENNReal.toReal_ofReal (sq_nonneg ‖((memLp_fourierPhase_mul h g).toLp _ : L2Fn n)‖),
        ← ENNReal.toReal_ofReal (sq_nonneg ‖g‖),
        ← L2Fn.lintegral_enorm_sq, ← L2Fn.lintegral_enorm_sq]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [(memLp_fourierPhase_mul h g).coeFn_toLp] with ξ hξ
      have hn : ‖fourierPhase h ξ‖ₑ = 1 := by
        rw [← ofReal_norm, norm_fourierPhase, ENNReal.ofReal_one]
      rw [hξ, enorm_mul, hn, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma coeFn_phaseMulL2 {n : ℕ} (h : Cn n) (g : L2Fn n) :
    ((phaseMulL2 h g : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ : Cn n => fourierPhase h ξ * ((g : L2Fn n) : Cn n → ℂ) ξ :=
  (memLp_fourierPhase_mul h g).coeFn_toLp

private lemma fourier_translateL2 {n : ℕ} (h : Cn n) (f : L2Fn n) :
    (FourierTransform.fourier (translateL2 h f) : L2Fn n) =
      phaseMulL2 h (FourierTransform.fourier f : L2Fn n) := by
  let p : L2Fn n → Prop := fun g =>
    (FourierTransform.fourier (translateL2 h g) : L2Fn n) =
      phaseMulL2 h (FourierTransform.fourier g : L2Fn n)
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := Cn n) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
    f ?_ ?_
  · refine isClosed_eq ?_ ?_
    · exact (Lp.fourierTransformₗᵢ (Cn n) ℂ).continuous.comp (translateL2 h).continuous
    · exact (phaseMulL2 h).continuous.comp (Lp.fourierTransformₗᵢ (Cn n) ℂ).continuous
  · intro φ
    dsimp only [p, SchwartzMap.toLpCLM_apply]
    let φ_h : SchwartzMap (Cn n) ℂ := φ.compSubConstCLM ℝ (-h)
    have h_trans : translateL2 h (φ.toLp 2 volume) = φ_h.toLp 2 volume := by
      rw [Lp.ext_iff]
      have h_shift : (fun x : Cn n => ((φ.toLp 2 volume : L2Fn n) : Cn n → ℂ) (x + h)) =ᵐ[volume]
          (fun x : Cn n => φ (x + h)) :=
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp 2 volume)
      filter_upwards [coeFn_translateL2 h (φ.toLp 2 volume), h_shift,
        φ_h.coeFn_toLp 2 volume] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      simp [φ_h, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
    rw [h_trans, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, Lp.ext_iff]
    filter_upwards [(FourierTransform.fourier φ_h).coeFn_toLp 2 volume,
      coeFn_phaseMulL2 h ((FourierTransform.fourier φ).toLp 2 volume),
      (FourierTransform.fourier φ).coeFn_toLp 2 volume] with ξ hξ1 hξ2 hξ3
    rw [hξ1, hξ2, hξ3]
    have h_comp : (φ_h : Cn n → ℂ) = (φ : Cn n → ℂ) ∘ fun x : Cn n => x + h := by
      funext x
      simp [φ_h, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
    have h_four := congr_fun (VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar volume (innerₗ (Cn n)) (φ : Cn n → ℂ) h) ξ
    change (FourierTransform.fourier (φ_h : Cn n → ℂ)) ξ =
      fourierPhase h ξ * (FourierTransform.fourier (φ : Cn n → ℂ)) ξ
    rw [h_comp]
    simpa [Real.fourier_eq, VectorFourier.fourierIntegral, fourierPhase, Circle.smul_def]
      using h_four

private lemma lintegral_enorm_sub_translate_sq {n : ℕ} (h : Cn n) (f : L2Fn n) :
    (∫⁻ x : Cn n,
      ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
    ∫⁻ ξ : Cn n,
      ‖fourierPhase h ξ - 1‖ₑ ^ 2 *
        ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
  have h_lhs : (∫⁻ x : Cn n,
        ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
      ∫⁻ x : Cn n, ‖((translateL2 h f - f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_translateL2 h f, Lp.coeFn_sub (translateL2 h f) f] with x hx1 hx2
    rw [hx2, Pi.sub_apply, hx1]
  have h_planch : ‖translateL2 h f - f‖ =
      ‖(FourierTransform.fourier (translateL2 h f) : L2Fn n) -
        (FourierTransform.fourier f : L2Fn n)‖ := by
    rw [← MeasureTheory.Lp.norm_fourier_eq (translateL2 h f - f),
      sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      ← sub_eq_add_neg]
  rw [h_lhs, L2Fn.lintegral_enorm_sq, h_planch, ← L2Fn.lintegral_enorm_sq, fourier_translateL2]
  refine lintegral_congr_ae ?_
  filter_upwards [
      Lp.coeFn_sub (phaseMulL2 h (FourierTransform.fourier f)) (FourierTransform.fourier f),
      coeFn_phaseMulL2 h (FourierTransform.fourier f)] with ξ hsub hmul
  rw [hsub, Pi.sub_apply, hmul]
  have h_alg : fourierPhase h ξ * ((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ -
      ((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ =
      (fourierPhase h ξ - 1) * ((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ := by ring
  rw [h_alg, enorm_mul, mul_pow]

private noncomputable def gagliardoMultiplier (n : ℕ) (s : ℝ) (ξ : Cn n) : ℝ≥0∞ :=
  ∫⁻ h : Cn n,
    ‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))

private lemma gagliardoSeminormSqFn_eq_multiplier {n : ℕ} (s : ℝ) (f : L2Fn n) :
    gagliardoSeminormSqFn s f =
      ∫⁻ ξ : Cn n,
        gagliardoMultiplier n s ξ *
          ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
  unfold gagliardoSeminormSqFn
  let F : Cn n → ℝ≥0∞ := fun ξ => ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
  have hF_meas : AEMeasurable F volume :=
    (Lp.aestronglyMeasurable (FourierTransform.fourier f : L2Fn n)).enorm.pow_const 2
  have h_ker_meas : Measurable (fun h : Cn n =>
      ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) :=
    (measurable_norm.pow_const _).ennreal_ofReal
  have h_step1 : ∀ h : Cn n,
      (∫⁻ x : Cn n,
        ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) =
      ∫⁻ ξ : Cn n,
        (‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) * F ξ := by
    intro h
    have h_fx_meas : AEMeasurable (fun x : Cn n =>
        ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) volume := by
      have hf_shift : AEStronglyMeasurable
          (fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + h)) volume :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (measurePreserving_add_right volume h).quasiMeasurePreserving
      exact (hf_shift.sub (Lp.aestronglyMeasurable f)).enorm.pow_const 2
    have h_fxi_meas : AEMeasurable (fun ξ : Cn n => ‖fourierPhase h ξ - 1‖ₑ ^ 2 * F ξ) volume :=
      (((continuous_fourierPhase h).sub continuous_const).measurable.enorm.pow_const 2).aemeasurable.mul
        hF_meas
    rw [lintegral_mul_const'' _ h_fx_meas, lintegral_enorm_sub_translate_sq h f,
      ← lintegral_mul_const'' _ h_fxi_meas]
    refine lintegral_congr fun ξ => ?_
    ring
  simp_rw [h_step1]
  have h_joint_meas : AEMeasurable (Function.uncurry fun h ξ : Cn n =>
      (‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) * F ξ)
      (volume.prod volume) := by
    have h1 : Measurable (fun p : Cn n × Cn n =>
        ‖fourierPhase p.1 p.2 - 1‖ₑ ^ 2 *
          ENNReal.ofReal (‖p.1‖ ^ (-(2 * (n : ℝ) + 2 * s)))) :=
      (((continuous_fourierPhase_uncurry.sub continuous_const).measurable.enorm.pow_const 2).mul
        (h_ker_meas.comp measurable_fst))
    exact h1.aemeasurable.mul hF_meas.comp_snd
  rw [lintegral_lintegral_swap h_joint_meas]
  refine lintegral_congr fun ξ => ?_
  have h_h_meas : Measurable (fun h : Cn n =>
      ‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) :=
    (((continuous_fourierPhase_left ξ).sub continuous_const).measurable.enorm.pow_const 2).mul
      h_ker_meas
  rw [lintegral_mul_const (F ξ) h_h_meas]
  rfl

/-! ### 2. Phase inequalities, Haar ball volume, and geometric series helper -/

private lemma norm_fourierPhase_sub_one_sq {n : ℕ} (h ξ : Cn n) :
    ‖fourierPhase h ξ - 1‖ ^ 2 = 4 * Real.sin (Real.pi * @inner ℝ (Cn n) _ h ξ) ^ 2 := by
  have h1 : fourierPhase h ξ =
      Complex.exp (Complex.I * ((2 * Real.pi * @inner ℝ (Cn n) _ h ξ : ℝ) : ℂ)) := by
    simp only [fourierPhase, Real.fourierChar_apply, mul_comm Complex.I]
  have h2 : (2 * Real.pi * @inner ℝ (Cn n) _ h ξ) / 2 = Real.pi * @inner ℝ (Cn n) _ h ξ := by
    ring
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, h2, Real.norm_eq_abs, sq_abs]
  ring

private lemma enorm_fourierPhase_sub_one_sq_eq_ofReal {n : ℕ} (h ξ : Cn n) :
    ‖fourierPhase h ξ - 1‖ₑ ^ 2 = ENNReal.ofReal (‖fourierPhase h ξ - 1‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma norm_fourierPhase_sub_one_sq_le_four {n : ℕ} (h ξ : Cn n) :
    ‖fourierPhase h ξ - 1‖ ^ 2 ≤ 4 := by
  rw [norm_fourierPhase_sub_one_sq]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * @inner ℝ (Cn n) _ h ξ)
  have hc0 := sq_nonneg (Real.cos (Real.pi * @inner ℝ (Cn n) _ h ξ))
  nlinarith

private lemma norm_fourierPhase_sub_one_sq_le_quad {n : ℕ} (h ξ : Cn n) :
    ‖fourierPhase h ξ - 1‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖h‖ ^ 2 := by
  rw [norm_fourierPhase_sub_one_sq]
  set t : ℝ := @inner ℝ (Cn n) _ h ξ
  have h1 : |Real.sin (Real.pi * t)| ≤ Real.pi * (‖h‖ * ‖ξ‖) := by
    calc |Real.sin (Real.pi * t)|
        ≤ |Real.pi * t| := Real.abs_sin_le_abs
      _ = Real.pi * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ Real.pi * (‖h‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm h ξ) Real.pi_pos.le
  have hsq : Real.sin (Real.pi * t) ^ 2 ≤ (Real.pi * (‖h‖ * ‖ξ‖)) ^ 2 := by
    rw [← sq_abs (Real.sin (Real.pi * t))]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

private lemma two_le_norm_fourierPhase_sub_one_sq {n : ℕ} {h ξ : Cn n}
    (hlo : 1 / 4 ≤ @inner ℝ (Cn n) _ h ξ) (hhi : @inner ℝ (Cn n) _ h ξ ≤ 3 / 4) :
    2 ≤ ‖fourierPhase h ξ - 1‖ ^ 2 := by
  rw [norm_fourierPhase_sub_one_sq]
  set x : ℝ := Real.pi * @inner ℝ (Cn n) _ h ξ
  have h_double : 4 * Real.sin x ^ 2 = 2 * (1 - Real.cos (2 * x)) := by
    have hcos : Real.cos (2 * x) = Real.cos x * Real.cos x - Real.sin x * Real.sin x := by
      rw [two_mul, Real.cos_add]
    have hpyth := Real.sin_sq_add_cos_sq x
    nlinarith
  have h_cos_nonpos : Real.cos (2 * x) ≤ 0 := by
    have hx_lo : Real.pi * (1 / 4) ≤ x :=
      mul_le_mul_of_nonneg_left hlo Real.pi_pos.le
    have hx_hi : x ≤ Real.pi * (3 / 4) :=
      mul_le_mul_of_nonneg_left hhi Real.pi_pos.le
    have h_nonneg : 0 ≤ Real.cos (2 * x - Real.pi) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have h_eq2 : Real.cos (2 * x) = -Real.cos (2 * x - Real.pi) := by
      have h_eq : 2 * x = (2 * x - Real.pi) + Real.pi := by ring
      conv_lhs => rw [h_eq, Real.cos_add_pi]
    linarith
  linarith

private noncomputable def unitBallVol (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Cn n) 1)).toReal

private lemma unitBallVol_pos (n : ℕ) : 0 < unitBallVol n :=
  ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Cn n) zero_lt_one).ne'
    measure_ball_lt_top.ne

private lemma volume_ball_eq {n : ℕ} (x : Cn n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ (2 * n) * unitBallVol n) := by
  rw [volume.addHaar_ball_of_pos x hr, finrank_real_cn,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Cn n)) (r := 1)).ne,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  rfl

private lemma tsum_ofReal_mul_geom {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' m : ℕ, ENNReal.ofReal (A * q ^ m)) = ENNReal.ofReal (A * (1 - q)⁻¹) := by
  have h1 : ∀ m : ℕ, ENNReal.ofReal (A * q ^ m) = ENNReal.ofReal A * (ENNReal.ofReal q) ^ m :=
    fun m => by rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_pow hq0]
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 hq0, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq1),
    ← ENNReal.ofReal_mul hA]

/-! ### 3. Positivity and finiteness of `gagliardoMultiplier` -/

private lemma gagliardoMultiplier_pos_of_norm_eq_one {n : ℕ} {s : ℝ} (hs : 0 < s)
    {ω : Cn n} (hω : ‖ω‖ = 1) :
    0 < gagliardoMultiplier n s ω := by
  let h₀ : Cn n := (1 / 2 : ℝ) • ω
  let ρ : ℝ := 1 / 4
  have hρ_pos : 0 < ρ := by dsimp [ρ]; norm_num
  have hh₀_norm : ‖h₀‖ = 1 / 2 := by
    dsimp [h₀]
    rw [norm_smul, hω]
    norm_num
  have hh₀_inner : @inner ℝ (Cn n) _ h₀ ω = 1 / 2 := by
    change @inner ℝ (Cn n) _ ((1 / 2 : ℝ) • ω) ω = 1 / 2
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
    norm_num
  have hα_nn : 0 ≤ 2 * (n : ℝ) + 2 * s := by positivity
  have h_ball_pt : ∀ h ∈ Metric.ball h₀ ρ,
      ENNReal.ofReal 2 ≤
        ‖fourierPhase h ω - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
    intro h hh
    rw [Metric.mem_ball, dist_eq_norm] at hh
    have hh_pos : 0 < ‖h‖ := by
      have htri := norm_sub_norm_le h₀ (h₀ - h)
      rw [sub_sub_cancel, norm_sub_rev] at htri
      dsimp [ρ] at hh
      linarith [hh₀_norm]
    have hh_le_one : ‖h‖ ≤ 1 := by
      have htri := norm_add_le h₀ (h - h₀)
      rw [add_sub_cancel] at htri
      dsimp [ρ] at hh
      linarith [hh₀_norm]
    have h_inner_diff : |@inner ℝ (Cn n) _ h ω - 1 / 2| < 1 / 4 := by
      have hsub : @inner ℝ (Cn n) _ h ω - 1 / 2 = @inner ℝ (Cn n) _ (h - h₀) ω := by
        rw [inner_sub_left, hh₀_inner]
      rw [hsub]
      calc |@inner ℝ (Cn n) _ (h - h₀) ω|
          ≤ ‖h - h₀‖ * ‖ω‖ := abs_real_inner_le_norm (h - h₀) ω
        _ < ρ * 1 := by rw [hω]; linarith
        _ = 1 / 4 := by dsimp [ρ]; norm_num
    have h_phase_lo : 2 ≤ ‖fourierPhase h ω - 1‖ ^ 2 := by
      rw [abs_lt] at h_inner_diff
      exact two_le_norm_fourierPhase_sub_one_sq (by linarith) (by linarith)
    have h_pow_lo : 1 ≤ ‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)) := by
      have h1 : ‖h‖ ^ (2 * (n : ℝ) + 2 * s) ≤ 1 :=
        Real.rpow_le_one hh_pos.le hh_le_one hα_nn
      have h2 := inv_anti₀ (Real.rpow_pos_of_pos hh_pos (2 * (n : ℝ) + 2 * s)) h1
      rwa [inv_one, ← Real.rpow_neg hh_pos.le] at h2
    rw [enorm_fourierPhase_sub_one_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have h_vol_pos : 0 < volume (Metric.ball h₀ ρ) := Metric.measure_ball_pos volume h₀ hρ_pos
  have h_lo : ENNReal.ofReal 2 * volume (Metric.ball h₀ ρ) ≤ gagliardoMultiplier n s ω := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_ball h_ball_pt).trans
      (setLIntegral_le_lintegral (Metric.ball h₀ ρ) _)
  exact lt_of_lt_of_le
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr zero_lt_two).ne' h_vol_pos.ne') h_lo

private def innerShell (n : ℕ) (k : ℕ) : Set (Cn n) :=
  {h : Cn n | (2⁻¹ : ℝ) ^ (k + 1) ≤ ‖h‖ ∧ ‖h‖ < (2⁻¹ : ℝ) ^ k}

private def outerShell (n : ℕ) (k : ℕ) : Set (Cn n) :=
  {h : Cn n | (2 : ℝ) ^ k ≤ ‖h‖ ∧ ‖h‖ < (2 : ℝ) ^ (k + 1)}

private lemma measurableSet_innerShell (n : ℕ) (k : ℕ) :
    MeasurableSet (innerShell n k) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

private lemma measurableSet_outerShell (n : ℕ) (k : ℕ) :
    MeasurableSet (outerShell n k) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

private lemma mem_iUnion_innerShell {n : ℕ} {h : Cn n}
    (hh0 : 0 < ‖h‖) (hh1 : ‖h‖ < 1) :
    h ∈ ⋃ k : ℕ, innerShell n k := by
  classical
  have hex : ∃ k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) ≤ ‖h‖ := by
    refine ⟨⌈‖h‖⁻¹⌉₊, ?_⟩
    have h1 : ‖h‖⁻¹ < (((⌈‖h‖⁻¹⌉₊ + 1 : ℕ) : ℝ)) := by
      push_cast
      linarith [Nat.le_ceil ‖h‖⁻¹]
    have h2 : (((⌈‖h‖⁻¹⌉₊ + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (⌈‖h‖⁻¹⌉₊ + 1) := by
      have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (⌈‖h‖⁻¹⌉₊ + 1)
      linarith
    rw [inv_pow]
    exact inv_le_of_inv_le₀ hh0 (h1.le.trans h2)
  let k₀ : ℕ := Nat.find hex
  refine Set.mem_iUnion.mpr ⟨k₀, Nat.find_spec hex, ?_⟩
  cases hk : k₀ with
  | zero => simpa using hh1
  | succ m =>
    change Nat.find hex = m + 1 at hk
    have hm_lt : m < Nat.find hex := by omega
    exact lt_of_not_ge (Nat.find_min hex hm_lt)

private lemma mem_iUnion_outerShell {n : ℕ} {h : Cn n} (hh1 : 1 ≤ ‖h‖) :
    h ∈ ⋃ k : ℕ, outerShell n k := by
  classical
  have hex : ∃ k : ℕ, ‖h‖ < (2 : ℝ) ^ (k + 1) := by
    refine ⟨⌊‖h‖⌋₊, ?_⟩
    have h1 : ‖h‖ < (((⌊‖h‖⌋₊ + 1 : ℕ) : ℝ)) := by
      push_cast
      exact Nat.lt_floor_add_one ‖h‖
    have h2 : (((⌊‖h‖⌋₊ + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (⌊‖h‖⌋₊ + 1) := by
      have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (⌊‖h‖⌋₊ + 1)
      norm_num at hbern
      push_cast
      linarith
    exact h1.trans_le h2
  let k₀ : ℕ := Nat.find hex
  refine Set.mem_iUnion.mpr ⟨k₀, ?_, Nat.find_spec hex⟩
  cases hk : k₀ with
  | zero => simpa using hh1
  | succ m =>
    change Nat.find hex = m + 1 at hk
    have hm_lt : m < Nat.find hex := by omega
    exact le_of_not_gt (Nat.find_min hex hm_lt)

private lemma gagliardoMultiplier_lt_top {n : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (ξ : Cn n) :
    gagliardoMultiplier n s ξ < ⊤ := by
  have hs_pos : 0 < s := hs.1
  have hvol_pos : 0 < unitBallVol n := unitBallVol_pos n
  set α : ℝ := 2 * (n : ℝ) + 2 * s
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let g : Cn n → ℝ≥0∞ := fun h =>
    ‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-α))
  let S₀ : Set (Cn n) := {h : Cn n | 0 < ‖h‖}
  have hS₀_meas : MeasurableSet S₀ := measurableSet_lt measurable_const measurable_norm
  have h_compl : ∫⁻ h in S₀ᶜ, g h = 0 := by
    have hae : ∀ h ∈ S₀ᶜ, g h = 0 := by
      intro h hh
      have hh0 : h = 0 := norm_le_zero_iff.mp (not_lt.mp hh)
      simp [g, hh0, fourierPhase_zero_left]
    rw [setLIntegral_congr_fun hS₀_meas.compl hae]
    simp
  have h_eq_S₀ : gagliardoMultiplier n s ξ = ∫⁻ h in S₀, g h := by
    unfold gagliardoMultiplier
    have hsplit := lintegral_add_compl (μ := volume (α := Cn n)) g hS₀_meas
    rw [h_compl, add_zero] at hsplit
    exact hsplit.symm
  have h_sub : S₀ ⊆ (⋃ k : ℕ, innerShell n k) ∪ (⋃ k : ℕ, outerShell n k) := by
    intro h hh
    by_cases hh1 : ‖h‖ < 1
    · exact Set.mem_union_left _ (mem_iUnion_innerShell hh hh1)
    · exact Set.mem_union_right _ (mem_iUnion_outerShell (not_lt.mp hh1))
  let A₁ : ℝ := (2 : ℝ) ^ α * unitBallVol n * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2
  let q₁ : ℝ := (2 : ℝ) ^ (-2 * (1 - s))
  have hq₁_pos : 0 < q₁ := Real.rpow_pos_of_pos zero_lt_two _
  have hq₁_lt : q₁ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hs.2])
  have h_inner_shell : ∀ k : ℕ,
      (∫⁻ h in innerShell n k, g h) ≤ ENNReal.ofReal (A₁ * q₁ ^ k) := by
    intro k
    have h_pt : ∀ h ∈ innerShell n k,
        g h ≤ ENNReal.ofReal ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 *
          (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) := by
      intro h hh
      have hk1_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
      have hh_pos : 0 < ‖h‖ := lt_of_lt_of_le hk1_pos hh.1
      have h_ph : ‖fourierPhase h ξ - 1‖ ^ 2 ≤
          (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 :=
        (norm_fourierPhase_sub_one_sq_le_quad h ξ).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg h) hh.2.le 2) (by positivity))
      have h_pow : ‖h‖ ^ (-α) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) := by
        have h1 : ((2⁻¹ : ℝ) ^ (k + 1)) ^ α ≤ ‖h‖ ^ α :=
          Real.rpow_le_rpow hk1_pos.le hh.1 hα_pos.le
        have h2 : (‖h‖ ^ α)⁻¹ ≤ (((2⁻¹ : ℝ) ^ (k + 1)) ^ α)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hk1_pos α) h1
        have h3 : (((2⁻¹ : ℝ) ^ (k + 1)) ^ α)⁻¹ = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) := by
          rw [inv_pow, Real.inv_rpow (by positivity), inv_inv, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two]
        rw [Real.rpow_neg hh_pos.le, ← h3]
        exact h2
      dsimp only [g]
      rw [enorm_fourierPhase_sub_one_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul h_ph h_pow (Real.rpow_nonneg hh_pos.le _) (by positivity))
    have h_vol : volume (innerShell n k) ≤
        ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n) := by
      have hsub : innerShell n k ⊆ Metric.ball (0 : Cn n) ((2⁻¹ : ℝ) ^ k) := fun h hh => by
        rw [Metric.mem_ball, dist_zero_right]; exact hh.2
      exact (measure_mono hsub).trans (volume_ball_eq (0 : Cn n) (by positivity)).le
    calc (∫⁻ h in innerShell n k, g h)
        ≤ ∫⁻ _ in innerShell n k,
            ENNReal.ofReal ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 *
              (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) :=
          setLIntegral_mono' (measurableSet_innerShell n k) h_pt
      _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 *
              (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
            ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n) := by
          rw [setLIntegral_const]; gcongr
      _ = ENNReal.ofReal (A₁ * q₁ ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h_exp : ((2⁻¹ : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) *
              ((2⁻¹ : ℝ) ^ k) ^ (2 * n) = (2 : ℝ) ^ α * q₁ ^ k := by
            have hi1 : ((2⁻¹ : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (-(((k * 2 : ℕ) : ℝ))) := by
              rw [← pow_mul, inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two]
            have hi2 : ((2⁻¹ : ℝ) ^ k) ^ (2 * n) = (2 : ℝ) ^ (-(((k * (2 * n) : ℕ) : ℝ))) := by
              rw [← pow_mul, inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two]
            have hqk : q₁ ^ k = (2 : ℝ) ^ (-2 * (1 - s) * (k : ℝ)) := by
              dsimp [q₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            rw [hi1, hi2, hqk, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
              ← Real.rpow_add zero_lt_two]
            congr 1; push_cast; dsimp [α]; ring
          calc (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 *
                  (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) * (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n)
              = (((2⁻¹ : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) *
                  ((2⁻¹ : ℝ) ^ k) ^ (2 * n)) *
                  (unitBallVol n * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := by ring
            _ = A₁ * q₁ ^ k := by rw [h_exp]; dsimp [A₁]; ring
  let A₂ : ℝ := (2 : ℝ) ^ (2 * (n : ℝ)) * unitBallVol n * 4
  let q₂ : ℝ := (2 : ℝ) ^ (-2 * s)
  have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos zero_lt_two _
  have hq₂_lt : q₂ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hs.1])
  have h_outer_shell : ∀ k : ℕ,
      (∫⁻ h in outerShell n k, g h) ≤ ENNReal.ofReal (A₂ * q₂ ^ k) := by
    intro k
    have h_pt : ∀ h ∈ outerShell n k,
        g h ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ (-((k : ℝ) * α))) := by
      intro h hh
      have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hh_pos : 0 < ‖h‖ := lt_of_lt_of_le hk_pos hh.1
      have h_pow : ‖h‖ ^ (-α) ≤ (2 : ℝ) ^ (-((k : ℝ) * α)) := by
        have h1 : ((2 : ℝ) ^ k) ^ α ≤ ‖h‖ ^ α :=
          Real.rpow_le_rpow hk_pos.le hh.1 hα_pos.le
        have h2 : (‖h‖ ^ α)⁻¹ ≤ (((2 : ℝ) ^ k) ^ α)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hk_pos α) h1
        have h3 : (((2 : ℝ) ^ k) ^ α)⁻¹ = (2 : ℝ) ^ (-((k : ℝ) * α)) := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_neg zero_le_two]
        rw [Real.rpow_neg hh_pos.le, ← h3]
        exact h2
      dsimp only [g]
      rw [enorm_fourierPhase_sub_one_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul (norm_fourierPhase_sub_one_sq_le_four h ξ) h_pow
          (Real.rpow_nonneg hh_pos.le _) zero_le_four)
    have h_vol : volume (outerShell n k) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (2 * n) * unitBallVol n) := by
      have hsub : outerShell n k ⊆ Metric.ball (0 : Cn n) ((2 : ℝ) ^ (k + 1)) := fun h hh => by
        rw [Metric.mem_ball, dist_zero_right]; exact hh.2
      exact (measure_mono hsub).trans (volume_ball_eq (0 : Cn n) (by positivity)).le
    calc (∫⁻ h in outerShell n k, g h)
        ≤ ∫⁻ _ in outerShell n k, ENNReal.ofReal (4 * (2 : ℝ) ^ (-((k : ℝ) * α))) :=
          setLIntegral_mono' (measurableSet_outerShell n k) h_pt
      _ ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ (-((k : ℝ) * α))) *
            ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (2 * n) * unitBallVol n) := by
          rw [setLIntegral_const]; gcongr
      _ = ENNReal.ofReal (A₂ * q₂ ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h_exp : (2 : ℝ) ^ (-((k : ℝ) * α)) * ((2 : ℝ) ^ (k + 1)) ^ (2 * n) =
              (2 : ℝ) ^ (2 * (n : ℝ)) * q₂ ^ k := by
            have ho : ((2 : ℝ) ^ (k + 1)) ^ (2 * n) = (2 : ℝ) ^ ((((k + 1) * (2 * n) : ℕ) : ℝ)) := by
              rw [← pow_mul, ← Real.rpow_natCast]
            have hqk : q₂ ^ k = (2 : ℝ) ^ (-2 * s * (k : ℝ)) := by
              dsimp [q₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            rw [ho, hqk, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
            congr 1; push_cast; dsimp [α]; ring
          calc 4 * (2 : ℝ) ^ (-((k : ℝ) * α)) * (((2 : ℝ) ^ (k + 1)) ^ (2 * n) * unitBallVol n)
              = ((2 : ℝ) ^ (-((k : ℝ) * α)) * ((2 : ℝ) ^ (k + 1)) ^ (2 * n)) *
                  (unitBallVol n * 4) := by ring
            _ = A₂ * q₂ ^ k := by rw [h_exp]; dsimp [A₂]; ring
  calc gagliardoMultiplier n s ξ
      = ∫⁻ h in S₀, g h := h_eq_S₀
    _ ≤ ∫⁻ h in (⋃ k : ℕ, innerShell n k) ∪ (⋃ k : ℕ, outerShell n k), g h :=
        lintegral_mono' (Measure.restrict_mono h_sub le_rfl) le_rfl
    _ ≤ (∫⁻ h in ⋃ k : ℕ, innerShell n k, g h) + (∫⁻ h in ⋃ k : ℕ, outerShell n k, g h) :=
        lintegral_union_le _ _ _
    _ ≤ (∑' k : ℕ, ∫⁻ h in innerShell n k, g h) + (∑' k : ℕ, ∫⁻ h in outerShell n k, g h) :=
        add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)
    _ ≤ (∑' k : ℕ, ENNReal.ofReal (A₁ * q₁ ^ k)) + (∑' k : ℕ, ENNReal.ofReal (A₂ * q₂ ^ k)) :=
        add_le_add (ENNReal.tsum_le_tsum h_inner_shell) (ENNReal.tsum_le_tsum h_outer_shell)
    _ = ENNReal.ofReal (A₁ * (1 - q₁)⁻¹) + ENNReal.ofReal (A₂ * (1 - q₂)⁻¹) := by
        have hA₁_nn : 0 ≤ A₁ := by dsimp [A₁]; positivity
        have hA₂_nn : 0 ≤ A₂ := by dsimp [A₂]; positivity
        rw [tsum_ofReal_mul_geom hA₁_nn hq₁_pos.le hq₁_lt,
          tsum_ofReal_mul_geom hA₂_nn hq₂_pos.le hq₂_lt]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-! ### 4. Orthogonal invariance and homogeneous scaling of `gagliardoMultiplier` -/

private noncomputable def householderReflection {n : ℕ} {u : Cn n} (hu : u ≠ 0) :
    Cn n ≃ₗᵢ[ℝ] Cn n := by
  let f : Cn n → Cn n := fun x => x - ((2 / ‖u‖ ^ 2) * @inner ℝ (Cn n) _ u x) • u
  have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
  have h_inv : Function.Involutive f := fun x => by
    dsimp only [f]
    set t : ℝ := @inner ℝ (Cn n) _ u x
    have h_inner : @inner ℝ (Cn n) _ u (x - ((2 / ‖u‖ ^ 2) * t) • u) = -t := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      change t - (2 / ‖u‖ ^ 2 * t) * ‖u‖ ^ 2 = -t
      field_simp [hu_sq_ne]
      ring
    rw [h_inner]
    have h_coef : (2 / ‖u‖ ^ 2) * (-t) = -((2 / ‖u‖ ^ 2) * t) := by ring
    rw [h_coef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  exact
    { toFun := f
      invFun := f
      left_inv := h_inv
      right_inv := h_inv
      map_add' := fun x y => by
        dsimp only [f]
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun a x => by
        dsimp only [f]
        simp only [RingHom.id_apply, real_inner_smul_right, smul_sub]
        rw [← mul_smul]
        congr 2
        ring
      norm_map' := fun x => by
        dsimp only [f]
        set t : ℝ := @inner ℝ (Cn n) _ u x
        set a : ℝ := (2 / ‖u‖ ^ 2) * t
        have hsq : ‖x - a • u‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u x,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          change ‖x‖ ^ 2 - 2 * (a * t) + a ^ 2 * ‖u‖ ^ 2 = ‖x‖ ^ 2
          dsimp only [a]
          field_simp [hu_sq_ne]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma exists_linearIsometryEquiv_unit {n : ℕ} {ω₁ ω₂ : Cn n}
    (hω₁ : ‖ω₁‖ = 1) (hω₂ : ‖ω₂‖ = 1) :
    ∃ R : Cn n ≃ₗᵢ[ℝ] Cn n, R ω₁ = ω₂ := by
  by_cases hne : ω₁ = ω₂
  · exact ⟨LinearIsometryEquiv.refl ℝ (Cn n), hne⟩
  · have hu : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨householderReflection hu, ?_⟩
    change (ω₁ - ((2 / ‖ω₁ - ω₂‖ ^ 2) * @inner ℝ (Cn n) _ (ω₁ - ω₂) ω₁) • (ω₁ - ω₂)) = ω₂
    set u : Cn n := ω₁ - ω₂
    have hu_sq : ‖u‖ ^ 2 = 2 * (1 - @inner ℝ (Cn n) _ ω₁ ω₂) := by
      dsimp only [u]
      rw [norm_sub_sq_real, hω₁, hω₂]
      ring
    have hu_in : @inner ℝ (Cn n) _ u ω₁ = 1 - @inner ℝ (Cn n) _ ω₁ ω₂ := by
      dsimp only [u]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hω₁, real_inner_comm ω₂ ω₁]
      ring
    have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
    have h_coef : (2 / ‖u‖ ^ 2) * @inner ℝ (Cn n) _ u ω₁ = 1 := by
      have h2 : @inner ℝ (Cn n) _ u ω₁ = ‖u‖ ^ 2 / 2 := by linarith [hu_sq, hu_in]
      rw [h2]
      field_simp [hu_sq_ne]
    rw [h_coef, one_smul]
    dsimp only [u]
    abel

private lemma gagliardoMultiplier_eq_of_norm_eq_one {n : ℕ} (s : ℝ) {ω₁ ω₂ : Cn n}
    (hω₁ : ‖ω₁‖ = 1) (hω₂ : ‖ω₂‖ = 1) :
    gagliardoMultiplier n s ω₁ = gagliardoMultiplier n s ω₂ := by
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_unit hω₂ hω₁
  let G : Cn n → Cn n → ℝ≥0∞ := fun ξ h =>
    ‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))
  have h_inv := R.measurePreserving.lintegral_comp_emb
    R.toMeasurableEquiv.measurableEmbedding (G ω₁)
  calc gagliardoMultiplier n s ω₁
      = ∫⁻ h : Cn n, G ω₁ h := rfl
    _ = ∫⁻ k : Cn n, G ω₁ (R k) := h_inv.symm
    _ = ∫⁻ k : Cn n, G ω₂ k := by
        refine lintegral_congr fun k => ?_
        have h_in : @inner ℝ (Cn n) _ (R k) ω₁ = @inner ℝ (Cn n) _ k ω₂ := by
          rw [← hR, R.inner_map_map k ω₂]
        simp only [G, fourierPhase, h_in, R.norm_map]
    _ = gagliardoMultiplier n s ω₂ := rfl

private lemma gagliardoMultiplier_smul_pos {n : ℕ} (s : ℝ) {r : ℝ} (hr : 0 < r) (ω : Cn n) :
    gagliardoMultiplier n s (r • ω) =
      ENNReal.ofReal (r ^ (2 * s)) * gagliardoMultiplier n s ω := by
  set α : ℝ := 2 * (n : ℝ) + 2 * s
  let G : Cn n → Cn n → ℝ≥0∞ := fun ξ h =>
    ‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-α))
  have h_pt : ∀ h : Cn n, G (r • ω) h = ENNReal.ofReal (r ^ α) * G ω (r • h) := by
    intro h
    have h_ph : fourierPhase h (r • ω) = fourierPhase (r • h) ω := by
      simp only [fourierPhase, real_inner_smul_right, real_inner_smul_left]
    have h_norm : ‖h‖ = r⁻¹ * ‖r • h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel_left₀ hr.ne']
    have h_pow : ‖h‖ ^ (-α) = r ^ α * ‖r • h‖ ^ (-α) := by
      rw [h_norm, Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg _),
        Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]
    dsimp only [G]
    rw [h_ph, h_pow, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le α), mul_left_comm]
  let e : Cn n ≃ᵐ Cn n := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
  have h_haar : (∫⁻ h : Cn n, G ω (r • h)) =
      ENNReal.ofReal ((r ^ (2 * n))⁻¹) * gagliardoMultiplier n s ω := by
    calc (∫⁻ h : Cn n, G ω (r • h))
        = ∫⁻ h : Cn n, G ω (e h) := rfl
      _ = ∫⁻ k : Cn n, G ω k ∂(Measure.map e volume) := (lintegral_map_equiv (G ω) e).symm
      _ = ENNReal.ofReal ((r ^ (2 * n))⁻¹) * gagliardoMultiplier n s ω := by
          change (∫⁻ k : Cn n, G ω k ∂(Measure.map (r • ·) volume)) = _
          rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure, smul_eq_mul,
            finrank_real_cn, abs_of_pos (inv_pos.mpr (pow_pos hr (2 * n)))]
          rfl
  calc gagliardoMultiplier n s (r • ω)
      = ∫⁻ h : Cn n, ENNReal.ofReal (r ^ α) * G ω (r • h) := lintegral_congr h_pt
    _ = ENNReal.ofReal (r ^ α) * ∫⁻ h : Cn n, G ω (r • h) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = (ENNReal.ofReal (r ^ α) * ENNReal.ofReal ((r ^ (2 * n))⁻¹)) *
          gagliardoMultiplier n s ω := by rw [h_haar, mul_assoc]
    _ = ENNReal.ofReal (r ^ (2 * s)) * gagliardoMultiplier n s ω := by
        congr 1
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le α)]
        congr 1
        have hR_split : r ^ α = r ^ (2 * n) * r ^ (2 * s) := by
          have hcast : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
          dsimp [α]
          rw [hcast, Real.rpow_add hr, Real.rpow_natCast]
        rw [hR_split, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-! ### 5. Main Gagliardo–Fourier identity (`gagliardo_equiv_core`) -/

/-- [cite:gagliardo] Di Nezza–Palatucci–Valdinoci (2012, Prop. 3.4) / Gagliardo (1957),
blueprint Theorem `cite:gagliardo`: for `n ≥ 1` and `0 < s < 1`, there is `A > 0`
such that `∬ |f(x+h) - f(x)|² |h|^{-(2n+2s)} dx dh = A ∫ |ξ|^{2s} |f̂(ξ)|² dξ` for all
`f ∈ L²(ℂⁿ)`. -/
theorem gagliardo_equiv_core {n : ℕ} (hn : 1 ≤ n) (s : ℝ) (hs : 0 < s ∧ s < 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ f : L2Fn n, gagliardoSeminormSqFn s f =
        ENNReal.ofReal A * ∫⁻ ξ : Cn n,
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
  let e₀ : Cn n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let A_enn : ℝ≥0∞ := gagliardoMultiplier n s e₀
  have hA_pos_enn : 0 < A_enn := gagliardoMultiplier_pos_of_norm_eq_one hs.1 he₀
  have hA_lt_top : A_enn < ⊤ := gagliardoMultiplier_lt_top hs e₀
  let A : ℝ := A_enn.toReal
  have hA_pos : 0 < A := ENNReal.toReal_pos hA_pos_enn.ne' hA_lt_top.ne
  have hA_ofReal : ENNReal.ofReal A = gagliardoMultiplier n s e₀ :=
    ENNReal.ofReal_toReal hA_lt_top.ne
  have h_mult : ∀ ξ : Cn n,
      gagliardoMultiplier n s ξ = ENNReal.ofReal A * ENNReal.ofReal (‖ξ‖ ^ (2 * s)) := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 : gagliardoMultiplier n s 0 = 0 := by
        unfold gagliardoMultiplier
        simp [fourierPhase_zero_right]
      rw [h0, norm_zero, Real.zero_rpow (by linarith [hs.1]), ENNReal.ofReal_zero, mul_zero]
    · set r : ℝ := ‖ξ‖
      have hr : 0 < r := norm_pos_iff.mpr hξ
      let ω : Cn n := r⁻¹ • ξ
      have hω : ‖ω‖ = 1 := by
        dsimp [ω, r]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
      have hrω : r • ω = ξ := by
        dsimp [ω]
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [← hrω, gagliardoMultiplier_smul_pos s hr ω,
        gagliardoMultiplier_eq_of_norm_eq_one s hω he₀, ← hA_ofReal, mul_comm]
  refine ⟨A, hA_pos, fun f => ?_⟩
  rw [gagliardoSeminormSqFn_eq_multiplier s f]
  simp_rw [h_mult, mul_assoc]
  exact lintegral_const_mul' (ENNReal.ofReal A) _ ENNReal.ofReal_ne_top

/-- Full two-sided Gagliardo–Sobolev norm equivalence derived from `gagliardo_equiv_core`
and Plancherel (`gagliardo_equiv_of_core`). -/
theorem gagliardo_equiv {n : ℕ} (hn : 1 ≤ n) (s : ℝ) (hs : 0 < s ∧ s < 1) :
    ∃ A c₁ c₂ : ℝ, 0 < A ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ f : L2Fn n, gagliardoSeminormSqFn s f =
        ENNReal.ofReal A * ∫⁻ ξ : Cn n,
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) ∧
      (∀ f : L2Fn n,
        ENNReal.ofReal c₁ * sobolevNormSqFn s 0 f ≤
          ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f ∧
        ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f ≤
          ENNReal.ofReal c₂ * sobolevNormSqFn s 0 f) :=
  gagliardo_equiv_of_core s hs (gagliardo_equiv_core hn s hs)

end CConvexGromov.Standard
