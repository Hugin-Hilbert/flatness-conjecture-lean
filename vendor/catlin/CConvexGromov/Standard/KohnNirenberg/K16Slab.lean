import CConvexGromov.Standard.KohnNirenberg.K1Defs
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Helpers for node 18.27.16: operators commuting with characters commute with slab cut-offs

* `setIntegral_preimage_eq_zero`: if `H ∈ L¹(μ)` and `∫ e^{i t π(x)} H(x) dμ = 0` for every
 `t ∈ ℝ`, then `∫_{π⁻¹ A} H dμ = 0` for every measurable `A ⊆ ℝ`. (Uniqueness of the
 characteristic function, `Measure.ext_of_charFun`, applied to the push-forwards along `π` of
 `(Re H)^± μ` and `(Im H)^± μ`.)
* `coeFn_mulFn_of_bdd`, `inner_mulFn_left`: multiplication by a bounded measurable function.
* `coeFn_slabMul`, `inner_slabMul_left`, `norm_slabMul_le`, `slabMul_eq_self_of_ae`,
 `slabMul_ae_eq_zero_compl`: the slab cut-off `slabMul e A`.
* `commute_slabMul_of_commute_char`: a symmetric bounded operator on `L²` that commutes with
 multiplication by every character `x ↦ e^{2πi t⟨x,e⟩}` commutes with `slabMul e A` for every
 measurable `A`. Weakly: `⟪T(1_S w), v⟫ - ⟪1_S T w, v⟫ = ∫_S (⟨w, Tv⟩ - ⟨Tw, v⟩)`, and the
 commutation with the characters says that the Fourier transform of the push-forward of
 `(⟨w, Tv⟩ - ⟨Tw, v⟩) dx` along `x ↦ ⟨x, e⟩` vanishes.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

section Abstract

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {π : X → ℝ}

lemma aestronglyMeasurable_charExp (hπ : Measurable π) (t : ℝ) :
    AEStronglyMeasurable (fun x => Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I)) μ :=
  (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
    (measurable_const.mul hπ)).mul measurable_const)).aestronglyMeasurable

lemma integrable_charExp_mul (hπ : Measurable π) {H : X → ℂ} (hH : Integrable H μ) (t : ℝ) :
    Integrable (fun x => Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * H x) μ :=
  hH.bdd_mul (aestronglyMeasurable_charExp hπ t)
    (Filter.Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

/-- The characteristic function of the push-forward along `π` of `g⁺ μ`. -/
lemma charFun_map_withDensity (hπ : Measurable π) {g : X → ℝ} (hg : Integrable g μ) (t : ℝ) :
    charFun ((μ.withDensity fun x => ENNReal.ofReal (g x)).map π) t =
      ∫ x, Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * ((max (g x) 0 : ℝ) : ℂ) ∂μ := by
  rw [charFun_apply_real, integral_map hπ.aemeasurable
    (by fun_prop : Continuous fun y : ℝ => Complex.exp (↑t * ↑y * Complex.I)).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal', Complex.real_smul, mul_comm]
  push_cast
  ring_nf

/-- Real case: a real integrable `f` all of whose "Fourier coefficients along `π`" vanish
integrates to zero over every preimage `π⁻¹ A`. -/
lemma setIntegral_preimage_eq_zero_of_real (hπ : Measurable π) {f : X → ℝ} (hf : Integrable f μ)
    (h : ∀ t : ℝ, ∫ x, Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * (f x : ℂ) ∂μ = 0)
    {A : Set ℝ} (hA : MeasurableSet A) : ∫ x in π ⁻¹' A, f x ∂μ = 0 := by
  have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hf.2
  have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (-f x)) :=
    isFiniteMeasure_withDensity_ofReal hf.neg.2
  have heq : (μ.withDensity fun x => ENNReal.ofReal (f x)).map π =
      (μ.withDensity fun x => ENNReal.ofReal (-f x)).map π := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_map_withDensity hπ hf t, charFun_map_withDensity hπ (g := fun x => -f x) hf.neg t, ← sub_eq_zero,
      ← integral_sub ?_ ?_]
    · refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (h t)
      rw [← mul_sub, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
    · exact integrable_charExp_mul hπ hf.pos_part.ofReal t
    · exact integrable_charExp_mul hπ hf.neg.pos_part.ofReal t
  have hA' := congrArg (fun ν : Measure ℝ => ν A) heq
  simp only [Measure.map_apply hπ hA, withDensity_apply _ (hπ hA)] at hA'
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.integrableOn, hA', sub_self]

lemma integral_charExp_mul_re (hπ : Measurable π) {H : X → ℂ} (hH : Integrable H μ)
    (h : ∀ t : ℝ, ∫ x, Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * H x ∂μ = 0) (t : ℝ) :
    ∫ x, Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * ((H x).re : ℂ) ∂μ = 0 := by
  have hconj : ∀ x, conj (Complex.exp ((((-t) * π x : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  have h1 : ∀ x, Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * ((H x).re : ℂ) =
      (Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * H x +
        conj (Complex.exp ((((-t) * π x : ℝ) : ℂ) * Complex.I) * H x)) / 2 := by
    intro x
    rw [Complex.re_eq_add_conj, map_mul, hconj]
    ring
  have hint2 : Integrable
      (fun x => conj (Complex.exp ((((-t) * π x : ℝ) : ℂ) * Complex.I) * H x)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_charExp_mul hπ hH (-t))
  simp_rw [h1]
  rw [integral_div, integral_add (integrable_charExp_mul hπ hH t) hint2, integral_conj, h t,
    h (-t)]
  simp

/-- If `H ∈ L¹(μ)` and `∫ e^{i t π(x)} H(x) dμ = 0` for every `t ∈ ℝ`, then
`∫_{π⁻¹ A} H dμ = 0` for every measurable `A ⊆ ℝ`. -/
theorem setIntegral_preimage_eq_zero (hπ : Measurable π) {H : X → ℂ} (hH : Integrable H μ)
    (h : ∀ t : ℝ, ∫ x, Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * H x ∂μ = 0)
    {A : Set ℝ} (hA : MeasurableSet A) : ∫ x in π ⁻¹' A, H x ∂μ = 0 := by
  have hre := setIntegral_preimage_eq_zero_of_real hπ hH.re (integral_charExp_mul_re hπ hH h) hA
  have hH' : Integrable (fun x => -Complex.I * H x) μ := hH.const_mul _
  have h' : ∀ t : ℝ,
      ∫ x, Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * (-Complex.I * H x) ∂μ = 0 := by
    intro t
    have : ∀ x, Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * (-Complex.I * H x) =
        -Complex.I * (Complex.exp (((t * π x : ℝ) : ℂ) * Complex.I) * H x) := fun x => by ring
    simp_rw [this]
    rw [integral_const_mul, h t, mul_zero]
  have him := setIntegral_preimage_eq_zero_of_real hπ hH'.re
    (integral_charExp_mul_re hπ hH' h') hA
  apply Complex.ext
  · rw [Complex.zero_re]
    have := integral_re (𝕜 := ℂ) (μ := μ.restrict (π ⁻¹' A)) hH.integrableOn
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    exact hre
  · rw [Complex.zero_im]
    have := integral_im (𝕜 := ℂ) (μ := μ.restrict (π ⁻¹' A)) hH.integrableOn
    simp only [RCLike.im_to_complex] at this
    rw [← this]
    simpa using him

end Abstract

section L2

variable {n : ℕ}

lemma memLp_mul_of_bdd_aesm {φ : Cn n → ℂ} (hφ : AEStronglyMeasurable φ volume) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) (f : L2Fn n) :
    MemLp (fun x => φ x * (f : Cn n → ℂ) x) 2 volume :=
  (Lp.memLp f).of_le_mul (hφ.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- For bounded (a.e.-strongly) measurable `φ`, `mulFn φ f` is the pointwise product a.e. -/
lemma coeFn_mulFn_of_bdd {φ : Cn n → ℂ} (hφ : AEStronglyMeasurable φ volume) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) (f : L2Fn n) :
    (mulFn φ f : Cn n → ℂ) =ᵐ[volume] fun x => φ x * (f : Cn n → ℂ) x := by
  unfold mulFn
  split_ifs with h
  · exact MemLp.coeFn_toLp _
  · exact absurd (memLp_mul_of_bdd_aesm hφ hC f) h

lemma inner_mulFn_left {φ : Cn n → ℂ} (hφ : AEStronglyMeasurable φ volume) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) (f g : L2Fn n) :
    ⟪mulFn φ f, g⟫_ℂ =
      ∫ x, conj (φ x) * ⟪(f : Cn n → ℂ) x, (g : Cn n → ℂ) x⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulFn_of_bdd hφ hC f] with x hx
  rw [hx, ← smul_eq_mul (φ x), inner_smul_left]

lemma measurable_inner_e (e : Cn n) : Measurable fun y : Cn n => inner ℝ y e :=
  (continuous_id.inner continuous_const).measurable

lemma measurableSet_slab (e : Cn n) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (slab e A) :=
  measurable_inner_e e hA

lemma aestronglyMeasurable_slabInd (e : Cn n) {A : Set ℝ} (hA : MeasurableSet A) :
    AEStronglyMeasurable ((slab e A).indicator fun _ => (1 : ℂ)) volume :=
  (measurable_const.indicator (measurableSet_slab e hA)).aestronglyMeasurable

lemma norm_slabInd_le (e : Cn n) (A : Set ℝ) (x : Cn n) :
    ‖(slab e A).indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ slab e A <;> simp [Set.indicator, hx]

lemma coeFn_slabMul (e : Cn n) {A : Set ℝ} (hA : MeasurableSet A) (f : L2Fn n) :
    (slabMul e A f : Cn n → ℂ) =ᵐ[volume]
      fun x => (slab e A).indicator (fun _ => (1 : ℂ)) x * (f : Cn n → ℂ) x :=
  coeFn_mulFn_of_bdd (aestronglyMeasurable_slabInd e hA) (norm_slabInd_le e A) f

lemma inner_slabMul_left (e : Cn n) {A : Set ℝ} (hA : MeasurableSet A) (f g : L2Fn n) :
    ⟪slabMul e A f, g⟫_ℂ =
      ∫ x in slab e A, ⟪(f : Cn n → ℂ) x, (g : Cn n → ℂ) x⟫_ℂ := by
  rw [slabMul, inner_mulFn_left (aestronglyMeasurable_slabInd e hA) (norm_slabInd_le e A),
    ← integral_indicator (measurableSet_slab e hA)]
  congr 1
  ext x
  by_cases hx : x ∈ slab e A <;> simp [Set.indicator, hx]

lemma norm_slabMul_le (e : Cn n) {A : Set ℝ} (hA : MeasurableSet A) (f : L2Fn n) :
    ‖slabMul e A f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_slabMul e hA f] with x hx
  rw [hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_slabInd_le e A x)

lemma slabMul_eq_self_of_ae (e : Cn n) {A : Set ℝ} (hA : MeasurableSet A) {f : L2Fn n}
    (hf : (f : Cn n → ℂ) =ᵐ[volume.restrict (slab e A)ᶜ] 0) : slabMul e A f = f := by
  have hf' := (ae_restrict_iff' (measurableSet_slab e hA).compl).mp hf
  refine Lp.ext ?_
  filter_upwards [coeFn_slabMul e hA f, hf'] with x hx hx'
  rw [hx]
  by_cases hxs : x ∈ slab e A
  · simp [Set.indicator, hxs]
  · rw [hx' hxs]; simp

lemma slabMul_ae_eq_zero_compl (e : Cn n) {A : Set ℝ} (hA : MeasurableSet A) (f : L2Fn n) :
    (slabMul e A f : Cn n → ℂ) =ᵐ[volume.restrict (slab e A)ᶜ] 0 := by
  refine (ae_restrict_iff' (measurableSet_slab e hA).compl).mpr ?_
  filter_upwards [coeFn_slabMul e hA f] with x hx hxs
  rw [hx]
  simp [Set.indicator, show x ∉ slab e A from hxs]

/-- A symmetric bounded operator on `L²` commuting with multiplication by every character
`x ↦ e^{2πi t⟨x, e⟩}` commutes with the slab cut-off `slabMul e A`, `A` measurable. -/
theorem commute_slabMul_of_commute_char (T : L2Fn n →L[ℂ] L2Fn n) (e : Cn n)
    (hsym : ∀ v w : L2Fn n, ⟪T v, w⟫_ℂ = ⟪v, T w⟫_ℂ)
    (hchar : ∀ (t : ℝ) (w : L2Fn n),
      T (mulFn (fun x => Complex.exp (2 * Real.pi * Complex.I * ((t * inner ℝ x e : ℝ) : ℂ))) w) =
        mulFn (fun x => Complex.exp (2 * Real.pi * Complex.I * ((t * inner ℝ x e : ℝ) : ℂ)))
          (T w))
    {A : Set ℝ} (hA : MeasurableSet A) (w : L2Fn n) :
    T (slabMul e A w) = slabMul e A (T w) := by
  refine ext_inner_right ℂ fun v => ?_
  rw [hsym, inner_slabMul_left e hA, inner_slabMul_left e hA]
  have hπ := measurable_inner_e e
  have hI1 := L2.integrable_inner (𝕜 := ℂ) w (T v)
  have hI2 := L2.integrable_inner (𝕜 := ℂ) (T w) v
  have hH : Integrable (fun x => ⟪(w : Cn n → ℂ) x, (T v : Cn n → ℂ) x⟫_ℂ -
      ⟪(T w : Cn n → ℂ) x, (v : Cn n → ℂ) x⟫_ℂ) volume := hI1.sub hI2
  have key : ∀ t : ℝ, ∫ x, Complex.exp (((t * inner ℝ x e : ℝ) : ℂ) * Complex.I) *
      (⟪(w : Cn n → ℂ) x, (T v : Cn n → ℂ) x⟫_ℂ - ⟪(T w : Cn n → ℂ) x, (v : Cn n → ℂ) x⟫_ℂ)
        = 0 := by
    intro t
    set τ : ℝ := -t / (2 * Real.pi) with hτ
    set χ : Cn n → ℂ :=
      fun x => Complex.exp (2 * Real.pi * Complex.I * ((τ * inner ℝ x e : ℝ) : ℂ)) with hχ
    have hχc : Continuous χ := by rw [hχ]; fun_prop
    have hχb : ∀ x, ‖χ x‖ ≤ 1 := fun x => by
      rw [hχ]
      simp only
      rw [show (2 * Real.pi * Complex.I * ((τ * inner ℝ x e : ℝ) : ℂ)) =
        ((2 * Real.pi * (τ * inner ℝ x e) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hconj : ∀ x, conj (χ x) = Complex.exp (((t * inner ℝ x e : ℝ) : ℂ) * Complex.I) := by
      intro x
      rw [hχ]
      simp only
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [hτ]
      push_cast
      field_simp
    have h1 := congrArg (fun u => ⟪u, v⟫_ℂ) (hchar τ w)
    rw [hsym, inner_mulFn_left hχc.aestronglyMeasurable hχb,
      inner_mulFn_left hχc.aestronglyMeasurable hχb] at h1
    simp_rw [hconj] at h1
    simp_rw [mul_sub]
    rw [integral_sub (integrable_charExp_mul hπ hI1 t) (integrable_charExp_mul hπ hI2 t), h1,
      sub_self]
  have := setIntegral_preimage_eq_zero hπ hH key hA
  rw [integral_sub hI1.integrableOn hI2.integrableOn] at this
  exact sub_eq_zero.mp this

end L2

end CConvexGromov.Standard.KohnNirenberg
