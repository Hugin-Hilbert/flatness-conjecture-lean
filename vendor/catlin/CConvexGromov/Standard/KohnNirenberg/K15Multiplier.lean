-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Standard.KohnNirenberg.Mul

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The regularised tangential Bessel operators `Λ_δ` (helpers for node 18.27.15)

* `k15_fourier` .. `k15_norm_sq_le`: the `L²` facts (Fourier side, bound, symmetry, Plancherel).
* `hasTemperateGrowth_tanSymbol`, `k15_schwartz`: `Λ_δ` agrees with the Schwartz multiplier.
* `k15_lineDeriv`: the Schwartz multiplier commutes with `∂_a`.
* `k15_isWeakDeriv`: `Λ_δ` maps weak derivatives to weak derivatives.
* `k15_char`: `Λ_δ` commutes with the modulation `e^{2πi t ⟨x, e⟩}`.
* `k15_antitone`, `k15_iSup`, `k15_tendsto`: dependence on `δ`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform Filter Topology
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap LineDeriv

variable {n : ℕ}

/-! ### The symbol -/

lemma tanSymbol_sq (e : Cn n) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (ξ : Cn n) :
    tanSymbol e s δ ξ ^ 2 = tanWeight e s ξ / (1 + δ * (1 + ‖tanPart e ξ‖ ^ 2)) := by
  have hT : 0 ≤ 1 + ‖tanPart e ξ‖ ^ 2 := by positivity
  have hU : 0 < 1 + δ * (1 + ‖tanPart e ξ‖ ^ 2) := by positivity
  have h1 : ((1 + ‖tanPart e ξ‖ ^ 2) ^ (s / 2)) ^ 2 = (1 + ‖tanPart e ξ‖ ^ 2) ^ s := by
    rw [← Real.rpow_mul_natCast hT]; congr 1; push_cast; ring
  have h2 : ((1 + δ * (1 + ‖tanPart e ξ‖ ^ 2)) ^ (-(1 / 2 : ℝ))) ^ 2 =
      (1 + δ * (1 + ‖tanPart e ξ‖ ^ 2))⁻¹ := by
    rw [← Real.rpow_mul_natCast hU.le, show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by push_cast; ring,
      Real.rpow_neg_one]
  unfold tanSymbol tanWeight
  rw [mul_pow, h1, h2, div_eq_mul_inv]

lemma tanSymbol_sq_le_tanWeight (e : Cn n) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (ξ : Cn n) :
    tanSymbol e s δ ξ ^ 2 ≤ tanWeight e s ξ := by
  rw [tanSymbol_sq e s hδ]
  refine div_le_self (Real.rpow_nonneg (by positivity) _) ?_
  have : 0 ≤ δ * (1 + ‖tanPart e ξ‖ ^ 2) := mul_nonneg hδ (by positivity)
  linarith

lemma tanSymbol_anti (e : Cn n) (s : ℝ) {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδδ' : δ ≤ δ') (ξ : Cn n) :
    tanSymbol e s δ' ξ ^ 2 ≤ tanSymbol e s δ ξ ^ 2 := by
  rw [tanSymbol_sq e s hδ, tanSymbol_sq e s (hδ.trans hδδ')]
  have hT : 0 ≤ 1 + ‖tanPart e ξ‖ ^ 2 := by positivity
  refine div_le_div_of_nonneg_left (Real.rpow_nonneg hT _) (by positivity) ?_
  have := mul_le_mul_of_nonneg_right hδδ' hT
  linarith

lemma tanPart_sub_smul {e : Cn n} (he : ‖e‖ = 1) (ξ : Cn n) (t : ℝ) :
    tanPart e (ξ - t • e) = tanPart e ξ := by
  unfold tanPart
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [inner_sub_left, real_inner_smul_left, hee, mul_one, sub_smul]
  abel

lemma tanSymbol_sub_smul {e : Cn n} (he : ‖e‖ = 1) (s δ : ℝ) (ξ : Cn n) (t : ℝ) :
    tanSymbol e s δ (ξ - t • e) = tanSymbol e s δ ξ := by
  unfold tanSymbol
  rw [tanPart_sub_smul he]

/-! ### `L²` facts for fixed `δ` -/

theorem k15_fourier (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (w : L2Fn n) :
    ((𝓕 (tanBessel e s δ w) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ => (tanSymbol e s δ ξ : ℂ) * ((𝓕 w : L2Fn n) : Cn n → ℂ) ξ :=
  fourier_fourierMult (memLp_tanSymbol e hs1 hδ) w

theorem k15_norm_le (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (w : L2Fn n) :
    ‖tanBessel e s δ w‖ ≤ δ ^ (-(1 / 2 : ℝ)) * ‖w‖ := by
  have hb : ∀ᵐ ξ ∂volume, ‖((𝓕 (tanBessel e s δ w) : L2Fn n) : Cn n → ℂ) ξ‖ ≤
      δ ^ (-(1 / 2 : ℝ)) * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ := by
    filter_upwards [k15_fourier e hs1 hδ w] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (tanSymbol_nonneg e s hδ.le ξ)]
    exact mul_le_mul_of_nonneg_right (tanSymbol_le e hs1 hδ ξ) (norm_nonneg _)
  have := Lp.norm_le_mul_norm_of_ae_le_mul hb
  rwa [Lp.norm_fourier_eq, Lp.norm_fourier_eq] at this

theorem k15_inner (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (v w : L2Fn n) :
    ⟪tanBessel e s δ v, w⟫_ℂ = ⟪v, tanBessel e s δ w⟫_ℂ := by
  rw [← Lp.inner_fourier_eq (tanBessel e s δ v) w, ← Lp.inner_fourier_eq v (tanBessel e s δ w),
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [k15_fourier e hs1 hδ v, k15_fourier e hs1 hδ w] with ξ h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem k15_norm_sq (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (w : L2Fn n) :
    ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (tanSymbol e s δ ξ ^ 2) * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
  rw [← Lp.norm_fourier_eq (tanBessel e s δ w), ← L2Fn.lintegral_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [k15_fourier e hs1 hδ w] with ξ hξ
  rw [hξ, enorm_mul, mul_pow, ← ofReal_norm (((tanSymbol e s δ ξ : ℝ) : ℂ)),
    Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem k15_norm_sq_le (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (w : L2Fn n) :
    ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2) ≤ tanNormSq e s w := by
  rw [k15_norm_sq e hs1 hδ w]
  unfold tanNormSq
  refine lintegral_mono fun ξ => ?_
  gcongr
  exact tanSymbol_sq_le_tanWeight e s hδ.le ξ

/-! ### Schwartz functions -/

theorem hasTemperateGrowth_tanSymbol_real (e : Cn n) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (tanSymbol e s δ).HasTemperateGrowth := by
  let P : Cn n →L[ℝ] Cn n := ContinuousLinearMap.id ℝ (Cn n) - (innerSL ℝ e).smulRight e
  have hP : ∀ ξ, P ξ = tanPart e ξ := fun ξ => by
    simp [P, tanPart, real_inner_comm]
  have hδ1 : 0 < 1 + δ := by linarith
  obtain ⟨c, hc2⟩ : ∃ c : ℝ, c ^ 2 = δ / (1 + δ) :=
    ⟨Real.sqrt (δ / (1 + δ)), Real.sq_sqrt (div_nonneg hδ hδ1.le)⟩
  have h1 : ((fun x : Cn n => (1 + ‖x‖ ^ 2) ^ (s / 2)) ∘ P).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Cn n) (s / 2)).comp P.hasTemperateGrowth
  have h2 : ((fun x : Cn n => (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∘ (c • P)).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Cn n) _).comp (c • P).hasTemperateGrowth
  have h3 := (Function.HasTemperateGrowth.const ((1 + δ) ^ (-(1 / 2 : ℝ)))).mul h2
  have h4 := h1.mul h3
  convert! h4 using 1
  funext ξ
  simp only [Function.comp_apply, Pi.mul_apply, smul_apply, hP, tanSymbol]
  congr 1
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc2,
    ← Real.mul_rpow hδ1.le (by positivity)]
  congr 1
  field_simp
  ring

theorem hasTemperateGrowth_tanSymbol (e : Cn n) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (fun ξ => (tanSymbol e s δ ξ : ℂ)).HasTemperateGrowth := by
  have := Complex.ofRealCLM.hasTemperateGrowth.comp (hasTemperateGrowth_tanSymbol_real e s hδ)
  convert this using 1
  funext ξ
  simp

lemma L2Fn.fourier_injective {f g : L2Fn n} (h : (𝓕 f : L2Fn n) = 𝓕 g) : f = g := by
  exact (Lp.fourierTransformₗᵢ (Cn n) ℂ).injective h

theorem tanBesselSchwartz_fourier_apply (e : Cn n) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (φ : 𝓢(Cn n, ℂ)) (ξ : Cn n) :
    𝓕 (tanBesselSchwartz e s δ φ) ξ = (tanSymbol e s δ ξ : ℂ) * 𝓕 φ ξ := by
  rw [tanBesselSchwartz, SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_tanSymbol e s hδ), smul_eq_mul]

theorem k15_schwartz (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (φ : 𝓢(Cn n, ℂ)) :
    tanBessel e s δ (φ.toLp 2 volume) = (tanBesselSchwartz e s δ φ).toLp 2 volume := by
  apply L2Fn.fourier_injective
  have h1 := k15_fourier e hs1 hδ (φ.toLp 2 volume)
  rw [SchwartzMap.toLp_fourier_eq] at h1
  rw [SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [h1, (𝓕 φ).coeFn_toLp 2 volume,
    (𝓕 (tanBesselSchwartz e s δ φ)).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h3, h2, tanBesselSchwartz_fourier_apply e s hδ.le]

theorem k15_lineDeriv (e : Cn n) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (a : Cn n) (φ : 𝓢(Cn n, ℂ)) :
    tanBesselSchwartz e s δ (∂_{a} φ) = ∂_{a} (tanBesselSchwartz e s δ φ) := by
  have hg := hasTemperateGrowth_tanSymbol e s hδ.le
  have hi : (fun x : Cn n => (RCLike.ofReal (inner ℝ x a) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_inner_left a)
  rw [SchwartzMap.lineDeriv_eq_fourierMultiplierCLM, SchwartzMap.lineDeriv_eq_fourierMultiplierCLM,
    map_smul]
  congr 1
  rw [← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (Function.hasTemperateGrowth_inner_left a),
    ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (Function.hasTemperateGrowth_inner_left a)]
  simp only [tanBesselSchwartz]
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hg hi,
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hi hg, mul_comm]

/-! ### Weak derivatives -/

/-- `Λ_δ` as a tempered distribution is the distributional Fourier multiplier. -/
theorem k15_toTD (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (w : L2Fn n) :
    ((tanBessel e s δ w : L2Fn n) : 𝓢'(Cn n, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (fun ξ => (tanSymbol e s δ ξ : ℂ))
        ((w : L2Fn n) : 𝓢'(Cn n, ℂ)) := by
  rw [TemperedDistribution.fourierMultiplierCLM_apply, Lp.fourier_toTemperedDistribution_eq]
  have hS : TemperedDistribution.smulLeftCLM ℂ (fun ξ => (tanSymbol e s δ ξ : ℂ))
      ((𝓕 w : L2Fn n) : 𝓢'(Cn n, ℂ)) = ((𝓕 (tanBessel e s δ w) : L2Fn n) : 𝓢'(Cn n, ℂ)) := by
    ext u
    rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [k15_fourier e hs1 hδ w] with ξ hξ
    rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_tanSymbol e s hδ.le),
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hS, Lp.fourierInv_toTemperedDistribution_eq, fourierInv_fourier_eq]

/-- Converse of `IsWeakDeriv.lineDerivOp_eq`. -/
theorem isWeakDeriv_of_lineDerivOp_eq {a : Cn n} {v F : L2Fn n}
    (h : ∂_{a} ((v : L2Fn n) : 𝓢'(Cn n, ℂ)) = ((F : L2Fn n) : 𝓢'(Cn n, ℂ))) :
    IsWeakDeriv a v F := by
  intro φ hφ hc
  set Φ : 𝓢(Cn n, ℂ) := hc.toSchwartzMap hφ with hΦ
  have hΦc : (Φ : Cn n → ℂ) = φ := by
    ext x
    simp [Φ]
  have hφF := congrArg (fun T : 𝓢'(Cn n, ℂ) => T Φ) h
  simp only [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply] at hφF
  have e1 : ∫ x, (-∂_{a} Φ) x • (v : Cn n → ℂ) x =
      -∫ x, (v : Cn n → ℂ) x * fderiv ℝ φ x a := by
    rw [← integral_neg]
    congr 1
    ext x
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, hΦc, mul_comm]
  have e2 : ∫ x, Φ x • (F : Cn n → ℂ) x = ∫ x, (F : Cn n → ℂ) x * φ x := by
    congr 1
    ext x
    simp [hΦc, mul_comm]
  rw [e1, e2] at hφF
  rw [← hφF, neg_neg]

theorem k15_isWeakDeriv (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (a : Cn n)
    (v F : L2Fn n) (h : IsWeakDeriv a v F) :
    IsWeakDeriv a (tanBessel e s δ v) (tanBessel e s δ F) := by
  apply isWeakDeriv_of_lineDerivOp_eq
  have hg := hasTemperateGrowth_tanSymbol e s hδ.le
  have hi : (fun x : Cn n => ((inner ℝ x a : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [k15_toTD e hs1 hδ v, k15_toTD e hs1 hδ F, ← h.lineDerivOp_eq,
    TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, map_smul,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hi hg,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg hi,
    mul_comm (fun ξ => (tanSymbol e s δ ξ : ℂ))]

/-! ### Modulation -/

/-- The character `x ↦ e^{2πi t ⟨x, e⟩}`. -/
noncomputable def k15Char (e : Cn n) (t : ℝ) (x : Cn n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t * inner ℝ x e : ℝ) : ℂ))

lemma k15Char_eq (e : Cn n) (t : ℝ) (x : Cn n) :
    k15Char e t x = (𝐞 (inner ℝ (t • e) x) : ℂ) := by
  rw [k15Char, Real.fourierChar_apply, real_inner_smul_left, real_inner_comm x e]
  congr 1
  push_cast
  ring

lemma continuous_k15Char (e : Cn n) (t : ℝ) : Continuous (k15Char e t) := by
  unfold k15Char
  fun_prop

lemma norm_k15Char (e : Cn n) (t : ℝ) (x : Cn n) : ‖k15Char e t x‖ = 1 := by
  rw [k15Char_eq]
  simp

/-- Translation turns into modulation under the Fourier integral. -/
theorem k15_fourier_comp_add (h : Cn n → ℂ) (c w : Cn n) :
    𝓕 (fun y => h (y + c)) w = (𝐞 (inner ℝ c w) : ℂ) * 𝓕 h w := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul,
    ← integral_sub_right_eq_self (fun v => 𝐞 (-inner ℝ v w) • h (v + c)) c]
  congr 1
  ext v
  simp only [Circle.smul_def, smul_eq_mul, sub_add_cancel]
  rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
    show -inner ℝ (v - c) w = inner ℝ c w + -inner ℝ v w by rw [inner_sub_left]; ring]

/-- Modulation by `e^{2πi t ⟨x, e⟩}` translates the `L²` Fourier transform by `t e`. -/
theorem k15_fourier_mulFn_char (e : Cn n) (t : ℝ) (u : L2Fn n) :
    ((𝓕 (mulFn (k15Char e t) u) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ => ((𝓕 u : L2Fn n) : Cn n → ℂ) (ξ - t • e) := by
  have hmp : MeasurePreserving (fun ξ : Cn n => ξ - t • e) volume volume :=
    measurePreserving_sub_right volume (t • e)
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    (((Lp.memLp (𝓕 u : L2Fn n)).comp_measurePreserving hmp).locallyIntegrable (by norm_num)) ?_
  intro g hg hgc
  have hG1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hG2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  set G : 𝓢(Cn n, ℂ) := hG1.toSchwartzMap hG2 with hG
  let g' : Cn n → ℝ := fun y => g (y + t • e)
  have hg' : ContDiff ℝ ∞ g' := hg.comp (contDiff_id.add contDiff_const)
  have hgc' : HasCompactSupport g' := hgc.comp_homeomorph (Homeomorph.addRight (t • e))
  have hG1' : HasCompactSupport (Complex.ofRealCLM ∘ g') := hgc'.comp_left rfl
  have hG2' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g') := Complex.ofRealCLM.contDiff.comp hg'
  set G' : 𝓢(Cn n, ℂ) := hG1'.toSchwartzMap hG2' with hG'
  have hGx : ∀ x, G x = (g x : ℂ) := fun x => by simp [G]
  have hG'x : ∀ x, G' x = (g (x + t • e) : ℂ) := fun x => by simp [G', g']
  have hFG' : ∀ x, 𝓕 G' x = k15Char e t x * 𝓕 G x := by
    intro x
    have hc : (G' : Cn n → ℂ) = fun y => G (y + t • e) := by
      ext y
      rw [hG'x, hGx]
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hc, k15_fourier_comp_add, k15Char_eq]
  have L : ∫ ξ, g ξ • ((𝓕 (mulFn (k15Char e t) u) : L2Fn n) : Cn n → ℂ) ξ =
      ∫ x, 𝓕 G x * (k15Char e t x * (u : Cn n → ℂ) x) := by
    have h1 := congrArg (fun T : 𝓢'(Cn n, ℂ) => T G)
      (Lp.fourier_toTemperedDistribution_eq (mulFn (k15Char e t) u))
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h1
    have e1 : ∫ ξ, g ξ • ((𝓕 (mulFn (k15Char e t) u) : L2Fn n) : Cn n → ℂ) ξ =
        ∫ ξ, G ξ • ((𝓕 (mulFn (k15Char e t) u) : L2Fn n) : Cn n → ℂ) ξ := by
      congr 1
    rw [e1, ← h1]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulFn (continuous_k15Char e t) (fun x => (norm_k15Char e t x).le) u]
      with x hx
    rw [hx, smul_eq_mul]
  have R : ∫ ξ, g ξ • ((𝓕 u : L2Fn n) : Cn n → ℂ) (ξ - t • e) =
      ∫ x, 𝓕 G' x * (u : Cn n → ℂ) x := by
    have h1 := congrArg (fun T : 𝓢'(Cn n, ℂ) => T G') (Lp.fourier_toTemperedDistribution_eq u)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h1
    have e1 : ∫ ξ, g ξ • ((𝓕 u : L2Fn n) : Cn n → ℂ) (ξ - t • e) =
        ∫ ξ, G' ξ • ((𝓕 u : L2Fn n) : Cn n → ℂ) ξ := by
      rw [← integral_sub_right_eq_self (fun ξ => G' ξ • ((𝓕 u : L2Fn n) : Cn n → ℂ) ξ) (t • e)]
      congr 1
      ext ξ
      simp only [hG'x, sub_add_cancel, Complex.real_smul, smul_eq_mul]
    rw [e1, ← h1]
    simp only [smul_eq_mul]
  rw [L, R]
  congr 1
  ext x
  rw [hFG']
  ring

theorem k15_char {e : Cn n} (he : ‖e‖ = 1) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (t : ℝ)
    (w : L2Fn n) :
    tanBessel e s δ
        (mulFn (fun x => Complex.exp (2 * Real.pi * Complex.I * ((t * inner ℝ x e : ℝ) : ℂ))) w) =
      mulFn (fun x => Complex.exp (2 * Real.pi * Complex.I * ((t * inner ℝ x e : ℝ) : ℂ)))
        (tanBessel e s δ w) := by
  change tanBessel e s δ (mulFn (k15Char e t) w) = mulFn (k15Char e t) (tanBessel e s δ w)
  apply L2Fn.fourier_injective
  have hmp : MeasurePreserving (fun ξ : Cn n => ξ - t • e) volume volume :=
    measurePreserving_sub_right volume (t • e)
  have h3 := hmp.quasiMeasurePreserving.ae_eq_comp (k15_fourier e hs1 hδ w)
  apply Lp.ext
  filter_upwards [k15_fourier e hs1 hδ (mulFn (k15Char e t) w), k15_fourier_mulFn_char e t w,
    k15_fourier_mulFn_char e t (tanBessel e s δ w), h3] with ξ h1 h2 h4 h5
  rw [h1, h2, h4]
  simp only [Function.comp_apply] at h5
  rw [h5, tanSymbol_sub_smul he]

/-! ### Dependence on `δ` -/

lemma k15_ofReal_anti (e : Cn n) {s : ℝ} (hs1 : s ≤ 1) (w : L2Fn n) {δ δ' : ℝ} (hδ : 0 < δ)
    (hδδ' : δ ≤ δ') :
    ENNReal.ofReal (‖tanBessel e s δ' w‖ ^ 2) ≤ ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2) := by
  rw [k15_norm_sq e hs1 hδ w, k15_norm_sq e hs1 (hδ.trans_le hδδ') w]
  exact lintegral_mono fun ξ =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (tanSymbol_anti e s hδ.le hδδ' ξ)) _

theorem k15_antitone (e : Cn n) {s : ℝ} (hs1 : s ≤ 1) (w : L2Fn n) :
    AntitoneOn (fun δ => ‖tanBessel e s δ w‖) (Set.Ioi 0) := by
  intro δ hδ δ' _ hle
  have h := k15_ofReal_anti e hs1 w (Set.mem_Ioi.mp hδ) hle
  rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem k15_iSup (e : Cn n) {s : ℝ} (hs1 : s ≤ 1) (w : L2Fn n) :
    tanNormSq e s w =
      ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioc (0 : ℝ) 1), ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2) := by
  set δk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδk
  have hδk0 : ∀ k, 0 < δk k := fun k => by positivity
  have hδk1 : ∀ k, δk k ≤ 1 := fun k => by
    simp only [hδk]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hδkanti : Antitone δk := fun i j hij => by
    simp only [hδk]
    gcongr
  have hmono : ∀ ξ, Monotone fun k => ENNReal.ofReal (tanSymbol e s (δk k) ξ ^ 2) :=
    fun ξ i j hij => ENNReal.ofReal_le_ofReal (tanSymbol_anti e s (hδk0 j).le (hδkanti hij) ξ)
  have hlim : ∀ ξ, ⨆ k, ENNReal.ofReal (tanSymbol e s (δk k) ξ ^ 2) =
      ENNReal.ofReal (tanWeight e s ξ) := by
    intro ξ
    refine iSup_eq_of_tendsto (hmono ξ) (ENNReal.tendsto_ofReal ?_)
    have h1 : Tendsto (fun k => tanWeight e s ξ / (1 + δk k * (1 + ‖tanPart e ξ‖ ^ 2))) atTop
        (𝓝 (tanWeight e s ξ / (1 + 0 * (1 + ‖tanPart e ξ‖ ^ 2)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul tendsto_const_nhds)) (by simp)
    rw [zero_mul, add_zero, div_one] at h1
    exact h1.congr fun k => (tanSymbol_sq e s (hδk0 k).le ξ).symm
  apply le_antisymm
  · calc tanNormSq e s w = ∫⁻ ξ, ⨆ k, ENNReal.ofReal (tanSymbol e s (δk k) ξ ^ 2) *
          ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
          unfold tanNormSq
          refine lintegral_congr fun ξ => ?_
          rw [← ENNReal.iSup_mul, hlim]
      _ = ⨆ k, ∫⁻ ξ, ENNReal.ofReal (tanSymbol e s (δk k) ξ ^ 2) *
          ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
          refine lintegral_iSup' (fun k => ?_) (Filter.Eventually.of_forall fun ξ i j hij => ?_)
          · exact (((measurable_tanSymbol e s _).pow_const 2).ennreal_ofReal.aemeasurable).mul
              ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
          · exact mul_le_mul_left (hmono ξ hij) _
      _ = ⨆ k, ENNReal.ofReal (‖tanBessel e s (δk k) w‖ ^ 2) := by
          refine iSup_congr fun k => ?_
          rw [k15_norm_sq e hs1 (hδk0 k) w]
      _ ≤ _ := iSup_le fun k => le_iSup₂_of_le (δk k) ⟨hδk0 k, hδk1 k⟩ le_rfl
  · exact iSup₂_le fun δ hδ => k15_norm_sq_le e hs1 hδ.1 w

theorem k15_tendsto (e : Cn n) {s : ℝ} (hs1 : s ≤ 1) (w : L2Fn n) :
    Filter.Tendsto (fun δ => ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2))
      (𝓝[>] 0) (𝓝 (tanNormSq e s w)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [k15_iSup e hs1 w] at ha
    obtain ⟨δ₀, ha'⟩ := lt_iSup_iff.mp ha
    obtain ⟨hδ₀, ha''⟩ := lt_iSup_iff.mp ha'
    filter_upwards [Ioo_mem_nhdsGT hδ₀.1] with δ hδ
    exact ha''.trans_le (k15_ofReal_anti e hs1 w hδ.1 hδ.2.le)
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (k15_norm_sq_le e hs1 hδ w).trans_lt ha

end CConvexGromov.Standard.KohnNirenberg
