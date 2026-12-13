-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.KohnNirenberg.K17Symbol
import CConvexGromov.Standard.KohnNirenberg.K3Fourier
import CConvexGromov.Standard.KohnNirenberg.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.17, part 2: the commutator with a single character

For the character `χ_ζ = k3Char ζ = e^{2πi⟨·,ζ⟩}`:
* `k17_fourier_mulFn_char`: modulation on `L²`, `𝓕(χ_ζ w)(ξ) = 𝓕w(ξ - ζ)` (density of `𝓢`);
* `k17_fourier_comm_char`: `𝓕([Λ_δ, χ_ζ] w)(ξ) = (m_δ(ξ) - m_δ(ξ-ζ)) 𝓕w(ξ-ζ)`;
* `K17PairBound e s a K`: the three pairing bounds for `[Λ_δ, a]` (uniform in `δ > 0`) from which
 the conclusions of node 18.27.17 are derived;
* `k17_pairBound_char`: these bounds hold for `χ_ζ` with `K = 4π(1+|ζ|)⁴`;
* `k17_isWeakDeriv_of_fourier`: converse of node 18.27.9: `𝓕G = 2πi⟨a,ξ⟩𝓕u` gives `G = ∂_a u`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace SchwartzMap ContDiff LineDeriv

variable {n : ℕ}

lemma k17_k3Char_eq (ζ x : Cn n) :
    k3Char ζ x = Complex.exp (((2 * Real.pi * inner ℝ x ζ : ℝ) : ℂ) * Complex.I) := by
  rw [k3Char, Real.fourierChar_apply]

lemma k17_norm_k3Char (ζ x : Cn n) : ‖k3Char ζ x‖ = 1 := by
  rw [k17_k3Char_eq, Complex.norm_exp_ofReal_mul_I]

lemma k17_continuous_k3Char : Continuous fun p : Cn n × Cn n => k3Char p.1 p.2 := by
  have : (fun p : Cn n × Cn n => k3Char p.1 p.2) = fun p =>
      Complex.exp (((2 * Real.pi * inner ℝ p.2 p.1 : ℝ) : ℂ) * Complex.I) :=
    funext fun p => k17_k3Char_eq p.1 p.2
  rw [this]
  fun_prop

lemma k17_continuous_k3Char' (ζ : Cn n) : Continuous (k3Char ζ) := by
  have : k3Char ζ = fun x =>
      Complex.exp (((2 * Real.pi * inner ℝ x ζ : ℝ) : ℂ) * Complex.I) :=
    funext fun x => k17_k3Char_eq ζ x
  rw [this]
  fun_prop

lemma k17_hasTemperateGrowth_k3Char (ζ : Cn n) : (k3Char ζ).HasTemperateGrowth := by
  have : k3Char ζ = (fun t : ℝ => Complex.exp (t * Complex.I)) ∘
      (fun x : Cn n => 2 * Real.pi * inner ℝ x ζ) := by
    funext x
    rw [k17_k3Char_eq]
    rfl
  rw [this]
  let f : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  have hderiv (r : ℕ) : iteratedDeriv r f = fun t => Complex.I ^ r * f t := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have hf : HasDerivAt f (f t * Complex.I) t := by
        simpa [f] using ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp
      rw [(hf.const_mul (Complex.I ^ r)).deriv, pow_succ]
      ring
  have hf : f.HasTemperateGrowth := by
    refine ⟨(Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))).cexp, ?_⟩
    intro r
    refine ⟨0, 1, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hderiv, norm_mul, norm_pow, Complex.norm_I]
    simp [f, Complex.norm_exp_ofReal_mul_I]
  exact hf.comp (by fun_prop)

/-- For a bounded continuous `φ`, `mulFn φ = mulLinf φ`. -/
lemma k17_mulFn_eq_mulLinf {φ : Cn n → ℂ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C)
    (w : L2Fn n) : mulFn φ w = mulLinf φ w := by
  have hm : MemLp φ ∞ volume :=
    memLp_top_of_bound hφ.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  apply Lp.ext
  refine (coeFn_mulFn hφ hC w).trans ?_
  unfold mulLinf
  simp only [hm, ↓reduceDIte]
  filter_upwards [ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.mul ℂ ℂ) (r := 2)
    (hm.toLp φ) w, hm.coeFn_toLp] with ξ h2 h3
  rw [ContinuousLinearMap.holderL_apply_apply, h2, ContinuousLinearMap.mul_apply', h3]

/-- Modulation on `L²`: `𝓕(χ_ζ w)(ξ) = 𝓕w(ξ - ζ)`. -/
theorem k17_fourier_mulFn_char (ζ : Cn n) (w : L2Fn n) :
    ((𝓕 (mulFn (k3Char ζ) w) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ => ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ) := by
  have hχ := k17_continuous_k3Char' ζ
  have hb : ∀ x, ‖k3Char ζ x‖ ≤ 1 := fun x => (k17_norm_k3Char ζ x).le
  have hmp : MeasurePreserving (fun ξ : Cn n => ξ - ζ) volume volume :=
    measurePreserving_sub_right volume ζ
  let T₁ : L2Fn n →L[ℂ] L2Fn n :=
    (Lp.fourierTransformₗᵢ (Cn n) ℂ).toLinearIsometry.toContinuousLinearMap ∘L mulLinf (k3Char ζ)
  let T₂ : L2Fn n →L[ℂ] L2Fn n :=
    (Lp.compMeasurePreservingₗᵢ ℂ (fun ξ : Cn n => ξ - ζ) hmp).toContinuousLinearMap ∘L
      (Lp.fourierTransformₗᵢ (Cn n) ℂ).toLinearIsometry.toContinuousLinearMap
  have hT₂ : ∀ g : L2Fn n, (T₂ g : Cn n → ℂ) =ᵐ[volume]
      fun ξ => ((𝓕 g : L2Fn n) : Cn n → ℂ) (ξ - ζ) := fun g =>
    Lp.coeFn_compMeasurePreserving (𝓕 g : L2Fn n) hmp
  have hS : ∀ φ : 𝓢(Cn n, ℂ), T₁ (φ.toLp 2 volume) = T₂ (φ.toLp 2 volume) := by
    intro φ
    set ψ : 𝓢(Cn n, ℂ) := SchwartzMap.smulLeftCLM ℂ (k3Char ζ) φ with hψ
    have hψx : ∀ x, ψ x = k3Char ζ x * φ x := fun x => by
      rw [hψ, SchwartzMap.smulLeftCLM_apply_apply (k17_hasTemperateGrowth_k3Char ζ), smul_eq_mul]
    have h1 : mulLinf (k3Char ζ) (φ.toLp 2 volume) = ψ.toLp 2 volume := by
      rw [← k17_mulFn_eq_mulLinf hχ hb]
      apply Lp.ext
      filter_upwards [coeFn_mulFn hχ hb (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
        ψ.coeFn_toLp 2 volume] with x h1 h2 h3
      rw [h1, h2, h3, hψx]
    have hT1 : T₁ (φ.toLp 2 volume) = (𝓕 ψ).toLp 2 volume := by
      change 𝓕 (mulLinf (k3Char ζ) (φ.toLp 2 volume)) = _
      rw [h1, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    rw [hT1]
    have hφ : ((𝓕 (φ.toLp 2 volume) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
        ((𝓕 φ : 𝓢(Cn n, ℂ)) : Cn n → ℂ) := by
      rw [SchwartzMap.toLp_fourier_eq]
      exact (𝓕 φ).coeFn_toLp 2 volume
    have hpt : ∀ ξ, (𝓕 ψ : 𝓢(Cn n, ℂ)) ξ = (𝓕 φ : 𝓢(Cn n, ℂ)) (ξ - ζ) := by
      intro ξ
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      have : (ψ : Cn n → ℂ) = fun x => k3Char ζ x * φ x := funext hψx
      rw [this, k3_fourier_char_mul]
    refine ((𝓕 ψ).coeFn_toLp 2 volume).trans ?_
    refine Filter.EventuallyEq.trans ?_ (hT₂ _).symm
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hφ] with ξ h
    simp only [Function.comp_apply] at h
    rw [hpt, h]
  have hd := SchwartzMap.denseRange_toLpCLM (E := Cn n) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  have heq : (T₁ : L2Fn n → L2Fn n) = T₂ := by
    refine hd.equalizer T₁.continuous T₂.continuous (funext fun φ => ?_)
    show T₁ (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ) = T₂ (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ)
    rw [SchwartzMap.toLpCLM_apply]
    exact hS φ
  rw [k17_mulFn_eq_mulLinf hχ hb]
  have hw : T₁ w = T₂ w := congrFun heq w
  change ((T₁ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume] _
  rw [hw]
  exact hT₂ w

theorem k17_fourier_tanBessel (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (w : L2Fn n) :
    ((𝓕 (tanBessel e s δ w) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ => (tanSymbol e s δ ξ : ℂ) * ((𝓕 w : L2Fn n) : Cn n → ℂ) ξ :=
  fourier_fourierMult (memLp_tanSymbol e hs1 hδ) w

/-- `𝓕([Λ_δ, χ_ζ] w)(ξ) = (m_δ(ξ) - m_δ(ξ-ζ)) 𝓕w(ξ-ζ)`. -/
theorem k17_fourier_comm_char (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (ζ : Cn n)
    (w : L2Fn n) :
    ((𝓕 (tanCommutator e s δ (k3Char ζ) w) : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun ξ =>
      ((tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ) : ℝ) : ℂ) *
        ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ) := by
  have hm := k17_fourier_tanBessel e hs1 hδ
  have hmp : MeasurePreserving (fun ξ : Cn n => ξ - ζ) volume volume :=
    measurePreserving_sub_right volume ζ
  unfold tanCommutator
  have hsub : (𝓕 (tanBessel e s δ (mulFn (k3Char ζ) w) - mulFn (k3Char ζ) (tanBessel e s δ w)) :
      L2Fn n) = 𝓕 (tanBessel e s δ (mulFn (k3Char ζ) w)) -
        𝓕 (mulFn (k3Char ζ) (tanBessel e s δ w)) :=
    map_sub (Lp.fourierTransformₗᵢ (Cn n) ℂ) _ _
  rw [hsub]
  filter_upwards [Lp.coeFn_sub (𝓕 (tanBessel e s δ (mulFn (k3Char ζ) w)) : L2Fn n)
      (𝓕 (mulFn (k3Char ζ) (tanBessel e s δ w))),
    hm (mulFn (k3Char ζ) w), k17_fourier_mulFn_char ζ w,
    k17_fourier_mulFn_char ζ (tanBessel e s δ w),
    hmp.quasiMeasurePreserving.ae_eq_comp (hm w)] with ξ h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4]
  simp only [Function.comp_apply] at h5
  rw [h5]
  push_cast
  ring

/-- Plancherel, written as an integral. -/
theorem k17_inner_eq_integral (z u : L2Fn n) :
    ⟪z, u⟫_ℂ = ∫ ξ, (starRingEnd ℂ) (((𝓕 z : L2Fn n) : Cn n → ℂ) ξ) *
      ((𝓕 u : L2Fn n) : Cn n → ℂ) ξ := by
  rw [← Lp.inner_fourier_eq z u, L2.inner_def]
  congr 1
  funext ξ
  rw [RCLike.inner_apply, mul_comm]

/-- Cauchy–Schwarz with `ℝ≥0∞` bounds on the two `L²` norms. -/
theorem k17_cs {f g : Cn n → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (A ^ 2))
    (hgB : ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2)) :
    ‖∫ ξ, (starRingEnd ℂ) (f ξ) * g ξ‖ ≤ A * B := by
  have h1 : ‖∫ ξ, (starRingEnd ℂ) (f ξ) * g ξ‖ₑ ≤ ∫⁻ ξ, ((fun ξ => ‖f ξ‖ₑ) * fun ξ => ‖g ξ‖ₑ) ξ :=
    (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun ξ => by
      simp [enorm_mul]))
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hf.enorm hg.enorm
  have hsq : ∀ (h : Cn n → ℂ) (C : ℝ), 0 ≤ C → ∫⁻ ξ, ‖h ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2) →
      (∫⁻ ξ, ‖h ξ‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal C := by
    intro h C hC hh
    have e1 : ∫⁻ ξ, ‖h ξ‖ₑ ^ (2 : ℝ) = ∫⁻ ξ, ‖h ξ‖ₑ ^ 2 :=
      lintegral_congr fun ξ => ENNReal.rpow_two _
    rw [e1]
    calc (∫⁻ ξ, ‖h ξ‖ₑ ^ 2) ^ (1 / (2 : ℝ)) ≤ (ENNReal.ofReal (C ^ 2)) ^ (1 / (2 : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal C := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq hC]
  have h2 := h1.trans (hH.trans (mul_le_mul' (hsq f A hA hfA) (hsq g B hB hgB)))
  rw [← ENNReal.ofReal_mul hA, ← ofReal_norm] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

/-- The three pairing bounds for `[Λ_δ, a]`, uniform in `δ > 0`:
* `|⟪z, [Λ,a] w⟫| ≤ K ‖z‖ ‖w‖`;
* `|⟪z, [Λ,a] F⟫| ≤ K |v| ‖z‖ |||w|||_s` if `F = ∂_v w`, `v ⊥ e`;
* `|⟪z, [Λ,a] w⟫| ≤ K |v| ‖y‖ |||w|||_s` if `𝓕z = -2πi⟨v,ξ⟩ 𝓕y` (`z = -∂_v y`), `v ⊥ e`. -/
def K17PairBound (e : Cn n) (s : ℝ) (a : Cn n → ℂ) (K : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    (∀ z w : L2Fn n, ‖⟪z, tanCommutator e s δ a w⟫_ℂ‖ ≤ K * ‖z‖ * ‖w‖) ∧
    (∀ v : Cn n, inner ℝ v e = 0 → ∀ w F : L2Fn n, IsWeakDeriv v w F → tanNormSq e s w ≠ ⊤ →
      ∀ z : L2Fn n, ‖⟪z, tanCommutator e s δ a F⟫_ℂ‖ ≤
        K * ‖v‖ * ‖z‖ * Real.sqrt (tanNormSq e s w).toReal) ∧
    (∀ v : Cn n, inner ℝ v e = 0 → ∀ w : L2Fn n, tanNormSq e s w ≠ ⊤ → ∀ y z : L2Fn n,
      ((𝓕 z : L2Fn n) : Cn n → ℂ) =ᵐ[volume] (fun ξ =>
        -(2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)) * ((𝓕 y : L2Fn n) : Cn n → ℂ) ξ) →
      ‖⟪z, tanCommutator e s δ a w⟫_ℂ‖ ≤ K * ‖v‖ * ‖y‖ * Real.sqrt (tanNormSq e s w).toReal)

lemma k17_enorm_mul_sq_le {c X : ℂ} {M : ℝ} (h : ‖c‖ ≤ M) :
    ‖c * X‖ₑ ^ 2 ≤ ENNReal.ofReal (M ^ 2) * ‖X‖ₑ ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg c).trans h
  rw [enorm_mul, mul_pow, ENNReal.ofReal_pow hM]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

lemma k17_lintegral_fourier_sq (w : L2Fn n) :
    ∫⁻ ξ, ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [L2Fn.lintegral_enorm_sq, Lp.norm_fourier_eq]

lemma k17_norm_twoPiI (t : ℝ) : ‖2 * Real.pi * Complex.I * (t : ℂ)‖ = 2 * Real.pi * |t| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num

/-- `∫ |E(ξ) ŵ(ξ-ζ)|² ≤ c² ‖w‖²` if `|E| ≤ c`. -/
lemma k17_lintegral_bound0 {E : Cn n → ℂ} {c : ℝ} (hE : ∀ ξ, ‖E ξ‖ ≤ c) (ζ : Cn n)
    (w : L2Fn n) :
    ∫⁻ ξ, ‖E ξ * ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)‖ₑ ^ 2 ≤ ENNReal.ofReal ((c * ‖w‖) ^ 2) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hE 0)
  calc ∫⁻ ξ, ‖E ξ * ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)‖ₑ ^ 2
      ≤ ∫⁻ ξ, ENNReal.ofReal (c ^ 2) * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)‖ₑ ^ 2 :=
        lintegral_mono fun ξ => k17_enorm_mul_sq_le (hE ξ)
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ ξ, ‖((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (‖w‖ ^ 2) := by
        rw [lintegral_sub_right_eq_self (fun ξ => ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) ζ,
          k17_lintegral_fourier_sq]
    _ = ENNReal.ofReal ((c * ‖w‖) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow]

/-- `∫ |E(ξ) ŵ(ξ-ζ)|² ≤ c² |||w|||_s²` if `|E(ξ)| ≤ c (1+|(ξ-ζ)'|²)^{s/2}`. -/
lemma k17_lintegral_bound {e : Cn n} {s : ℝ} {E : Cn n → ℂ} {c : ℝ} (_hc : 0 ≤ c) (ζ : Cn n)
    (hE : ∀ ξ, ‖E ξ‖ ≤ c * (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ (s / 2))
    (w : L2Fn n) (hT : tanNormSq e s w ≠ ⊤) :
    ∫⁻ ξ, ‖E ξ * ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c * Real.sqrt (tanNormSq e s w).toReal) ^ 2) := by
  set N := (tanNormSq e s w).toReal with hN
  have hTN : tanNormSq e s w = ENNReal.ofReal N := (ENNReal.ofReal_toReal hT).symm
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  calc ∫⁻ ξ, ‖E ξ * ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)‖ₑ ^ 2
      ≤ ∫⁻ ξ, ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (tanWeight e s (ξ - ζ)) *
          ‖((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)‖ₑ ^ 2) := by
        refine lintegral_mono fun ξ => (k17_enorm_mul_sq_le (hE ξ)).trans (le_of_eq ?_)
        have hQ : 0 ≤ (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ (s / 2) := by positivity
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg c), mul_assoc]
        congr 3
        unfold tanWeight
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
    _ = ENNReal.ofReal (c ^ 2) * tanNormSq e s w := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_sub_right_eq_self (fun ξ => ENNReal.ofReal (tanWeight e s ξ) *
          ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) ζ
    _ = ENNReal.ofReal ((c * Real.sqrt N) ^ 2) := by
        rw [hTN, ← ENNReal.ofReal_mul (by positivity), mul_pow, Real.sq_sqrt hN0]

/-- The pairing bounds for a single character, with `K = 4π (1+|ζ|)⁴`. -/
theorem k17_pairBound_char {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ζ : Cn n) : K17PairBound e s (k3Char ζ) (4 * Real.pi * (1 + ‖ζ‖) ^ 4) := by
  intro δ hδ
  have hmp : MeasurePreserving (fun ξ : Cn n => ξ - ζ) volume volume :=
    measurePreserving_sub_right volume ζ
  set K := 4 * Real.pi * (1 + ‖ζ‖) ^ 4 with hK
  have hζ1 : (1 : ℝ) ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
  have hpi : (2 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h34 : (1 + ‖ζ‖) ^ 3 ≤ (1 + ‖ζ‖) ^ 4 := pow_le_pow_right₀ hζ1 (by norm_num)
  set D : Cn n → ℝ := fun ξ => tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ) with hD
  have hDm : Measurable fun ξ => ((D ξ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_tanSymbol e s δ).sub
      ((measurable_tanSymbol e s δ).comp (measurable_id.sub_const ζ)))
  have hsh : ∀ g : L2Fn n, AEStronglyMeasurable
      (fun ξ => ((𝓕 g : L2Fn n) : Cn n → ℂ) (ξ - ζ)) volume := fun g =>
    (Lp.aestronglyMeasurable (𝓕 g : L2Fn n)).comp_measurePreserving hmp
  have hform : ∀ z w : L2Fn n, ⟪z, tanCommutator e s δ (k3Char ζ) w⟫_ℂ =
      ∫ ξ, (starRingEnd ℂ) (((𝓕 z : L2Fn n) : Cn n → ℂ) ξ) *
        (((D ξ : ℝ) : ℂ) * ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)) := by
    intro z w
    rw [k17_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [k17_fourier_comm_char e hs1 hδ ζ w] with ξ hξ
    rw [hξ]
  refine ⟨fun z w => ?_, fun v hv w F hF hT z => ?_, fun v hv w hT y z hz => ?_⟩
  · -- `|⟪z, [Λ,χ] w⟫| ≤ K ‖z‖ ‖w‖`
    rw [hform]
    have hB := k17_lintegral_bound0 (E := fun ξ => ((D ξ : ℝ) : ℂ)) (c := 2 * (1 + ‖ζ‖) ^ 3)
      (fun ξ => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact k17_symbol_sub_le_one he hs0 hs1 hδ.le ξ ζ) ζ w
    refine (k17_cs (Lp.aestronglyMeasurable _) (hDm.aestronglyMeasurable.mul (hsh w))
      (norm_nonneg z) (by positivity) (le_of_eq (k17_lintegral_fourier_sq z)) hB).trans ?_
    calc ‖z‖ * (2 * (1 + ‖ζ‖) ^ 3 * ‖w‖) = (2 * (1 + ‖ζ‖) ^ 3) * ‖z‖ * ‖w‖ := by ring
      _ ≤ K * ‖z‖ * ‖w‖ := by
          gcongr
          rw [hK]
          calc 2 * (1 + ‖ζ‖) ^ 3 ≤ 4 * Real.pi * (1 + ‖ζ‖) ^ 4 := by gcongr
            _ = _ := rfl
  · -- `|⟪z, [Λ,χ] F⟫| ≤ K |v| ‖z‖ |||w|||`, `F = ∂_v w`
    rw [hform]
    have hFw := hmp.quasiMeasurePreserving.ae_eq_comp hF.fourier_ae_eq
    have hcongr : ∀ᵐ ξ ∂volume, (((D ξ : ℝ) : ℂ) * ((𝓕 F : L2Fn n) : Cn n → ℂ) (ξ - ζ)) =
        (((D ξ : ℝ) : ℂ) * (2 * Real.pi * Complex.I * ((inner ℝ v (ξ - ζ) : ℝ) : ℂ))) *
          ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ) := by
      filter_upwards [hFw] with ξ hξ
      simp only [Function.comp_apply] at hξ
      rw [hξ, real_inner_cn]
      ring
    have hE : ∀ ξ, ‖((D ξ : ℝ) : ℂ) * (2 * Real.pi * Complex.I * ((inner ℝ v (ξ - ζ) : ℝ) : ℂ))‖ ≤
        (4 * Real.pi * (1 + ‖ζ‖) ^ 3 * ‖v‖) * (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ (s / 2) := by
      intro ξ
      rw [norm_mul, k17_norm_twoPiI, Complex.norm_real, Real.norm_eq_abs]
      have := k17_symbol_sub_inner_le he hs0 hs1 hδ.le hv ξ ζ
      calc |D ξ| * (2 * Real.pi * |inner ℝ v (ξ - ζ)|)
          = 2 * Real.pi * (|D ξ| * |inner ℝ v (ξ - ζ)|) := by ring
        _ ≤ 2 * Real.pi * (2 * (1 + ‖ζ‖) ^ 3 * ‖v‖ *
            (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ (s / 2)) := by gcongr
        _ = _ := by ring
    have hB := k17_lintegral_bound (by positivity) ζ hE w hT
    have hB' : ∫⁻ ξ, ‖((D ξ : ℝ) : ℂ) * ((𝓕 F : L2Fn n) : Cn n → ℂ) (ξ - ζ)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((4 * Real.pi * (1 + ‖ζ‖) ^ 3 * ‖v‖ *
          Real.sqrt (tanNormSq e s w).toReal) ^ 2) := by
      rw [lintegral_congr_ae (hcongr.mono fun ξ hξ => by rw [hξ])]
      exact hB
    refine (k17_cs (Lp.aestronglyMeasurable _) (hDm.aestronglyMeasurable.mul (hsh F))
      (norm_nonneg z) (by positivity) (le_of_eq (k17_lintegral_fourier_sq z)) hB').trans ?_
    have hsq : 0 ≤ Real.sqrt (tanNormSq e s w).toReal := Real.sqrt_nonneg _
    calc ‖z‖ * (4 * Real.pi * (1 + ‖ζ‖) ^ 3 * ‖v‖ * Real.sqrt (tanNormSq e s w).toReal)
        = (4 * Real.pi * (1 + ‖ζ‖) ^ 3) * ‖v‖ * ‖z‖ * Real.sqrt (tanNormSq e s w).toReal := by
          ring
      _ ≤ K * ‖v‖ * ‖z‖ * Real.sqrt (tanNormSq e s w).toReal := by
          have hk : 4 * Real.pi * (1 + ‖ζ‖) ^ 3 ≤ K := by
            rw [hK]
            exact mul_le_mul_of_nonneg_left h34 (by positivity)
          gcongr
  · -- `|⟪z, [Λ,χ] w⟫| ≤ K |v| ‖y‖ |||w|||`, `z = -∂_v y`
    rw [hform]
    have hcongr : ∀ᵐ ξ ∂volume, (starRingEnd ℂ) (((𝓕 z : L2Fn n) : Cn n → ℂ) ξ) *
        (((D ξ : ℝ) : ℂ) * ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)) =
        (starRingEnd ℂ) (((𝓕 y : L2Fn n) : Cn n → ℂ) ξ) *
          ((((D ξ : ℝ) : ℂ) * (2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) *
            ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)) := by
      filter_upwards [hz] with ξ hξ
      rw [hξ]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    rw [integral_congr_ae hcongr]
    have hE : ∀ ξ, ‖((D ξ : ℝ) : ℂ) * (2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))‖ ≤
        (K * ‖v‖) * (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ (s / 2) := by
      intro ξ
      rw [norm_mul, k17_norm_twoPiI, Complex.norm_real, Real.norm_eq_abs]
      have := k17_symbol_sub_inner_le' he hs0 hs1 hδ.le hv ξ ζ
      calc |D ξ| * (2 * Real.pi * |inner ℝ v ξ|)
          = 2 * Real.pi * (|D ξ| * |inner ℝ v ξ|) := by ring
        _ ≤ 2 * Real.pi * (2 * (1 + ‖ζ‖) ^ 4 * ‖v‖ *
            (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ (s / 2)) := by gcongr
        _ = _ := by rw [hK]; ring
    have hB := k17_lintegral_bound (by positivity) ζ hE w hT
    have hEm : Measurable fun ξ : Cn n => ((D ξ : ℝ) : ℂ) *
        (2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)) :=
      hDm.mul (by fun_prop)
    refine (k17_cs (Lp.aestronglyMeasurable _) (hEm.aestronglyMeasurable.mul (hsh w))
      (norm_nonneg y) (by positivity) (le_of_eq (k17_lintegral_fourier_sq y)) hB).trans
      (le_of_eq ?_)
    ring

/-- Converse of node 18.27.9: if `𝓕G = 2πi⟨a, ξ⟩ 𝓕u` then `G` is the weak derivative of `u`. -/
theorem k17_isWeakDeriv_of_fourier {a : Cn n} {u G : L2Fn n}
    (h : ((𝓕 G : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun ξ =>
      (2 * Real.pi * Complex.I * ((inner ℝ a ξ : ℝ) : ℂ)) * ((𝓕 u : L2Fn n) : Cn n → ℂ) ξ) :
    IsWeakDeriv a u G := by
  intro φ hφ hφc
  set g : 𝓢(Cn n, ℂ) := hφc.toSchwartzMap hφ with hg
  have hgφ : (g : Cn n → ℂ) = φ := rfl
  have hD : ∂_{a} ((u : L2Fn n) : 𝓢'(Cn n, ℂ)) = ((G : L2Fn n) : 𝓢'(Cn n, ℂ)) := by
    have hF : 𝓕 (∂_{a} ((u : L2Fn n) : 𝓢'(Cn n, ℂ))) = 𝓕 ((G : L2Fn n) : 𝓢'(Cn n, ℂ)) := by
      rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
        Lp.fourier_toTemperedDistribution_eq]
      ext ψ
      have htg : Function.HasTemperateGrowth fun x : Cn n => ((inner ℝ x a : ℝ) : ℂ) := by
        fun_prop
      simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
        Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [h] with x hx
      rw [hx, real_inner_comm]
      ring
    have := congrArg 𝓕⁻ hF
    rwa [fourierInv_fourier_eq, fourierInv_fourier_eq] at this
  have hgD := congrArg (fun T : 𝓢'(Cn n, ℂ) => T g) hD
  simp only [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply]
    at hgD
  have e1 : ∫ x, (-∂_{a} g) x • (u : Cn n → ℂ) x =
      -∫ x, (u : Cn n → ℂ) x * fderiv ℝ φ x a := by
    rw [← integral_neg]
    congr 1
    ext x
    rw [← hgφ]
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm]
  have e2 : ∫ x, g x • (G : Cn n → ℂ) x = ∫ x, (G : Cn n → ℂ) x * φ x := by
    congr 1
    ext x
    rw [← hgφ, smul_eq_mul, mul_comm]
  rw [e1, e2] at hgD
  rw [← hgD, neg_neg]

end CConvexGromov.Standard.KohnNirenberg
