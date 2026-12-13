-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.KohnNirenberg.K27Conj
import CConvexGromov.Standard.KohnNirenberg.K17Char

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `L²` weak derivatives and the Fourier truncation (helper file for block lemma K2.8₀)

General facts about `IsWeakDeriv a v F` (`v, F ∈ L²`, `a` a real direction):

* `isWeakDeriv_iff_fourier`: `IsWeakDeriv a v F ↔ 𝓕F = 2πi⟨a,ξ⟩ 𝓕v` a.e. (node 9 and its converse);
* `IsWeakDeriv.unique`: uniqueness of the weak derivative;
* linearity in `(v, F)` (`add`, `smul`, `neg`, `sub`, `isWeakDeriv_zero`, `isWeakDeriv_sum`) and in the
 direction (`add_dir`, `smul_dir`, `neg_dir`);
* `IsWeakDeriv.star`: conjugation;
* `isClosed_isWeakDeriv`, `IsWeakDeriv.of_tendsto`: the graph is closed in `L² × L²`;
* `IsWeakDeriv.integral_mul_eq_neg`, `IsWeakDeriv.inner_eq_neg`: integration by parts between two
 `L²` functions with `L²` weak derivatives;
* `isWeakDeriv_schwartz`, `isWeakDeriv_of_contDiff`: smooth functions;
* `IsWeakDeriv.fourierMult`: bounded Fourier multipliers preserve weak derivatives.

The Fourier truncation `truncL2 R = 𝓕⁻¹ 1_{‖ξ‖≤R} 𝓕` (`ballInd R = 1_{‖ξ‖≤R}`):

* `fourier_truncL2`, `norm_truncL2_le`, `tendsto_truncL2`, `tendsto_truncL2_nat`;
* `truncDeriv a R = 𝓕⁻¹ 2πi⟨a,ξ⟩ 1_{‖ξ‖≤R} 𝓕`, `isWeakDeriv_truncL2`, `norm_truncDeriv_le`,
 `exists_isWeakDeriv_truncL2`, `IsWeakDeriv.truncL2`, `truncDeriv_eq_of_isWeakDeriv`;
* `tanNormSq_truncL2_le`, `tanNormSq_truncL2_le_mul`, `tanNormSq_truncL2_ne_top`;
* `truncL2_fourierMult_comm`, `truncL2_tanBessel_comm`, `truncL2_star`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform Filter Topology ComplexConjugate
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap LineDeriv

variable {n : ℕ}

/-! ### Fourier transform on `L²`: linearity, norms -/

lemma k2w_fourier_add (f g : L2Fn n) : (𝓕 (f + g) : L2Fn n) = 𝓕 f + 𝓕 g :=
  (Lp.fourierTransformₗᵢ (Cn n) ℂ).map_add f g

lemma k2w_fourier_smul (c : ℂ) (f : L2Fn n) : (𝓕 (c • f) : L2Fn n) = c • 𝓕 f :=
  (Lp.fourierTransformₗᵢ (Cn n) ℂ).map_smul c f

lemma k2w_fourier_neg (f : L2Fn n) : (𝓕 (-f) : L2Fn n) = -𝓕 f :=
  (Lp.fourierTransformₗᵢ (Cn n) ℂ).map_neg f

lemma k2w_fourier_zero : (𝓕 (0 : L2Fn n) : L2Fn n) = 0 :=
  (Lp.fourierTransformₗᵢ (Cn n) ℂ).map_zero

lemma k2w_enorm_sq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]

/-- `‖w‖² = ∫ |ŵ|²` as an `ℝ≥0∞` identity. -/
lemma k2w_lintegral_fourier_sq (w : L2Fn n) :
    ∫⁻ ξ, ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [L2Fn.lintegral_enorm_sq, Lp.norm_fourier_eq]

/-- A Fourier multiplier with a symbol bounded by `C` has norm at most `C`. -/
theorem norm_fourierMult_le {m : Cn n → ℂ} (hm : AEStronglyMeasurable m volume) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ ξ, ‖m ξ‖ ≤ C) (w : L2Fn n) :
    ‖fourierMult m w‖ ≤ C * ‖w‖ := by
  have hmLp : MemLp m ∞ volume := memLp_top_of_bound hm C (Eventually.of_forall hb)
  have key : ENNReal.ofReal (‖fourierMult m w‖ ^ 2) ≤ ENNReal.ofReal ((C * ‖w‖) ^ 2) := by
    rw [← k2w_lintegral_fourier_sq, mul_pow, ENNReal.ofReal_mul (by positivity),
      ← k2w_lintegral_fourier_sq w, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [fourier_fourierMult hmLp w] with ξ hξ
    rw [hξ, enorm_mul, mul_pow]
    gcongr
    rw [k2w_enorm_sq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb ξ) 2)
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-- `fourierMult m` is the zero operator when `m ∉ L^∞` (the junk value). -/
lemma fourierMult_of_not_memLp {m : Cn n → ℂ} (hm : ¬MemLp m ∞ volume) : fourierMult m = 0 := by
  ext1 w
  simp [fourierMult, mulLinf, hm]

/-- Fourier multipliers commute (for symbols outside `L^∞` both sides are `0`). -/
theorem fourierMult_comm (m m' : Cn n → ℂ) (w : L2Fn n) :
    fourierMult m (fourierMult m' w) = fourierMult m' (fourierMult m w) := by
  by_cases hm : MemLp m ∞ volume
  swap
  · simp [fourierMult_of_not_memLp hm]
  by_cases hm' : MemLp m' ∞ volume
  swap
  · simp [fourierMult_of_not_memLp hm']
  apply L2Fn.fourier_injective
  apply Lp.ext
  filter_upwards [fourier_fourierMult hm (fourierMult m' w), fourier_fourierMult hm' w,
    fourier_fourierMult hm' (fourierMult m w), fourier_fourierMult hm w] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-! ### Fourier characterisation, uniqueness, linearity -/

/-- Node 9 and its converse: `IsWeakDeriv a v F ↔ 𝓕F = 2πi⟨a, ξ⟩ 𝓕v` a.e. -/
theorem isWeakDeriv_iff_fourier {a : Cn n} {v F : L2Fn n} :
    IsWeakDeriv a v F ↔ ((𝓕 F : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun ξ =>
      (2 * Real.pi * Complex.I * ((inner ℝ a ξ : ℝ) : ℂ)) * ((𝓕 v : L2Fn n) : Cn n → ℂ) ξ := by
  refine ⟨fun h => ?_, k17_isWeakDeriv_of_fourier⟩
  filter_upwards [h.fourier_ae_eq] with ξ hξ
  rw [hξ, real_inner_cn]

/-- Uniqueness of `L²` weak derivatives. -/
theorem IsWeakDeriv.unique {a : Cn n} {v F F' : L2Fn n} (h : IsWeakDeriv a v F)
    (h' : IsWeakDeriv a v F') : F = F' := by
  apply L2Fn.fourier_injective
  apply Lp.ext
  filter_upwards [isWeakDeriv_iff_fourier.mp h, isWeakDeriv_iff_fourier.mp h'] with ξ h1 h2
  rw [h1, h2]

theorem isWeakDeriv_zero (a : Cn n) : IsWeakDeriv a (0 : L2Fn n) 0 := by
  refine isWeakDeriv_iff_fourier.mpr ?_
  rw [k2w_fourier_zero]
  filter_upwards [(Lp.coeFn_zero ℂ 2 volume : ((0 : L2Fn n) : Cn n → ℂ) =ᵐ[volume] 0)] with ξ h1
  rw [h1, Pi.zero_apply, mul_zero]

theorem IsWeakDeriv.add {a : Cn n} {v v' F F' : L2Fn n} (h : IsWeakDeriv a v F)
    (h' : IsWeakDeriv a v' F') : IsWeakDeriv a (v + v') (F + F') := by
  refine isWeakDeriv_iff_fourier.mpr ?_
  rw [k2w_fourier_add, k2w_fourier_add]
  filter_upwards [isWeakDeriv_iff_fourier.mp h, isWeakDeriv_iff_fourier.mp h',
    Lp.coeFn_add (𝓕 F : L2Fn n) (𝓕 F'), Lp.coeFn_add (𝓕 v : L2Fn n) (𝓕 v')] with ξ h1 h2 h3 h4
  rw [h3, h4, Pi.add_apply, Pi.add_apply, h1, h2]
  ring

theorem IsWeakDeriv.smul {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F) (c : ℂ) :
    IsWeakDeriv a (c • v) (c • F) := by
  refine isWeakDeriv_iff_fourier.mpr ?_
  rw [k2w_fourier_smul, k2w_fourier_smul]
  filter_upwards [isWeakDeriv_iff_fourier.mp h, Lp.coeFn_smul c (𝓕 F : L2Fn n),
    Lp.coeFn_smul c (𝓕 v : L2Fn n)] with ξ h1 h3 h4
  rw [h3, h4, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul, smul_eq_mul]
  ring

theorem IsWeakDeriv.neg {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F) :
    IsWeakDeriv a (-v) (-F) := by
  have := h.smul (-1)
  rwa [neg_one_smul, neg_one_smul] at this

theorem IsWeakDeriv.sub {a : Cn n} {v v' F F' : L2Fn n} (h : IsWeakDeriv a v F)
    (h' : IsWeakDeriv a v' F') : IsWeakDeriv a (v - v') (F - F') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem isWeakDeriv_sum {ι : Type*} (s : Finset ι) {a : Cn n} {v F : ι → L2Fn n}
    (h : ∀ i ∈ s, IsWeakDeriv a (v i) (F i)) :
    IsWeakDeriv a (∑ i ∈ s, v i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWeakDeriv_zero a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Linearity in the direction. -/
theorem IsWeakDeriv.add_dir {a a' : Cn n} {v F F' : L2Fn n} (h : IsWeakDeriv a v F)
    (h' : IsWeakDeriv a' v F') : IsWeakDeriv (a + a') v (F + F') := by
  refine isWeakDeriv_iff_fourier.mpr ?_
  rw [k2w_fourier_add]
  filter_upwards [isWeakDeriv_iff_fourier.mp h, isWeakDeriv_iff_fourier.mp h',
    Lp.coeFn_add (𝓕 F : L2Fn n) (𝓕 F')] with ξ h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2, inner_add_left]
  push_cast
  ring

theorem IsWeakDeriv.smul_dir {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F) (t : ℝ) :
    IsWeakDeriv (t • a) v ((t : ℂ) • F) := by
  refine isWeakDeriv_iff_fourier.mpr ?_
  rw [k2w_fourier_smul]
  filter_upwards [isWeakDeriv_iff_fourier.mp h, Lp.coeFn_smul (t : ℂ) (𝓕 F : L2Fn n)]
    with ξ h1 h3
  rw [h3, Pi.smul_apply, h1, smul_eq_mul, real_inner_smul_left]
  push_cast
  ring

theorem IsWeakDeriv.neg_dir {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F) :
    IsWeakDeriv (-a) v (-F) := by
  have := h.smul_dir (-1)
  rwa [neg_one_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at this

/-! ### Conjugation -/

theorem IsWeakDeriv.star {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F) :
    IsWeakDeriv a (star v) (star F) := by
  refine isWeakDeriv_iff_fourier.mpr ?_
  have hmp : MeasurePreserving (fun ξ : Cn n => -ξ) volume volume :=
    Measure.measurePreserving_neg volume
  have h3 := hmp.quasiMeasurePreserving.ae_eq_comp (isWeakDeriv_iff_fourier.mp h)
  filter_upwards [k27_fourier_star F, k27_fourier_star v, h3] with ξ h1 h2 h4
  simp only [Function.comp_apply] at h4
  rw [h1, h2, h4, inner_neg_right]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

/-! ### Closedness -/

/-- For `ψ ∈ L²`, the pairing `u ↦ ∫ u ψ` is continuous on `L²`. -/
lemma continuous_integral_mul_L2 {ψ : Cn n → ℂ} (hψ : MemLp ψ 2 volume) :
    Continuous fun u : L2Fn n => ∫ x, (u : Cn n → ℂ) x * ψ x := by
  have e : (fun u : L2Fn n => ∫ x, (u : Cn n → ℂ) x * ψ x) =
      fun u => ⟪star (hψ.toLp ψ), u⟫_ℂ := by
    funext u
    rw [← k27_integral_mul_eq_inner]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp] with x hx
    rw [hx, mul_comm]
  rw [e]
  exact continuous_const.inner continuous_id

lemma memLp_two_of_contDiff {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp φ 2 volume := by
  have := (hc.toSchwartzMap hφ).memLp 2 volume
  exact this.congr_norm hφ.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [HasCompactSupport.toSchwartzMap_toFun])

lemma memLp_two_fderiv_of_contDiff {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (a : Cn n) : MemLp (fun x => fderiv ℝ φ x a) 2 volume := by
  have := (∂_{a} (hc.toSchwartzMap hφ)).memLp 2 volume
  refine this.congr_norm ((hφ.continuous_fderiv (by simp)).clm_apply
    continuous_const).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rfl

/-- The graph `{(v, F) | IsWeakDeriv a v F}` is closed in `L² × L²`. -/
theorem isClosed_isWeakDeriv (a : Cn n) :
    IsClosed {p : L2Fn n × L2Fn n | IsWeakDeriv a p.1 p.2} := by
  simp only [IsWeakDeriv, Set.setOf_forall]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hc => ?_
  exact isClosed_eq
    ((continuous_integral_mul_L2 (memLp_two_fderiv_of_contDiff hφ hc a)).comp continuous_fst)
    ((continuous_integral_mul_L2 (memLp_two_of_contDiff hφ hc)).comp continuous_snd).neg

/-- Closedness: `v_k → v`, `F_k → F` in `L²`, `IsWeakDeriv a v_k F_k` imply `IsWeakDeriv a v F`. -/
theorem IsWeakDeriv.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {a : Cn n}
    {v F : ι → L2Fn n} {v₀ F₀ : L2Fn n} (hv : Tendsto v l (𝓝 v₀)) (hF : Tendsto F l (𝓝 F₀))
    (h : ∀ᶠ k in l, IsWeakDeriv a (v k) (F k)) : IsWeakDeriv a v₀ F₀ :=
  (isClosed_isWeakDeriv a).mem_of_tendsto (hv.prodMk_nhds hF) h

/-! ### Integration by parts -/

/-- `∫ f g = ∫ 𝓕f(-ξ) 𝓕g(ξ) dξ` for `f, g ∈ L²`. -/
theorem integral_mul_eq_fourier (f g : L2Fn n) :
    ∫ x, (f : Cn n → ℂ) x * (g : Cn n → ℂ) x =
      ∫ ξ, ((𝓕 f : L2Fn n) : Cn n → ℂ) (-ξ) * ((𝓕 g : L2Fn n) : Cn n → ℂ) ξ := by
  rw [k27_integral_mul_eq_inner, k17_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [k27_fourier_star f] with ξ hξ
  rw [hξ, Complex.conj_conj]

/-- Integration by parts between two `L²` functions with `L²` weak derivatives (bilinear
pairing): `∫ (∂_a u) v = -∫ u (∂_a v)`. -/
theorem IsWeakDeriv.integral_mul_eq_neg {a : Cn n} {u U v V : L2Fn n} (hu : IsWeakDeriv a u U)
    (hv : IsWeakDeriv a v V) :
    ∫ x, (U : Cn n → ℂ) x * (v : Cn n → ℂ) x = -∫ x, (u : Cn n → ℂ) x * (V : Cn n → ℂ) x := by
  rw [integral_mul_eq_fourier, integral_mul_eq_fourier, ← integral_neg]
  have hmp : MeasurePreserving (fun ξ : Cn n => -ξ) volume volume :=
    Measure.measurePreserving_neg volume
  have h3 := hmp.quasiMeasurePreserving.ae_eq_comp (isWeakDeriv_iff_fourier.mp hu)
  refine integral_congr_ae ?_
  filter_upwards [h3, isWeakDeriv_iff_fourier.mp hv] with ξ h1 h2
  simp only [Function.comp_apply] at h1
  rw [h1, h2, inner_neg_right]
  push_cast
  ring

/-- Integration by parts, sesquilinear form: `⟪∂_a u, v⟫ = -⟪u, ∂_a v⟫` (real direction `a`). -/
theorem IsWeakDeriv.inner_eq_neg {a : Cn n} {u U v V : L2Fn n} (hu : IsWeakDeriv a u U)
    (hv : IsWeakDeriv a v V) : ⟪U, v⟫_ℂ = -⟪u, V⟫_ℂ := by
  have h := hu.star.integral_mul_eq_neg hv
  rwa [k27_integral_mul_eq_inner, k27_integral_mul_eq_inner, star_star, star_star] at h

/-! ### Smooth functions -/

/-- A Schwartz function has the weak derivative `∂_a g`. -/
theorem isWeakDeriv_schwartz (a : Cn n) (g : 𝓢(Cn n, ℂ)) :
    IsWeakDeriv a (g.toLp 2 volume) ((∂_{a} g).toLp 2 volume) := by
  apply isWeakDeriv_of_lineDerivOp_eq
  rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]

/-- A smooth compactly supported `φ` has the weak derivative `x ↦ Dφ(x) a`. -/
theorem isWeakDeriv_of_contDiff {a : Cn n} {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    IsWeakDeriv a ((memLp_two_of_contDiff hφ hc).toLp φ)
      ((memLp_two_fderiv_of_contDiff hφ hc a).toLp fun x => fderiv ℝ φ x a) := by
  have h := isWeakDeriv_schwartz a (hc.toSchwartzMap hφ)
  have e1 : (hc.toSchwartzMap hφ).toLp 2 volume = (memLp_two_of_contDiff hφ hc).toLp φ := by
    apply Lp.ext
    filter_upwards [(hc.toSchwartzMap hφ).coeFn_toLp 2 volume,
      (memLp_two_of_contDiff hφ hc).coeFn_toLp] with x h1 h2
    rw [h1, h2, HasCompactSupport.toSchwartzMap_toFun]
  have e2 : (∂_{a} (hc.toSchwartzMap hφ)).toLp 2 volume =
      (memLp_two_fderiv_of_contDiff hφ hc a).toLp fun x => fderiv ℝ φ x a := by
    apply Lp.ext
    filter_upwards [(∂_{a} (hc.toSchwartzMap hφ)).coeFn_toLp 2 volume,
      (memLp_two_fderiv_of_contDiff hφ hc a).coeFn_toLp] with x h1 h2
    rw [h1, h2, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rfl
  rwa [e1, e2] at h

/-! ### Fourier multipliers preserve weak derivatives -/

theorem IsWeakDeriv.fourierMult {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F)
    (m : Cn n → ℂ) : IsWeakDeriv a (fourierMult m v) (fourierMult m F) := by
  by_cases hm : MemLp m ∞ volume
  swap
  · simpa [fourierMult_of_not_memLp hm] using isWeakDeriv_zero a
  refine isWeakDeriv_iff_fourier.mpr ?_
  filter_upwards [isWeakDeriv_iff_fourier.mp h, fourier_fourierMult hm v,
    fourier_fourierMult hm F] with ξ h1 h2 h3
  rw [h3, h2, h1]
  ring

/-! ### The Fourier truncation -/

/-- The indicator `1_{‖ξ‖ ≤ R}` of the closed ball of radius `R`, as a `ℂ`-valued function. -/
noncomputable def ballInd (R : ℝ) : Cn n → ℂ :=
  (Metric.closedBall (0 : Cn n) R).indicator fun _ => 1

/-- The Fourier truncation `truncL2 R w = 𝓕⁻¹ (1_{‖ξ‖≤R} 𝓕w)`. -/
noncomputable def truncL2 (R : ℝ) : L2Fn n →L[ℂ] L2Fn n :=
  fourierMult (ballInd R)

/-- The weak derivative of the truncation: `truncDeriv a R w = 𝓕⁻¹ (2πi⟨a,ξ⟩ 1_{‖ξ‖≤R} 𝓕w)`. -/
noncomputable def truncDeriv (a : Cn n) (R : ℝ) : L2Fn n →L[ℂ] L2Fn n :=
  fourierMult fun ξ => (2 * Real.pi * Complex.I * ((inner ℝ a ξ : ℝ) : ℂ)) * ballInd R ξ

lemma ballInd_apply (R : ℝ) (ξ : Cn n) : ballInd R ξ = if ‖ξ‖ ≤ R then 1 else 0 := by
  simp only [ballInd, Set.indicator, Metric.mem_closedBall, dist_zero_right]

lemma norm_ballInd_le (R : ℝ) (ξ : Cn n) : ‖ballInd R ξ‖ ≤ 1 := by
  rw [ballInd_apply]
  split_ifs <;> simp

lemma measurable_ballInd (R : ℝ) : Measurable (ballInd (n := n) R) :=
  measurable_const.indicator Metric.isClosed_closedBall.measurableSet

lemma memLp_ballInd (R : ℝ) : MemLp (ballInd (n := n) R) ∞ volume :=
  memLp_top_of_bound (measurable_ballInd R).aestronglyMeasurable 1
    (Eventually.of_forall (norm_ballInd_le R))

lemma ballInd_neg (R : ℝ) (ξ : Cn n) : ballInd R (-ξ) = ballInd R ξ := by
  rw [ballInd_apply, ballInd_apply, norm_neg]

lemma norm_truncSymbol_le (a : Cn n) (R : ℝ) (ξ : Cn n) :
    ‖(2 * Real.pi * Complex.I * ((inner ℝ a ξ : ℝ) : ℂ)) * ballInd R ξ‖ ≤
      2 * Real.pi * ‖a‖ * |R| := by
  rw [ballInd_apply]
  split_ifs with h
  · rw [mul_one, k17_norm_twoPiI]
    have hi : |inner ℝ a ξ| ≤ ‖a‖ * |R| :=
      (abs_real_inner_le_norm a ξ).trans (by gcongr; exact h.trans (le_abs_self R))
    calc 2 * Real.pi * |inner ℝ a ξ| ≤ 2 * Real.pi * (‖a‖ * |R|) := by gcongr
      _ = _ := by ring
  · rw [mul_zero, norm_zero]
    positivity

lemma memLp_truncSymbol (a : Cn n) (R : ℝ) :
    MemLp (fun ξ : Cn n => (2 * Real.pi * Complex.I * ((inner ℝ a ξ : ℝ) : ℂ)) * ballInd R ξ)
      ∞ volume := by
  refine memLp_top_of_bound ?_ (2 * Real.pi * ‖a‖ * |R|)
    (Eventually.of_forall (norm_truncSymbol_le a R))
  exact ((by fun_prop : Continuous fun ξ : Cn n =>
    2 * Real.pi * Complex.I * ((inner ℝ a ξ : ℝ) : ℂ)).measurable.mul
    (measurable_ballInd R)).aestronglyMeasurable

/-- (a) `𝓕(truncL2 R w) = 1_{‖ξ‖≤R} 𝓕w` a.e. -/
theorem fourier_truncL2 (R : ℝ) (w : L2Fn n) :
    ((𝓕 (truncL2 R w) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ => ballInd R ξ * ((𝓕 w : L2Fn n) : Cn n → ℂ) ξ :=
  fourier_fourierMult (memLp_ballInd R) w

/-- (b) The truncation is a contraction. -/
theorem norm_truncL2_le (R : ℝ) (w : L2Fn n) : ‖truncL2 R w‖ ≤ ‖w‖ := by
  have := norm_fourierMult_le (measurable_ballInd R).aestronglyMeasurable zero_le_one
    (norm_ballInd_le R) w
  rwa [one_mul] at this

/-- (b) `truncL2 R w → w` in `L²` as `R → ∞`. -/
theorem tendsto_truncL2 (w : L2Fn n) : Tendsto (fun R : ℝ => truncL2 R w) atTop (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set W : Cn n → ℂ := ((𝓕 w : L2Fn n) : Cn n → ℂ) with hW
  have hWm : Measurable W := (Lp.stronglyMeasurable _).measurable
  have hsq : ∀ R : ℝ, ENNReal.ofReal (‖truncL2 R w - w‖ ^ 2) =
      ∫⁻ ξ, ‖ballInd R ξ - 1‖ₑ ^ 2 * ‖W ξ‖ₑ ^ 2 := fun R => by
    rw [← k2w_lintegral_fourier_sq]
    refine lintegral_congr_ae ?_
    rw [sub_eq_add_neg, k2w_fourier_add, k2w_fourier_neg]
    filter_upwards [Lp.coeFn_add (𝓕 (truncL2 R w) : L2Fn n) (-𝓕 w),
      Lp.coeFn_neg (𝓕 w : L2Fn n), fourier_truncL2 R w] with ξ h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.neg_apply, h3, ← mul_pow, ← enorm_mul]
    congr 2
    rw [hW]
    ring
  have hlim : Tendsto (fun R : ℝ => ∫⁻ ξ, ‖ballInd R ξ - 1‖ₑ ^ 2 * ‖W ξ‖ₑ ^ 2) atTop
      (𝓝 (∫⁻ _ξ : Cn n, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun ξ => ‖W ξ‖ₑ ^ 2)
      (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun R => ?_) ?_ ?_
    · exact ((((measurable_ballInd R).sub measurable_const).enorm).pow_const 2).mul
        (hWm.enorm.pow_const 2)
    · refine Eventually.of_forall fun ξ => ?_
      refine mul_le_of_le_one_left zero_le ?_
      rw [ballInd_apply]
      split_ifs <;> simp
    · rw [k2w_lintegral_fourier_sq]
      exact ENNReal.ofReal_ne_top
    · refine Eventually.of_forall fun ξ => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖ξ‖] with R hR
      simp [ballInd_apply, hR]
  rw [lintegral_zero] at hlim
  have h2 : Tendsto (fun R : ℝ => ‖truncL2 R w - w‖ ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    simp only [Function.comp_def, ← hsq, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_zero] at this
    exact this
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h3
  exact h3

/-- (b) The sequential form: `truncL2 (k+1) w → w`. -/
theorem tendsto_truncL2_nat (w : L2Fn n) :
    Tendsto (fun k : ℕ => truncL2 ((k : ℝ) + 1) w) atTop (𝓝 w) :=
  (tendsto_truncL2 w).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- (c) The truncation has the weak derivative `truncDeriv a R w`, for every `R`. -/
theorem isWeakDeriv_truncL2 (a : Cn n) (R : ℝ) (w : L2Fn n) :
    IsWeakDeriv a (truncL2 R w) (truncDeriv a R w) := by
  refine isWeakDeriv_iff_fourier.mpr ?_
  unfold truncDeriv
  filter_upwards [fourier_fourierMult (memLp_truncSymbol a R) w, fourier_truncL2 R w]
    with ξ h1 h2
  rw [h1, h2]
  ring

/-- (c) The bound `‖∂_a truncL2 R w‖ ≤ 2π ‖a‖ R ‖w‖`. -/
theorem norm_truncDeriv_le (a : Cn n) {R : ℝ} (hR : 0 ≤ R) (w : L2Fn n) :
    ‖truncDeriv a R w‖ ≤ 2 * Real.pi * ‖a‖ * R * ‖w‖ := by
  have h := norm_fourierMult_le (memLp_truncSymbol a R).aestronglyMeasurable (by positivity)
    (norm_truncSymbol_le a R) w
  rwa [abs_of_nonneg hR] at h

/-- (c) Existence form. -/
theorem exists_isWeakDeriv_truncL2 (a : Cn n) {R : ℝ} (hR : 0 ≤ R) (w : L2Fn n) :
    ∃ F : L2Fn n, IsWeakDeriv a (truncL2 R w) F ∧ ‖F‖ ≤ 2 * Real.pi * ‖a‖ * R * ‖w‖ :=
  ⟨truncDeriv a R w, isWeakDeriv_truncL2 a R w, norm_truncDeriv_le a hR w⟩

/-- Truncation preserves weak derivatives. -/
theorem IsWeakDeriv.truncL2 {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F) (R : ℝ) :
    IsWeakDeriv a (truncL2 R v) (truncL2 R F) :=
  h.fourierMult (ballInd R)

/-- If `w` has the weak derivative `F`, then `truncDeriv a R w = truncL2 R F`. -/
theorem truncDeriv_eq_of_isWeakDeriv {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F)
    (R : ℝ) : truncDeriv a R v = truncL2 R F :=
  (isWeakDeriv_truncL2 a R v).unique (h.truncL2 R)

/-- (d) `|||truncL2 R w|||_s ≤ |||w|||_s`. -/
theorem tanNormSq_truncL2_le (e : Cn n) (s R : ℝ) (w : L2Fn n) :
    tanNormSq e s (truncL2 R w) ≤ tanNormSq e s w := by
  refine lintegral_mono_ae ?_
  filter_upwards [fourier_truncL2 R w] with ξ hξ
  rw [hξ, enorm_mul, mul_pow]
  gcongr
  refine mul_le_of_le_one_left zero_le ?_
  rw [ballInd_apply]
  split_ifs <;> simp

lemma tanWeight_le_of_norm_le {e : Cn n} (he : ‖e‖ = 1) (s : ℝ) {R : ℝ} {ξ : Cn n}
    (hξ : ‖ξ‖ ≤ R) : tanWeight e s ξ ≤ (1 + R ^ 2) ^ |s| := by
  unfold tanWeight
  have h0 : ‖tanPart e ξ‖ ≤ R := (k17_norm_tanPart_le he ξ).trans hξ
  have h1 : ‖tanPart e ξ‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have ht : 1 ≤ 1 + ‖tanPart e ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖tanPart e ξ‖]
  calc (1 + ‖tanPart e ξ‖ ^ 2) ^ s ≤ (1 + ‖tanPart e ξ‖ ^ 2) ^ |s| :=
        Real.rpow_le_rpow_of_exponent_le ht (le_abs_self s)
    _ ≤ (1 + R ^ 2) ^ |s| :=
        Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg s)

/-- (d) `|||truncL2 R w|||_s² ≤ (1 + R²)^{|s|} ‖w‖²`, for every `s`. -/
theorem tanNormSq_truncL2_le_mul {e : Cn n} (he : ‖e‖ = 1) (s R : ℝ) (w : L2Fn n) :
    tanNormSq e s (truncL2 R w) ≤
      ENNReal.ofReal ((1 + R ^ 2) ^ |s|) * ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [← k2w_lintegral_fourier_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [fourier_truncL2 R w] with ξ hξ
  rw [hξ, ballInd_apply]
  split_ifs with h
  · rw [one_mul]
    gcongr
    exact tanWeight_le_of_norm_le he s h
  · simp

/-- (d) The truncation has finite tangential norm of every order `s`. -/
theorem tanNormSq_truncL2_ne_top {e : Cn n} (he : ‖e‖ = 1) (s R : ℝ) (w : L2Fn n) :
    tanNormSq e s (truncL2 R w) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (tanNormSq_truncL2_le_mul he s R w)

/-- (e) Truncation commutes with every Fourier multiplier `fourierMult m` (no hypothesis on `m`
is needed: for `m ∉ L^∞` both sides are `0`). -/
theorem truncL2_fourierMult_comm (R : ℝ) (m : Cn n → ℂ) (w : L2Fn n) :
    truncL2 R (fourierMult m w) = fourierMult m (truncL2 R w) :=
  fourierMult_comm (ballInd R) m w

/-- (e) Truncation commutes with `Λ_δ`. -/
theorem truncL2_tanBessel_comm (R : ℝ) (e : Cn n) (s δ : ℝ) (w : L2Fn n) :
    truncL2 R (tanBessel e s δ w) = tanBessel e s δ (truncL2 R w) :=
  truncL2_fourierMult_comm R _ w

/-- (e) Truncation commutes with conjugation. -/
theorem truncL2_star (R : ℝ) (w : L2Fn n) : truncL2 R (star w) = star (truncL2 R w) := by
  apply L2Fn.fourier_injective
  have hmp : MeasurePreserving (fun ξ : Cn n => -ξ) volume volume :=
    Measure.measurePreserving_neg volume
  have h3 := hmp.quasiMeasurePreserving.ae_eq_comp (fourier_truncL2 R w)
  apply Lp.ext
  filter_upwards [fourier_truncL2 R (star w), k27_fourier_star w,
    k27_fourier_star (truncL2 R w), h3] with ξ h1 h2 h4 h5
  rw [h1, h2, h4]
  simp only [Function.comp_apply] at h5
  rw [h5, ballInd_neg, map_mul, ballInd_apply]
  split_ifs <;> simp

end CConvexGromov.Standard.KohnNirenberg
