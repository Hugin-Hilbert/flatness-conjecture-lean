-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartFCoef
import CConvexGromov.Paper.S18.Lem_18_23_28

/-!
# Part F: Step 2 of the uniform energy bound (plan of 13 November 2026, `prop:R-flat-energy`)

`energy_step2`: let `v ∈ H¹(E)` vanish a.e. outside a compact set `K ⊆ W` and a.e. on
`{⟨y,e⟩ > 0}`, where `B` is elliptic with constant `lam` on `W`, and assume
`|∫ v div(B∇ψ)| ≤ M₁ (‖∇ψ‖ + ‖ψ‖₂)` for all test functions `ψ` supported in `{⟨y,e⟩ < 0} ∩ U`,
`U ⊇ K` open. Then `‖D_u v‖₂ ≤ C ‖u‖`, where `C` only depends on `M₁`, `lam`, a bound `Nn` for
`‖v‖₂` and the dimension.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology Function
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "bE" => (stdOrthonormalBasis ℝ E)

/-- Ellipticity in coordinates, real vectors. -/
theorem ellip_real {B : E → E →L[ℝ] E} {lam : ℝ} {y : E}
    (hy : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (B y ξ) ξ) (p : Fin (Module.finrank ℝ E) → ℝ) :
    lam * ∑ i, p i ^ 2 ≤ ∑ i, ∑ j, inner ℝ (bE j) (B y (bE i)) * (p i * p j) := by
  have h := hy (∑ i, p i • bE i)
  have hn : ‖∑ i, p i • bE i‖ ^ 2 = ∑ i, p i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ E).orthonormal.inner_sum]
    simp [sq]
  have hi : inner ℝ (B y (∑ i, p i • bE i)) (∑ i, p i • bE i) =
      ∑ i, ∑ j, inner ℝ (bE j) (B y (bE i)) * (p i * p j) := by
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_comm (bE j)]
    ring
  rw [hn, hi] at h
  exact h

/-- Ellipticity in coordinates, complex vectors. -/
theorem ellip_complex {B : E → E →L[ℝ] E} {lam : ℝ} {y : E}
    (hy : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (B y ξ) ξ) (z : Fin (Module.finrank ℝ E) → ℂ) :
    lam * ∑ i, ‖z i‖ ^ 2 ≤ (∑ i, z i * ∑ j, coefB B i j y * star (z j)).re := by
  have h1 := ellip_real hy (fun i => (z i).re)
  have h2 := ellip_real hy (fun i => (z i).im)
  have e1 : (∑ i, z i * ∑ j, coefB B i j y * star (z j)).re =
      (∑ i, ∑ j, inner ℝ (bE j) (B y (bE i)) * ((z i).re * (z j).re)) +
        ∑ i, ∑ j, inner ℝ (bE j) (B y (bE i)) * ((z i).im * (z j).im) := by
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coefB, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.mul_im]
    ring
  have e2 : ∑ i, ‖z i‖ ^ 2 = (∑ i, (z i).re ^ 2) + ∑ i, (z i).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [e1, e2, mul_add]
  exact add_le_add h1 h2

/-- A weak derivative along a linear combination of directions. -/
theorem hasWeakDeriv_sum_dir {ι : Type*} (s : Finset ι) {v : E → ℂ} (hv : MemLp v 2 volume)
    (c : ι → ℝ) (w : ι → E) (g : ι → E → ℂ) (h : ∀ i ∈ s, HasWeakDeriv (w i) v (g i)) :
    HasWeakDeriv (∑ i ∈ s, c i • w i) v (fun y => ∑ i ∈ s, (c i : ℂ) * g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨hv, ?_, fun θ _ _ => ?_⟩
    · simp
    · simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).smul_dir (c a)).add_dir
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem quad_bound {lam M₁ Nn G : ℝ} (hlam : 0 < lam) (hM₁ : 0 ≤ M₁) (hNn : 0 ≤ Nn)
    (h : lam * G ^ 2 ≤ M₁ * (G + Nn)) :
    G ≤ M₁ / lam + Real.sqrt (M₁ * Nn / lam) := by
  have hp0 : 0 ≤ M₁ / lam := div_nonneg hM₁ hlam.le
  have hq0 : 0 ≤ M₁ * Nn / lam := div_nonneg (mul_nonneg hM₁ hNn) hlam.le
  have hs0 : 0 ≤ Real.sqrt (M₁ * Nn / lam) := Real.sqrt_nonneg _
  have hss : Real.sqrt (M₁ * Nn / lam) * Real.sqrt (M₁ * Nn / lam) = M₁ * Nn / lam :=
    Real.mul_self_sqrt hq0
  have h1 : G ^ 2 ≤ M₁ / lam * G + Real.sqrt (M₁ * Nn / lam) * Real.sqrt (M₁ * Nn / lam) := by
    rw [hss]
    have : G ^ 2 ≤ M₁ * (G + Nn) / lam := by
      rw [le_div_iff₀ hlam]
      linarith
    calc G ^ 2 ≤ M₁ * (G + Nn) / lam := this
      _ = M₁ / lam * G + M₁ * Nn / lam := by ring
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [mul_pos (show 0 < G - M₁ / lam - Real.sqrt (M₁ * Nn / lam) by linarith)
    (show 0 < G + Real.sqrt (M₁ * Nn / lam) by linarith), mul_nonneg hp0 hs0]

theorem eLpNorm_bdd_mul_le {a f : E → ℂ} {Ma : ℝ} (_ha : Continuous a) (hab : ∀ y, ‖a y‖ ≤ Ma)
    (_hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun y => a y * f y) 2 volume ≤ ENNReal.ofReal Ma * eLpNorm f 2 volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (ae_of_all _ fun y => by
      show ‖a y * f y‖ ≤ Ma * ‖f y‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hab y) (norm_nonneg _)) 2

/-- The energy estimate for the weak derivatives along the standard basis. -/
theorem energy_step2_basis (e : E) (he : ‖e‖ = 1) (W : Set E)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ ∞ B) (MB : ℝ) (hB1 : ∀ y, ‖B y‖ ≤ MB)
    (lam : ℝ) (hlam : 0 < lam) (hBe : ∀ y ∈ W, ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (B y ξ) ξ)
    (M₁ Nn : ℝ) (hM₁ : 0 ≤ M₁) (hNn : 0 ≤ Nn)
    (v : E → ℂ) (K U : Set E) (hv : MemLp v 2 volume)
    (hvN : (eLpNorm v 2 volume).toReal ≤ Nn) (hK : IsCompact K) (hKW : K ⊆ W) (hU : IsOpen U)
    (hKU : K ⊆ U) (hv0 : ∀ᵐ y, y ∉ K → v y = 0) (hv1 : ∀ᵐ y, 0 < inner ℝ y e → v y = 0)
    (g : Fin (Module.finrank ℝ E) → E → ℂ) (hg : ∀ i, HasWeakDeriv (bE i) v (g i))
    (hest : ∀ ψ : E → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ {y | inner ℝ y e < 0} ∩ U →
      ‖∫ y, v y * divB B ψ y‖ ≤ M₁ * (gradL2 ψ + Real.sqrt (∫ y, ‖ψ y‖ ^ 2))) :
    Real.sqrt (∑ i, ∫ y, ‖g i y‖ ^ 2) ≤ M₁ / lam + Real.sqrt (M₁ * Nn / lam) := by
  classical
  have hvs : MemLp (fun y => star (v y)) 2 volume := MemLp.star hv
  have hvs0 : ∀ᵐ y, y ∉ K → star (v y) = 0 := hv0.mono fun y hy h => by rw [hy h, star_zero]
  have hvs1 : ∀ᵐ y, 0 < inner ℝ y e → star (v y) = 0 :=
    hv1.mono fun y hy h => by rw [hy h, star_zero]
  obtain ⟨ψ, hψ, hψv, hψd⟩ :=
    CConvexGromov.Paper.lem_18_23_28 e he _ hvs K U hK hU hKU hvs0 hvs1
  have hgs : ∀ i, HasWeakDeriv (bE i) (fun y => star (v y)) (fun y => star (g i y)) :=
    fun i => HasWeakDeriv.star (hg i)
  have hgL : ∀ i, MemLp (g i) 2 volume := fun i => (hg i).2.1
  have hgsL : ∀ i, MemLp (fun y => star (g i y)) 2 volume := fun i => (hgs i).2.1
  have hψ1 : ∀ m, ContDiff ℝ 1 (ψ m) := fun m => (hψ m).1.of_le (by exact_mod_cast le_top)
  have hDL : ∀ m j, MemLp (fun y => fderiv ℝ (ψ m) y (bE j)) 2 volume := fun m j =>
    memLp_fderiv_apply (hψ1 m) (hψ m).2.1 (bE j)
  have hDt : ∀ j, Tendsto (fun m => eLpNorm ((fun y => fderiv ℝ (ψ m) y (bE j)) -
      fun y => star (g j y)) 2 volume) atTop (𝓝 0) := fun j => hψd (bE j) _ (hgs j)
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Fin (Module.finrank ℝ E) → E → ℂ,
      ∀ m i, T m i = fun z => fderiv ℝ (ψ m) z (B z (bE i)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Fin (Module.finrank ℝ E) → E → ℂ,
      ∀ i z, X i z = ∑ j, coefB B i j z * star (g j z) := ⟨_, fun _ _ => rfl⟩
  have hTeq : ∀ m i z, T m i z = ∑ j, coefB B i j z * fderiv ℝ (ψ m) z (bE j) := by
    intro m i z
    rw [hT]
    exact fderiv_apply_B (ψ m) B z i
  have hTs : ∀ m i, ContDiff ℝ ∞ (T m i) := by
    intro m i
    rw [hT]
    exact ((hψ m).1.fderiv_right (m := ∞) (by simp)).clm_apply (hB.clm_apply contDiff_const)
  have hTc : ∀ m i, HasCompactSupport (T m i) := by
    intro m i
    refine ((hψ m).2.1.fderiv ℝ).mono fun z hz => ?_
    rw [Function.mem_support] at hz ⊢
    intro h0
    apply hz
    rw [hT]
    simp [h0]
  have hTL : ∀ m i, MemLp (T m i) 2 volume := fun m i =>
    memLp_two_of_continuous_hasCompactSupport (hTs m i).continuous (hTc m i)
  have hXL : ∀ i, MemLp (X i) 2 volume := by
    intro i
    have hfun : X i = fun z => ∑ j, coefB B i j z * star (g j z) := funext fun z => hX i z
    rw [hfun]
    refine memLp_finsetSum _ fun j _ => ?_
    refine ⟨(contDiff_coefB hB i j).continuous.aestronglyMeasurable.mul (hgsL j).aestronglyMeasurable,?_⟩
    exact lt_of_le_of_lt (eLpNorm_bdd_mul_le (contDiff_coefB hB i j).continuous
      (norm_coefB_le hB1 i j) (hgsL j).aestronglyMeasurable)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hgsL j).eLpNorm_lt_top)
  have hTX : ∀ i, Tendsto (fun m => eLpNorm (T m i - X i) 2 volume) atTop (𝓝 0) := by
    intro i
    have hr : Tendsto (fun m => ∑ j, ENNReal.ofReal MB *
        eLpNorm ((fun y => fderiv ℝ (ψ m) y (bE j)) - fun y => star (g j y)) 2 volume)
        atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
        (fun j _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal MB) (hDt j)
          (Or.inr ENNReal.ofReal_ne_top))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => bot_le) fun m => ?_
    have hfun : T m i - X i = ∑ j, fun y => coefB B i j y *
        ((fun y => fderiv ℝ (ψ m) y (bE j)) - fun y => star (g j y)) y := by
      funext z
      simp only [Pi.sub_apply, Finset.sum_apply, hTeq, hX, mul_sub, Finset.sum_sub_distrib]
    show eLpNorm (T m i - X i) 2 volume ≤ _
    rw [hfun]
    refine (eLpNorm_sum_le (fun j _ => (contDiff_coefB hB i j).continuous.aestronglyMeasurable.mul
      ((hDL m j).sub (hgsL j)).aestronglyMeasurable) (by norm_num)).trans (Finset.sum_le_sum fun j _ => ?_)
    exact eLpNorm_bdd_mul_le (contDiff_coefB hB i j).continuous (norm_coefB_le hB1 i j)
      ((hDL m j).sub (hgsL j)).aestronglyMeasurable
  -- the identity for each `m`
  have hstep3 : ∀ m, ∫ y, v y * divB B (ψ m) y = -∑ i, ∫ y, g i y * T m i y := by
    intro m
    have hd : ∀ y, v y * divB B (ψ m) y = ∑ i, v y * fderiv ℝ (T m i) y (bE i) := by
      intro y
      simp only [divB, hT, Finset.mul_sum]
    simp only [hd]
    rw [integral_finsetSum (f := fun i y => v y * fderiv ℝ (T m i) y (bE i)) _
      (fun i _ => hv.integrable_mul
      (memLp_fderiv_apply ((hTs m i).of_le (by exact_mod_cast le_top)) (hTc m i) (bE i))),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (hg i).2.2 (T m i) (hTs m i) (hTc m i)
  have hlim1 : Tendsto (fun m => ‖∫ y, v y * divB B (ψ m) y‖) atTop
      (𝓝 ‖∑ i, ∫ y, g i y * X i y‖) := by
    have h1 : Tendsto (fun m => ∑ i, ∫ y, g i y * T m i y) atTop
        (𝓝 (∑ i, ∫ y, g i y * X i y)) :=
      tendsto_finsetSum _ fun i _ =>
        tendsto_integral_mul_of_tendsto_eLpNorm (f := fun _ => g i) (fun _ => hgL i) (hgL i)
          (fun m => hTL m i) (hXL i) (by simp) (hTX i)
    have h2 := h1.neg.norm
    simp only [norm_neg] at h2
    refine h2.congr fun m => ?_
    rw [hstep3 m, norm_neg]
  have hgrad : Tendsto (fun m => gradL2 (ψ m)) atTop
      (𝓝 (Real.sqrt (∑ i, ∫ y, ‖g i y‖ ^ 2))) := by
    simp only [gradL2]
    refine (Real.continuous_sqrt.tendsto _).comp ?_
    refine tendsto_finsetSum _ fun i _ => ?_
    have := tendsto_integral_norm_sq_of_tendsto_eLpNorm (fun m => hDL m i) (hgsL i) (hDt i)
    simpa only [norm_star] using this
  have hnorm : Tendsto (fun m => Real.sqrt (∫ y, ‖ψ m y‖ ^ 2)) atTop
      (𝓝 (Real.sqrt (∫ y, ‖v y‖ ^ 2))) := by
    refine (Real.continuous_sqrt.tendsto _).comp ?_
    have := tendsto_integral_norm_sq_of_tendsto_eLpNorm
      (fun m => memLp_two_of_continuous_hasCompactSupport (hψ m).1.continuous (hψ m).2.1)
      hvs hψv
    simpa only [norm_star] using this
  have hle : ‖∑ i, ∫ y, g i y * X i y‖ ≤
      M₁ * (Real.sqrt (∑ i, ∫ y, ‖g i y‖ ^ 2) + Real.sqrt (∫ y, ‖v y‖ ^ 2)) :=
    le_of_tendsto_of_tendsto hlim1 ((hgrad.add hnorm).const_mul M₁)
      (Eventually.of_forall fun m => hest (ψ m) (hψ m).1 (hψ m).2.1 (hψ m).2.2)
  have hsqv : Real.sqrt (∫ y, ‖v y‖ ^ 2) ≤ Nn := by
    rw [integral_norm_sq_eq_eLpNorm hv, Real.sqrt_sq ENNReal.toReal_nonneg]
    exact hvN
  have hae0 : ∀ᵐ y, y ∉ K → ∀ i, g i y = 0 := by
    have := ae_all_iff.mpr fun i => (hg i).ae_eq_zero_of_isOpen hK.isClosed.isOpen_compl
      (hv0.mono fun y hy h => hy h)
    filter_upwards [this] with y hy hyK i using hy i hyK
  have hint : ∀ i, Integrable (fun y => g i y * X i y) volume := fun i =>
    (hgL i).integrable_mul (hXL i)
  have hF : Integrable (fun y => ∑ i, g i y * X i y) volume :=
    integrable_finsetSum _ fun i _ => hint i
  have hre : (∑ i, ∫ y, g i y * X i y).re = ∫ y, (∑ i, g i y * X i y).re := by
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    exact (Complex.reCLM.integral_comp_comm hF).symm
  have hg2 : ∀ i, Integrable (fun y => ‖g i y‖ ^ 2) volume := fun i =>
    MemLp.integrable_sq (MemLp.norm (hgL i))
  have hlow : lam * ∑ i, ∫ y, ‖g i y‖ ^ 2 ≤ ∫ y, (∑ i, g i y * X i y).re := by
    rw [← integral_finsetSum _ (fun i _ => hg2 i), ← integral_const_mul]
    refine integral_mono_ae ((integrable_finsetSum _ fun i _ => hg2 i).const_mul lam)
      (Complex.reCLM.integrable_comp hF) ?_
    filter_upwards [hae0] with y hy
    by_cases hyK : y ∈ K
    · have := ellip_complex (hBe y (hKW hyK)) (fun i => g i y)
      simpa only [hX] using this
    · simp [hy hyK]
  have hsum0 : 0 ≤ ∑ i, ∫ y, ‖g i y‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun y => by positivity
  refine quad_bound hlam hM₁ hNn ?_
  rw [Real.sq_sqrt hsum0]
  calc lam * ∑ i, ∫ y, ‖g i y‖ ^ 2 ≤ ∫ y, (∑ i, g i y * X i y).re := hlow
    _ = (∑ i, ∫ y, g i y * X i y).re := hre.symm
    _ ≤ ‖∑ i, ∫ y, g i y * X i y‖ := Complex.re_le_norm _
    _ ≤ M₁ * (Real.sqrt (∑ i, ∫ y, ‖g i y‖ ^ 2) + Real.sqrt (∫ y, ‖v y‖ ^ 2)) := hle
    _ ≤ M₁ * (Real.sqrt (∑ i, ∫ y, ‖g i y‖ ^ 2) + Nn) := by gcongr

/-- Step 2 of `prop:R-flat-energy`: the energy estimate, by testing with (approximations of) the
conjugate of `v` and ellipticity. -/
theorem energy_step2 (e : E) (he : ‖e‖ = 1) (W : Set E) (hW : IsOpen W)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ ∞ B) (MB : ℝ) (hB1 : ∀ y, ‖B y‖ ≤ MB)
    (hBs : ∀ y ξ ζ, inner ℝ (B y ξ) ζ = inner ℝ ξ (B y ζ))
    (lam : ℝ) (hlam : 0 < lam) (hBe : ∀ y ∈ W, ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (B y ξ) ξ)
    (M₁ Nn : ℝ) (hM₁ : 0 ≤ M₁) (hNn : 0 ≤ Nn) :
    ∃ C : ℝ, ∀ (v : E → ℂ) (K U : Set E), MemLp v 2 volume →
      (eLpNorm v 2 volume).toReal ≤ Nn → IsCompact K → K ⊆ W → IsOpen U → K ⊆ U →
      (∀ᵐ y, y ∉ K → v y = 0) → (∀ᵐ y, 0 < inner ℝ y e → v y = 0) →
      (∀ u : E, ∃ g : E → ℂ, HasWeakDeriv u v g) →
      (∀ ψ : E → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ {y | inner ℝ y e < 0} ∩ U →
        ‖∫ y, v y * divB B ψ y‖ ≤ M₁ * (gradL2 ψ + Real.sqrt (∫ y, ‖ψ y‖ ^ 2))) →
      ∀ u : E, ∃ g : E → ℂ, HasWeakDeriv u v g ∧
        eLpNorm g 2 volume ≤ ENNReal.ofReal (C * ‖u‖) := by
  refine ⟨(Module.finrank ℝ E : ℝ) * (M₁ / lam + Real.sqrt (M₁ * Nn / lam)), ?_⟩
  intro v K U hv hvN hK hKW hU hKU hv0 hv1 hH1 hest u
  choose g hg using fun i => hH1 (bE i)
  have hGb := energy_step2_basis e he W B hB MB hB1 lam hlam hBe M₁ Nn hM₁ hNn v K U hv hvN hK
    hKW hU hKU hv0 hv1 g hg hest
  have hGb0 : 0 ≤ M₁ / lam + Real.sqrt (M₁ * Nn / lam) :=
    add_nonneg (div_nonneg hM₁ hlam.le) (Real.sqrt_nonneg _)
  refine ⟨fun y => ∑ i, (((stdOrthonormalBasis ℝ E).repr u i : ℝ) : ℂ) * g i y, ?_, ?_⟩
  · have h := hasWeakDeriv_sum_dir Finset.univ hv (fun i => (stdOrthonormalBasis ℝ E).repr u i) (fun i => bE i) g
      (fun i _ => hg i)
    have hu : ∑ i, (stdOrthonormalBasis ℝ E).repr u i • bE i = u := (stdOrthonormalBasis ℝ E).sum_repr u
    beta_reduce at h
    rw [hu] at h
    exact h
  · have hgi : ∀ i, eLpNorm (g i) 2 volume ≤
        ENNReal.ofReal (M₁ / lam + Real.sqrt (M₁ * Nn / lam)) := by
      intro i
      have hL : MemLp (g i) 2 volume := (hg i).2.1
      rw [← ENNReal.ofReal_toReal hL.eLpNorm_lt_top.ne]
      apply ENNReal.ofReal_le_ofReal
      refine le_trans ?_ hGb
      apply Real.le_sqrt_of_sq_le
      rw [← integral_norm_sq_eq_eLpNorm hL]
      exact Finset.single_le_sum (f := fun i => ∫ y, ‖g i y‖ ^ 2)
        (fun j _ => integral_nonneg fun y => by positivity) (Finset.mem_univ i)
    have hci : ∀ i, |(stdOrthonormalBasis ℝ E).repr u i| ≤ ‖u‖ := by
      intro i
      rw [OrthonormalBasis.repr_apply_apply]
      calc |inner ℝ (bE i) u| ≤ ‖bE i‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = ‖u‖ := by rw [(stdOrthonormalBasis ℝ E).norm_eq_one i, one_mul]
    have hfun : (fun y => ∑ i, (((stdOrthonormalBasis ℝ E).repr u i : ℝ) : ℂ) * g i y) =
        ∑ i, (((stdOrthonormalBasis ℝ E).repr u i : ℝ) : ℂ) • g i := by
      funext y
      simp [Finset.sum_apply]
    rw [hfun]
    calc eLpNorm (∑ i, (((stdOrthonormalBasis ℝ E).repr u i : ℝ) : ℂ) • g i) 2 volume
        ≤ ∑ i, eLpNorm ((((stdOrthonormalBasis ℝ E).repr u i : ℝ) : ℂ) • g i) 2 volume :=
          eLpNorm_sum_le (fun i _ => ((hg i).2.1.const_smul
            (((stdOrthonormalBasis ℝ E).repr u i : ℝ) : ℂ)).aestronglyMeasurable) (by norm_num)
      _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ENNReal.ofReal ‖u‖ *
            ENNReal.ofReal (M₁ / lam + Real.sqrt (M₁ * Nn / lam)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [eLpNorm_const_smul]
          refine mul_le_mul' ?_ (hgi i)
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (hci i)
      _ = ENNReal.ofReal ((Module.finrank ℝ E : ℝ) *
            (M₁ / lam + Real.sqrt (M₁ * Nn / lam)) * ‖u‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_natCast (Module.finrank ℝ E),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring

end CConvexGromov.Standard.Mkh
