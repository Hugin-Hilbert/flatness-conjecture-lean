-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.KohnNirenberg.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Weak directional derivatives of `L²` functions

* `IsWeakDeriv a v F`: `F ∈ L²` is the weak derivative of `v ∈ L²` in the real direction `a`.
* `IsWeakDeriv.schwartz`: the weak derivative identity, assumed for smooth compactly supported
 test functions, holds for all Schwartz test functions (cutoff and dominated convergence).
* `IsWeakDeriv.fourier_ae_eq`: `𝓕F = 2πi ⟨a, ξ⟩ 𝓕v` a.e.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform Filter Topology
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap LineDeriv

variable {n : ℕ}

/-- `F` is the weak derivative of `v` in the real direction `a`. -/
def IsWeakDeriv (a : Cn n) (v F : L2Fn n) : Prop :=
  ∀ φ : Cn n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, (v : Cn n → ℂ) x * fderiv ℝ φ x a = -∫ x, (F : Cn n → ℂ) x * φ x

/-- The weak derivative identity extends from `C_c^∞` to Schwartz test functions. -/
theorem IsWeakDeriv.schwartz {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F)
    (g : 𝓢(Cn n, ℂ)) :
    ∫ x, (v : Cn n → ℂ) x * fderiv ℝ g x a = -∫ x, (F : Cn n → ℂ) x * g x := by
  let θ : ContDiffBump (0 : Cn n) := ⟨1, 2, one_pos, one_lt_two⟩
  let Θ : Cn n → ℂ := fun y => ((θ y : ℝ) : ℂ)
  have hΘ : ContDiff ℝ ∞ Θ := Complex.ofRealCLM.contDiff.comp θ.contDiff
  have hΘc : HasCompactSupport Θ :=
    θ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖fderiv ℝ Θ y‖ ≤ C :=
    (hΘ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hΘc.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hr1 : ∀ k, r k ≤ 1 := fun k => by
    simp only [r]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let c : ℕ → Cn n → ℂ := fun k x => Θ (r k • x)
  have hc : ∀ k, ContDiff ℝ ∞ (c k) := fun k => hΘ.comp (contDiff_const_smul (r k))
  have hc1 : ∀ k x, ‖c k x‖ ≤ 1 := fun k x => by
    simp only [c, Θ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg θ.nonneg]
    exact θ.le_one
  have hcsupp : ∀ k, HasCompactSupport (c k) := fun k => by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) (2 / r k)) fun x hx => ?_
    simp only [c, Θ]
    rw [θ.zero_of_le_dist, Complex.ofReal_zero]
    rw [Metric.mem_closedBall, dist_zero_right, not_le, div_lt_iff₀ (hr0 k)] at hx
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), mul_comm]
    exact hx.le
  have hcfd : ∀ k x, fderiv ℝ (c k) x a = r k • fderiv ℝ Θ (r k • x) a := fun k x => by
    have h1 : HasFDerivAt Θ (fderiv ℝ Θ (r k • x)) (r k • x) :=
      ((hΘ.differentiable (by simp)).differentiableAt).hasFDerivAt
    have h2 : HasFDerivAt (fun x : Cn n => r k • x) (r k • ContinuousLinearMap.id ℝ (Cn n)) x :=
      (hasFDerivAt_id x).const_smul (r k)
    have h3 := (h1.comp x h2).fderiv
    rw [show c k = Θ ∘ fun x : Cn n => r k • x from rfl, h3]
    simp
  have hcfd_le : ∀ k x, ‖fderiv ℝ (c k) x a‖ ≤ r k * (C * ‖a‖) := fun k x => by
    rw [hcfd, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
    exact mul_le_mul_of_nonneg_left
      (((fderiv ℝ Θ (r k • x)).le_opNorm a).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg a))) (hr0 k).le
  have hc_lim : ∀ x, Tendsto (fun k => c k x) atTop (𝓝 1) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
    simp only [c, Θ]
    rw [θ.one_of_mem_closedBall, Complex.ofReal_one]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
    change 1 / ((k : ℝ) + 1) * ‖x‖ ≤ 1
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    have : ‖x‖ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    linarith
  have hcfd_lim : ∀ x, Tendsto (fun k => fderiv ℝ (c k) x a) atTop (𝓝 0) := fun x => by
    refine squeeze_zero_norm (fun k => hcfd_le k x) ?_
    simpa using hr.mul_const (C * ‖a‖)
  -- the test functions
  let φ : ℕ → Cn n → ℂ := fun k x => c k x * g x
  have hφ : ∀ k, ContDiff ℝ ∞ (φ k) := fun k => (hc k).mul (g.smooth ⊤)
  have hφc : ∀ k, HasCompactSupport (φ k) := fun k => (hcsupp k).mul_right
  have hφfd : ∀ k x, fderiv ℝ (φ k) x a =
      c k x * fderiv ℝ g x a + g x * fderiv ℝ (c k) x a := fun k x => by
    have e := fderiv_fun_mul (𝕜 := ℝ)
      (((hc k).differentiable (by simp)).differentiableAt (x := x))
      (((g.smooth ⊤).differentiable (by simp)).differentiableAt (x := x))
    change fderiv ℝ (fun y => c k y * g y) x a = _
    rw [e]
    simp [smul_eq_mul]
  have key : ∀ k, ∫ x, (v : Cn n → ℂ) x * fderiv ℝ (φ k) x a
      = -∫ x, (F : Cn n → ℂ) x * φ k x := fun k => h (φ k) (hφ k) (hφc k)
  -- integrability of the dominating functions
  have hS2 : ∀ f : 𝓢(Cn n, ℂ), MemLp (f : Cn n → ℂ) 2 volume :=
    fun f => SchwartzMap.memLp f 2 _
  have hg2 : MemLp (g : Cn n → ℂ) 2 volume := hS2 g
  have hg'2 : MemLp (fun x => fderiv ℝ g x a) 2 volume := by
    have := hS2 (∂_{a} g)
    refine this.congr_norm ?_ ?_
    · exact (((g.smooth ⊤).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have i1 : Integrable (fun x => ‖(v : Cn n → ℂ) x‖ * ‖fderiv ℝ g x a‖) :=
    (Lp.memLp v).norm.integrable_mul hg'2.norm
  have i2 : Integrable (fun x => ‖(v : Cn n → ℂ) x‖ * ‖g x‖) :=
    (Lp.memLp v).norm.integrable_mul hg2.norm
  have i3 : Integrable (fun x => ‖(F : Cn n → ℂ) x‖ * ‖g x‖) :=
    (Lp.memLp F).norm.integrable_mul hg2.norm
  -- left side
  have L : Tendsto (fun k => ∫ x, (v : Cn n → ℂ) x * fderiv ℝ (φ k) x a) atTop
      (𝓝 (∫ x, (v : Cn n → ℂ) x * fderiv ℝ g x a)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖(v : Cn n → ℂ) x‖ * ‖fderiv ℝ g x a‖ + C * ‖a‖ * (‖(v : Cn n → ℂ) x‖ * ‖g x‖))
      (fun k => ?_) (i1.add (i2.const_mul _)) (fun k => ?_) ?_
    · exact (Lp.aestronglyMeasurable v).mul
        ((((hφ k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul, hφfd]
      have b1 : ‖c k x * fderiv ℝ g x a‖ ≤ ‖fderiv ℝ g x a‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc1 k x)
      have b2 : ‖g x * fderiv ℝ (c k) x a‖ ≤ C * ‖a‖ * ‖g x‖ := by
        rw [norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ((hcfd_le k x).trans ?_) (norm_nonneg _)
        exact mul_le_of_le_one_left (by positivity) (hr1 k)
      calc ‖(v : Cn n → ℂ) x‖ * ‖c k x * fderiv ℝ g x a + g x * fderiv ℝ (c k) x a‖
          ≤ ‖(v : Cn n → ℂ) x‖ * (‖fderiv ℝ g x a‖ + C * ‖a‖ * ‖g x‖) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b1 b2)) (norm_nonneg _)
        _ = _ := by ring
    · refine Filter.Eventually.of_forall fun x => ?_
      have t := ((hc_lim x).mul_const (fderiv ℝ g x a)).add ((hcfd_lim x).const_mul (g x))
      simp only [one_mul, mul_zero, add_zero] at t
      have t2 := t.const_mul ((v : Cn n → ℂ) x)
      refine t2.congr fun k => ?_
      rw [hφfd]
  have R : Tendsto (fun k => -∫ x, (F : Cn n → ℂ) x * φ k x) atTop
      (𝓝 (-∫ x, (F : Cn n → ℂ) x * g x)) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖(F : Cn n → ℂ) x‖ * ‖g x‖) (fun k => ?_) i3 (fun k => ?_) ?_
    · exact (Lp.aestronglyMeasurable F).mul (hφ k).continuous.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hc1 k x))
        (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun x => ?_
      have t := ((hc_lim x).mul_const (g x)).const_mul ((F : Cn n → ℂ) x)
      simpa only [one_mul] using t
  exact tendsto_nhds_unique (L.congr key) R

/-- The distributional derivative of `v` is `F`. -/
theorem IsWeakDeriv.lineDerivOp_eq {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F) :
    ∂_{a} ((v : L2Fn n) : 𝓢'(Cn n, ℂ)) = ((F : L2Fn n) : 𝓢'(Cn n, ℂ)) := by
  ext g
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  have e1 : ∫ x, (-∂_{a} g) x • (v : Cn n → ℂ) x = -∫ x, (v : Cn n → ℂ) x * fderiv ℝ g x a := by
    rw [← integral_neg]
    congr 1
    ext x
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm]
  have e2 : ∫ x, g x • (F : Cn n → ℂ) x = ∫ x, (F : Cn n → ℂ) x * g x := by
    congr 1
    ext x
    simp [mul_comm]
  rw [e1, e2, h.schwartz g, neg_neg]

/-- Fourier transform of a weak directional derivative. -/
theorem IsWeakDeriv.fourier_ae_eq {a : Cn n} {v F : L2Fn n} (h : IsWeakDeriv a v F) :
    ((𝓕 F : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun ξ =>
      (2 * Real.pi * Complex.I * ((⟪a, ξ⟫_ℂ).re : ℂ)) * ((𝓕 v : L2Fn n) : Cn n → ℂ) ξ := by
  have hF := congrArg 𝓕 h.lineDerivOp_eq
  rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq] at hF
  have hm : Continuous fun ξ : Cn n => (2 * Real.pi * Complex.I * ((⟪a, ξ⟫_ℂ).re : ℂ)) := by
    fun_prop
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (locallyIntegrableOn_univ.mp ((locallyIntegrableOn_univ.mpr
      ((Lp.memLp (𝓕 v : L2Fn n)).locallyIntegrable (by norm_num))).continuousOn_mul
        hm.continuousOn isOpen_univ.isLocallyClosed)) ?_
  intro g hg hgc
  have hG1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hG2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  have hGF := congrArg (fun T : 𝓢'(Cn n, ℂ) => T (hG1.toSchwartzMap hG2)) hF
  have htg : Function.HasTemperateGrowth fun x : Cn n => ((inner ℝ x a : ℝ) : ℂ) := by fun_prop
  simp only [smul_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.smulLeftCLM_apply_apply htg, HasCompactSupport.toSchwartzMap_toFun,
    Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul] at hGF
  have e1 : ∫ x, g x • ((𝓕 F : L2Fn n) : Cn n → ℂ) x
      = ∫ x, (g x : ℂ) * ((𝓕 F : L2Fn n) : Cn n → ℂ) x := by
    congr 1
  rw [e1, ← hGF, ← integral_const_mul]
  congr 1
  ext x
  have hsymm : (⟪x, a⟫_ℂ).re = (⟪a, x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) x a
  rw [Complex.real_smul, real_inner_cn, hsymm]
  ring

end CConvexGromov.Standard.KohnNirenberg

