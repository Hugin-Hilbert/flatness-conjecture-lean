import Flatness.WeightedRadial
import CConvexGromov.Foundations.API.Dbar
import Catlin.Standard.Holomorphic.WirtingerChain
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Convolution against a smooth compact kernel turns distributional
holomorphicity into ordinary holomorphicity on the smaller ball.
The derivative calculations are adapted to a general smooth kernel from
CConvexGromov/Standard/Mkh/PartAMollify.lean, Apache-2.0, revision
28f5d83f4b9f12ff2ad2d077f5a6767c27451bfb. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory CConvexGromov Filter Set Metric
open scoped ContDiff Topology Convolution

namespace Flatness.Weighted
variable {n : ℕ} {R : ℝ} {a : Cn n} {U : Set (Cn n)} {u v : Cn n → ℂ}

def WeakTest (U : Set (Cn n)) (u : Cn n → ℂ) : Prop :=
  ∀ (j : Fin n) (ψ : Cn n → ℂ), IsTestFn U ψ →
    (∫ y, u y * dbarPartial j ψ y) = 0

lemma weak_local (hw : WeakTest U u) {B : Set (Cn n)} (hBU : B ⊆ U) (he : EqOn v u B) :
    WeakTest B v := by
  intro j ψ hψ
  rw [← hw j ψ (hψ.mono hBU)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ B
  · rw [he hy]
  · have hz : dbarPartial j ψ y = 0 :=
      Classical.byContradiction fun hn => hy ((hψ.dbarPartial j).2.2 (subset_tsupport _ hn))
    rw [hz,mul_zero,mul_zero]

def mix (κ : Cn n → ℝ) (v : Cn n → ℂ) :=
  κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v

def probe (κ : Cn n → ℝ) (x y : Cn n) : ℂ := κ (x-y)

lemma mix_integral (κ : Cn n → ℝ) (v : Cn n → ℂ) (x : Cn n) :
    mix κ v x = ∫ y, v y * probe κ x y := by
  unfold mix
  rw [convolution_lsmul_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [probe,Complex.real_smul,mul_comm]

variable {κ : Cn n → ℝ}

lemma probe_smooth (hc : ContDiff ℝ ∞ κ) (x : Cn n) : ContDiff ℝ ∞ (probe κ x) :=
  Complex.ofRealCLM.contDiff.comp (hc.comp (contDiff_const.sub contDiff_id))

lemma probe_support (hκ : ∀ y, R < ‖y‖ → κ y = 0) (x : Cn n) :
    tsupport (probe κ x) ⊆ closedBall x R := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  by_contra! hl
  exact hy (by simp [probe,hκ _ hl])

lemma probe_cs (hκ : ∀ y, R < ‖y‖ → κ y = 0) (x : Cn n) : HasCompactSupport (probe κ x) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (probe_support hκ x)

lemma mix_dPartial (hc : ContDiff ℝ ∞ κ) (hκ : ∀ y, R < ‖y‖ → κ y = 0)
    (hv : MemLp v 2 volume) (j : Fin n) (x : Cn n) :
    dbarPartial j (mix κ v) x = -∫ y, v y * dbarPartial j (probe κ x) y := by
  have hl : LocallyIntegrable v volume := hv.locallyIntegrable (by norm_num)
  have hκcs : HasCompactSupport κ := HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun y hy => hκ y (by simpa [mem_closedBall] using hy)
  have hc1 : ContDiff ℝ 1 κ := hc.of_le (by simp)
  have der (w : Cn n) :
      fderiv ℝ (mix κ v) x w = -∫ y, v y * fderiv ℝ (probe κ x) y w := by
    have hF := hκcs.hasFDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip hl hc1 x
    rw [mix, ← convolution_flip, hF.fderiv,
      convolution_precompR_apply _ hl (hκcs.fderiv ℝ) (hc1.continuous_fderiv one_ne_zero), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h1 : HasFDerivAt (fun y : Cn n => x - y) (-ContinuousLinearMap.id ℝ _) y := by
      simpa using (hasFDerivAt_id y).const_sub x
    have h2 := (hc1.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y h1
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp y h2
    have he : fderiv ℝ (probe κ x) y w = -((fderiv ℝ κ (x-y) w : ℝ) : ℂ) := by
      have h4 : fderiv ℝ (probe κ x) y =
          Complex.ofRealCLM.comp ((fderiv ℝ κ (x-y)).comp (-ContinuousLinearMap.id ℝ _)) :=
        h3.fderiv
      rw [h4]
      simp
    change (fderiv ℝ κ (x-y) w) • v y = -(v y * fderiv ℝ (probe κ x) y w)
    rw [he,Complex.real_smul]
    ring
  have hi (w : Cn n) : Integrable (fun y => v y * fderiv ℝ (probe κ x) y w) volume := by
    have h := hl.integrable_smul_left_of_hasCompactSupport
      (cont_fderiv_apply_of_c1 ((probe_smooth hc x).of_le (by simp)) w)
      (hasCompactSupport_fderiv_apply (probe_cs hκ x) w)
    simpa [mul_comm] using h
  unfold dbarPartial
  simp_rw [der]
  have hform (y : Cn n) :
      v y * ((1/2:ℂ) * (fderiv ℝ (probe κ x) y (EuclideanSpace.single j 1) +
       Complex.I * fderiv ℝ (probe κ x) y (EuclideanSpace.single j Complex.I))) =
      (1/2:ℂ) * (v y * fderiv ℝ (probe κ x) y (EuclideanSpace.single j 1) +
       Complex.I * (v y * fderiv ℝ (probe κ x) y (EuclideanSpace.single j Complex.I))) := by ring
  simp_rw [hform]
  rw [integral_const_mul,integral_add (hi _) ((hi _).const_mul _),integral_const_mul]
  ring

lemma mix_smooth (hc : ContDiff ℝ ∞ κ) (hκ : ∀ y, R < ‖y‖ → κ y = 0)
    (hv : MemLp v 2 volume) : ContDiff ℝ ∞ (mix κ v) := by
  have hκcs : HasCompactSupport κ := HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun y hy => hκ y (by simpa [mem_closedBall] using hy)
  exact hκcs.contDiff_convolution_left _ hc (hv.locallyIntegrable (by norm_num))

lemma mix_holo (hc : ContDiff ℝ ∞ κ) (hκ : ∀ y, R < ‖y‖ → κ y = 0)
    (hv : MemLp v 2 volume) (hR : 0 < R) (hw : WeakTest (ball a (4*R)) v) :
    DifferentiableOn ℂ (mix κ v) (closedBall a (2*R)) := by
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  rw [Catlin.differentiableAt_complex_iff_dzbar_eq_zero]
  refine ⟨(mix_smooth hc hκ hv).differentiable (by simp) _, fun j => ?_⟩
  have ht : IsTestFn (ball a (4*R)) (probe κ x) := by
    refine ⟨probe_smooth hc x,probe_cs hκ x,(probe_support hκ x).trans ?_⟩
    intro y hy
    rw [mem_ball]
    exact (dist_triangle y x a).trans_lt
      (by linarith [mem_closedBall.mp hx, mem_closedBall.mp hy])
  rw [Catlin.dzbar_eq_dbarPartial,mix_dPartial hc hκ hv,hw j _ ht,neg_zero]

end Flatness.Weighted
