import Flatness.WeightedFactor
import CConvexGromov.Standard.Mkh.Flat
import Mathlib.Analysis.Complex.MeanValue

/-! A compactly supported, radial mean kernel in complex Euclidean space.
The mean-value property here uses only the ordinary one-variable circle
identity, integrated over all complex directions. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory CConvexGromov Real Set Metric
open scoped ContDiff Topology

namespace Flatness.Weighted
variable {n : ℕ} {R : ℝ}

def kernel (R : ℝ) (y : Cn n) : ℝ := expNegInvGlue (R^2 - ‖y‖^2)

lemma kernel_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (kernel (n := n) R) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma kernel_zero (hR : 0 < R) {y : Cn n} (hy : R ≤ ‖y‖) : kernel R y = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hR.le hy 2))

lemma kernel_cs (n : ℕ) (hR : 0 < R) : HasCompactSupport (kernel (n := n) R) :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun y hy =>
    kernel_zero hR (le_of_not_ge (by simpa [mem_closedBall] using hy))

lemma kernel_pos (n : ℕ) (hR : 0 < R) : 0 < ∫ y : Cn n, kernel R y := by
  have hcont := (kernel_smooth n R).continuous
  exact integral_pos_of_integrable_nonneg_nonzero hcont
    (hcont.integrable_of_hasCompactSupport (kernel_cs n hR))
    (fun _ => expNegInvGlue.nonneg _) (x := 0)
    (expNegInvGlue.pos_of_pos (by simp [sq_pos_of_pos hR])).ne'

def turn (n : ℕ) (a : ℂ) (ha : ‖a‖ = 1) : Cn n ≃ₗᵢ[ℝ] Cn n where
  toFun x := a • x
  invFun x := a⁻¹ • x
  map_add' := smul_add _
  map_smul' := fun c x => smul_comm a c x
  left_inv := inv_smul_smul₀ (norm_ne_zero_iff.mp (by simp [ha]))
  right_inv := smul_inv_smul₀ (norm_ne_zero_iff.mp (by simp [ha]))
  norm_map' := fun x => by simp [norm_smul,ha]

lemma integral_rotate (h : Cn n → ℂ) (x : Cn n) (R : ℝ) (a : ℂ) (ha : ‖a‖ = 1) :
    (∫ y : Cn n, kernel R y • h (x - a • y)) = ∫ y : Cn n, kernel R y • h (x - y) := by
  let e := turn n a ha
  refine Eq.trans ?_ (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y => kernel R y • h (x-y)))
  apply integral_congr_ae
  filter_upwards with y
  have hk : kernel R (e y) = kernel R y := by simp [kernel]
  rw [hk]
  rfl

lemma radial_mean {h : Cn n → ℂ} (hc : Continuous h)
    (x : Cn n) (hR : 0 < R) (hh : DifferentiableOn ℂ h (closedBall x R)) :
    (∫ y : Cn n, kernel R y • h (x - y)) = (∫ y : Cn n, kernel R y) • h x := by
  let f := fun (t : ℝ) (y : Cn n) => kernel R y • h (x - circleMap 0 1 t • y)
  let B := closedBall (0 : Cn n) R
  let I := Ioc (0:ℝ) (2*π)
  let J := Icc (0:ℝ) (2*π)
  have hts (y : Cn n) (hy : y ∉ B) : kernel R y = 0 :=
    kernel_zero hR (le_of_not_ge (by simpa [B,mem_closedBall] using hy))
  have hrot (t : ℝ) :
      (∫ y in B, f t y) = ∫ y : Cn n, kernel R y • h (x-y) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := f t) (s := B)
      (fun y hy => by simp [f,hts y hy])]
    exact integral_rotate h x R _ (by simp [norm_circleMap_zero])
  have hmean (y : Cn n) (hy : y ∈ B) :
      (∫ t in I, f t y) = (2*π) • kernel R y • h x := by
    let g (a : ℂ) := h (x - a • y)
    have hd : DifferentiableOn ℂ g (closedBall 0 |(1:ℝ)|) := by
      refine hh.comp (f := fun a : ℂ => x - a • y) (by fun_prop) ?_
      intro a ha
      have ha' : ‖a‖ ≤ 1 := by simpa [mem_closedBall] using ha
      have hy' : ‖y‖ ≤ R := by simpa [B,mem_closedBall] using hy
      simp only [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans hy'
    have hm : circleAverage g 0 1 = g 0 :=
      (hd.diffContOnCl_ball (Set.Subset.refl _)).circleAverage
    rw [circleAverage_def,intervalIntegral.integral_of_le (by positivity)] at hm
    have he : (∫ t in I, g (circleMap 0 1 t)) = (2*π) • g 0 := by
      rw [← hm, smul_inv_smul₀ (by positivity : (2:ℝ) * π ≠ 0)]
    change (∫ t in I, kernel R y • g (circleMap 0 1 t)) = _
    rw [integral_smul,he,smul_comm]
    simp [g]
  have hcont : Continuous (Function.uncurry f) :=
    ((kernel_smooth n R).continuous.comp continuous_snd).smul
      (hc.comp (continuous_const.sub
        (((continuous_circleMap _ _).comp continuous_fst).smul continuous_snd)))
  have hint : Integrable (Function.uncurry f) ((volume.restrict I).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall 0 R))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self (Set.Subset.refl B))
  have hswap := integral_integral_swap (f := f) hint
  have hI : volume.real I = 2*π := by
    rw [measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (by positivity)]
  rw [show (fun t => ∫ y in B, f t y) = _ from funext hrot, setIntegral_const,hI,
    setIntegral_congr_fun measurableSet_closedBall hmean,integral_smul,integral_smul_const,
    setIntegral_eq_integral_of_forall_compl_eq_zero hts] at hswap
  exact (smul_right_injective _ (by positivity : (2:ℝ) * π ≠ 0)) hswap

end Flatness.Weighted
