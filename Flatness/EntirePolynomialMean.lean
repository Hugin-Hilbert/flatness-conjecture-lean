import Flatness.Threshold
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Growth estimates on complex coordinate space by averaging complex lines.
Scalar rotations preserve the unit ball for the supremum norm. -/
noncomputable section
open MeasureTheory Set Real Metric
namespace Flatness.Local
variable {n : ℕ}

private lemma rotate_ball (g : Point n → ℂ) {a : ℂ} (ha : ‖a‖ = 1) :
    (∫ w in closedBall (0 : Point n) 1, g (a • w)) =
      ∫ w in closedBall (0 : Point n) 1, g w := by
  let u : Circle := ⟨a,mem_sphere_zero_iff_norm.mpr ha⟩
  have hm : MeasurePreserving (fun w : Point n => a • w) volume volume :=
    volume_preserving_pi (α' := fun _ : Fin n => ℂ) (β' := fun _ => ℂ)
      (f := fun _ => rotation u) (fun _ => (rotation u).measurePreserving)
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  let e := (LinearEquiv.smulOfNeZero ℂ (Point n) a hn).toContinuousLinearEquiv
  have he : MeasurableEmbedding (fun w : Point n => a • w) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre : (fun w : Point n => a • w) ⁻¹' closedBall 0 1 = closedBall 0 1 := by
    ext w
    simp [norm_smul,ha]
  simpa only [hpre] using hm.setIntegral_preimage_emb he g (closedBall 0 1)

/-- Mean value property for a complex entire function in the unit polydisc. -/
theorem entire_ball_mean {H : Point n → ℂ} (hH : Differentiable ℂ H) (z : Point n) :
    (∫ w in closedBall (0 : Point n) 1, H (z+w)) =
      (volume.real (closedBall (0 : Point n) 1)) • H z := by
  let B := closedBall (0 : Point n) 1
  let I := Ioc 0 (2 * π)
  let g (w : Point n) (t : ℝ) := H (z + circleMap 0 1 t • w)
  have hl (w : Point n) : (∫ t in I, g w t) = (2*π) • H z := by
    have hd : Differentiable ℂ (fun a : ℂ => H (z + a • w)) :=
      hH.comp (differentiable_const _ |>.add (differentiable_id.smul_const w))
    have hh := (hd.diffContOnCl (s := ball (0:ℂ) |(1:ℝ)|)).circleAverage (R := 1)
    rw [circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,
      zero_smul, add_zero] at hh
    have hsm := congrArg (fun v : ℂ => (2*π) • v) hh
    simpa only [smul_inv_smul₀ two_pi_pos.ne'] using hsm
  have hr (t : ℝ) : (∫ w in B, g w t) = ∫ w in B, H (z+w) :=
    rotate_ball (fun w => H (z+w)) (a := circleMap 0 1 t) (by simp)
  have hg : Integrable (Function.uncurry g)
      ((volume.restrict B).prod (volume.restrict I)) := by
    have hcont : Continuous (Function.uncurry g) :=
      hH.continuous.comp (continuous_const.add
        (((continuous_circleMap _ _).comp continuous_snd).smul continuous_fst))
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
        (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hi : volume.real I = 2*π := by
    simp only [I,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal two_pi_pos.le]
  have h := integral_integral_swap hg
  simp only [hl,hr,setIntegral_const,hi] at h
  have h' := congrArg (fun v : ℂ => (2*π)⁻¹ • v) h.symm
  rwa [smul_comm (volume.real B),inv_smul_smul₀ two_pi_pos.ne',
    inv_smul_smul₀ two_pi_pos.ne'] at h'

/-- Integrability against a reciprocal polynomial controls pointwise growth.
Apply the ball identity to H² so that the norm inside the integral is ‖H‖². -/
theorem entire_integrable_growth {N : ℕ} {H : Point n → ℂ} (hH : Differentiable ℂ H)
    (hi : Integrable (fun z => ‖H z‖^2 / (1+‖z‖)^N) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖H z‖ ≤ C * (1+‖z‖)^N := by
  let B := closedBall (0 : Point n) 1
  let g := fun z => ‖H z‖^2 / (1+‖z‖)^N
  have hg (z) : 0 ≤ g z := by unfold g; positivity
  have hb : 0 < volume.real B :=
    ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume
      (closedBall_mem_nhds (0 : Point n) one_pos)).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  let M := ∫ z, g z
  have hm : 0 ≤ M := integral_nonneg hg
  let C := 2^N * M / volume.real B
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨1+C,by positivity,fun z => ?_⟩
  let T := (2*(1+‖z‖))^N
  have ht : 0 ≤ T := by unfold T; positivity
  have hi' : Integrable (fun w => g (z+w)) volume :=
    (measurePreserving_add_left volume z).integrable_comp_of_integrable hi
  have hleft : volume.real B * ‖H z‖^2 ≤ ∫ w in B, ‖H (z+w)‖^2 := by
    have h := norm_integral_le_integral_norm (μ := volume.restrict B)
      (fun w => H (z+w)^2)
    rw [entire_ball_mean (H := fun y => H y ^ 2) (hH.pow 2) z,norm_smul,
      Real.norm_eq_abs,abs_of_pos hb] at h
    simpa only [norm_pow] using h
  have hiB : IntegrableOn (fun w => ‖H (z+w)‖^2) B :=
    (((hH.continuous.comp (continuous_const.add continuous_id)).norm.pow 2).continuousOn
      |>.integrableOn_compact (isCompact_closedBall _ _))
  have hmid : (∫ w in B, ‖H (z+w)‖^2) ≤ ∫ w in B, T * g (z+w) := by
    refine setIntegral_mono_on hiB (hi'.const_mul T).integrableOn measurableSet_closedBall ?_
    intro w hw
    have hw' : ‖w‖ ≤ 1 := by simpa [B] using hw
    have hs : 1+‖z+w‖ ≤ 2*(1+‖z‖) := by linarith [norm_add_le z w,norm_nonneg z]
    have hbound : (1+‖z+w‖)^N ≤ T := pow_le_pow_left₀ (by positivity) hs _
    calc
      ‖H (z+w)‖^2 = (1+‖z+w‖)^N * g (z+w) := by
        unfold g
        rw [mul_div_cancel₀ _ (by positivity : (1+‖z+w‖)^N ≠ 0)]
      _ ≤ T * g (z+w) := mul_le_mul_of_nonneg_right hbound (hg _)
  have hright : (∫ w in B, T * g (z+w)) ≤ T * M := by
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ ht
    refine (setIntegral_le_integral hi' (Filter.Eventually.of_forall fun w => hg _)).trans_eq ?_
    exact (measurePreserving_add_left volume z).integral_comp
      (MeasurableEquiv.addLeft z).measurableEmbedding g
  have hsq : ‖H z‖^2 ≤ C*(1+‖z‖)^N := by
    unfold C
    rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm]
    refine (hleft.trans (hmid.trans hright)).trans_eq ?_
    unfold T
    rw [mul_pow]
    ring
  rw [add_mul,one_mul]
  nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 1+‖z‖ by simp) (n := N),
    sq_nonneg (‖H z‖-1)]

end Flatness.Local
