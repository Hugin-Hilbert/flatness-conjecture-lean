import Mathlib.Analysis.Complex.JensenFormula

/-! Jensen's formula on the unit disc gives the submean inequality
for a logarithm truncated from below. The rescaling allows using the
total real logarithm also on the zero set of the function. -/
noncomputable section
open MeasureTheory Metric Set Real MeromorphicOn
namespace Flatness.Local

lemma psh_jensen {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) :
    log ‖f 0‖ ≤ circleAverage (fun z => log ‖f z‖) 0 1 := by
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 |(1:ℝ)|) :=
    hf.differentiableOn.analyticOnNhd isOpen_univ |>.mono (subset_univ _)
  rw [hfa.circleAverage_log_norm one_ne_zero h0]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall (0:ℂ) |(1:ℝ)|
  · refine mul_nonneg (mod_cast hfa.divisor_nonneg u) ?_
    rw [one_mul, log_inv]
    apply neg_nonneg.mpr
    exact log_nonpos (norm_nonneg _) (by simpa [mem_closedBall,dist_eq_norm'] using hu)
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]

def pshClip (m : ℕ) (v : ℂ) := log (max ‖v‖ (exp (-(m:ℝ))))

lemma pshClip_cont (m : ℕ) : Continuous (pshClip m) :=
  (continuous_norm.max continuous_const).log (fun _ =>
    (lt_of_lt_of_le (exp_pos _) (le_max_right _ _)).ne')

lemma pshClip_anti (v : ℂ) : Antitone fun m => pshClip m v := by
  intro i j hij
  exact log_le_log (lt_of_lt_of_le (exp_pos _) (le_max_right _ _))
    (max_le_max le_rfl (exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hij))))

lemma pshClip_eventual {v : ℂ} (hv : v ≠ 0) :
    ∀ᶠ m : ℕ in Filter.atTop, pshClip m v = log ‖v‖ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (-log ‖v‖)
  filter_upwards [Filter.eventually_ge_atTop k] with m hm
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast hm
  have h : exp (-(m:ℝ)) ≤ ‖v‖ := (le_log_iff_exp_le (norm_pos_iff.mpr hv)).mp (by linarith)
  exact congrArg log (max_eq_left h)

theorem pshClip_submean (m : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    pshClip m (f 0) ≤ circleAverage (fun z => pshClip m (f z)) 0 1 := by
  have hcont : Continuous (fun z => pshClip m (f z)) := (pshClip_cont m).comp hf.continuous
  have hi : CircleIntegrable (fun z => pshClip m (f z)) 0 1 := hcont.continuousOn.circleIntegrable'
  have hlow (z : ℂ) : -(m:ℝ) ≤ pshClip m (f z) :=
    (log_exp _).symm.le.trans (log_le_log (exp_pos _) (le_max_right _ _))
  rcases le_total ‖f 0‖ (exp (-(m:ℝ))) with h | h
  · have h0 : pshClip m (f 0) = -(m:ℝ) := by rw [pshClip,max_eq_right h,log_exp]
    rw [h0]
    exact (circleAverage_const (-(m:ℝ)) 0 1).symm.le.trans
      (circleAverage_mono (circleIntegrable_const _ _ _) hi (fun z _ => hlow z))
  have h0 := (exp_pos _).trans_le h
  let g : ℂ → ℂ := fun z => (exp m:ℂ) * f z
  have hg : Differentiable ℂ g := (differentiable_const _).mul hf
  have hg0 : g 0 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')
    (norm_pos_iff.mp h0)
  have hscale (z : ℂ) (hz : f z ≠ 0) : log ‖g z‖ = m + log ‖f z‖ := by
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
      log_mul (exp_pos _).ne' (norm_ne_zero_iff.mpr hz), log_exp]
  have hgint : CircleIntegrable (fun z => log ‖g z‖) 0 1 :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ |>.mono
      (subset_univ (sphere 0 |(1:ℝ)|))).meromorphicOn.circleIntegrable_log_norm
  have hle (z : ℂ) : log ‖g z‖ ≤ m + pshClip m (f z) := by
    by_cases hz : f z = 0
    · have he : g z = 0 := by simp [g,hz]
      rw [he,norm_zero,log_zero]
      linarith [hlow z]
    rw [hscale z hz]
    exact add_le_add le_rfl (log_le_log (norm_pos_iff.mpr hz) (le_max_left _ _))
  have hj := (psh_jensen hg hg0).trans
    (circleAverage_mono hgint ((circleIntegrable_const (m:ℝ) 0 1).add hi) (fun z _ => hle z))
  rw [hscale 0 (norm_pos_iff.mp h0),circleAverage_add (circleIntegrable_const _ _ _) hi,
    circleAverage_const] at hj
  rw [pshClip,max_eq_left h]
  exact le_of_add_le_add_left hj

end Flatness.Local
