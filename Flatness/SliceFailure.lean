import Flatness.SliceChart

/-! The singularity along the central slice forces interpolation at the
distinguished point. The one-dimensional radial exponent is critical. -/
noncomputable section
open MeasureTheory Real Set Filter Metric CConvexGromov
open scoped Topology
namespace Flatness.Local.SliceChart
variable {n N : ℕ} {a : ℝ} {ψ u v : Weight n}

local instance : (volume : Measure (Point n × ℂ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Point n)) (volume : Measure ℂ)

lemma singular_nonintegrable {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun t : ℂ => exp (-2*log ‖t-1‖)) (ball 1 r) := by
  intro hh
  have hc : IntegrableAtFilter (fun t : ℂ => exp (-2*log ‖t-1‖)) (𝓝 1) volume :=
    ⟨_,ball_mem_nhds _ hr,hh⟩
  have he : MeasurableEmbedding (fun z : ℂ => 1+z) :=
    (MeasurableEquiv.addLeft 1).measurableEmbedding
  have hm : Filter.map (fun z : ℂ => 1+z) (𝓝 0) = 𝓝 1 := by simp
  have hi : IntegrableAtFilter (fun t : ℂ => exp (-2*log ‖t‖)) (𝓝 0) volume := by
    rw [← hm,← (measurePreserving_add_left volume (1:ℂ)).map_eq] at hc
    have hh' := he.integrableAtFilter_map_iff.mp hc
    simpa [Function.comp_def] using hh'
  obtain ⟨U,hU,hint⟩ := hi
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hp := (integrableOn_fun_norm_addHaar volume (f := fun t => exp (-2*log t))).mp
    (hint.mono_set hsub)
  rw [Complex.finrank_real_complex] at hp
  have hi' : IntegrableOn (fun t : ℝ => t ^ ((1:ℝ)+(-2:ℝ))) (Ioo 0 s) := by
    refine hp.congr_fun ?_ measurableSet_Ioo
    intro t ht
    dsimp only
    rw [rpow_add ht.1,rpow_one,rpow_def_of_pos ht.1,mul_comm (log t)]
    simp
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff hs).mp hi'
  linarith

lemma measurable_singularLog (N : ℕ) (a : ℝ) (hψ : Measurable ψ) (hu : Measurable u)
    (hv : Measurable v) : Measurable (singularLog N a ψ u v) := by
  unfold singularLog baseLog
  refine Measurable.add (measurable_const.mul (Measurable.add ?_ (Measurable.sup ?_ ?_))) ?_
  · exact measurable_const.mul (hψ.comp measurable_fst)
  · exact (measurable_const.mul (hu.comp measurable_fst)).add
      (measurable_const.mul measurable_snd.norm.log)
  · exact measurable_const.mul (hv.comp measurable_fst)
  · exact measurable_const.mul (measurable_snd.sub measurable_const).norm.log

lemma singular_slice {z : Point n} {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun t => exp (-singularLog N a ψ u v (z,t))) (ball 1 r) := by
  intro h
  let M := a*ψ z + max (a*u z + N * log (r+1)) (a*v z)
  apply singular_nonintegrable hr
  refine (h.const_mul (exp (2*M))).mono' (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
  have htn : ‖t‖ ≤ r+1 := by
    have h' := norm_sub_norm_le t (1:ℂ)
    rw [norm_one] at h'
    rw [mem_ball,dist_eq_norm] at ht
    linarith
  have hlog : log ‖t‖ ≤ log (r+1) := by
    rcases (norm_nonneg t).eq_or_lt with h0|h0
    · rw [← h0,log_zero]
      exact log_nonneg (by linarith)
    · exact log_le_log h0 htn
  have hM : baseLog N a ψ u v (z,t) ≤ M :=
    add_le_add le_rfl (max_le_max (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))) le_rfl)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add,exp_le_exp,singularLog]
  dsimp only
  linarith

theorem singular_failure {φ : Cn (n+1) → EReal} (hφ : Represents φ N a ψ u v)
    (hψ : Measurable ψ) (hu : Measurable u) (hv : Measurable v) (x : Point n) :
    ∀ S ∈ 𝓝 (pack n (x,1)), (∫⁻ z in S, EReal.exp (-φ z)) = ⊤ := by
  intro S hS
  by_contra he
  have hh := finite_preimage (pack n) (S := S) (g := fun z => EReal.exp (-φ z))
    (lt_top_iff_ne_top.mpr he)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((pack n).continuous.continuousAt.preimage_mem_nhds hS)
  have hsub : ball x r ×ˢ ball (1:ℂ) r ⊆ pack n ⁻¹' S := by
    intro p hp
    apply hs
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (mem_ball.mp hp.1) (mem_ball.mp hp.2)
  let f (p : Point n × ℂ) := exp (-singularLog N a ψ u v p)
  have hf : Measurable f := (measurable_singularLog N a hψ hu hv).neg.exp
  have hfint : IntegrableOn f (ball x r ×ˢ ball (1:ℂ) r) := by
    refine ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ => (exp_pos _).le)).mpr ?_⟩
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ((lintegral_mono_set hsub).trans_lt hh)
    filter_upwards [ae_restrict_of_ae hφ] with p hp
    rw [hp,← EReal.coe_neg,EReal.exp_coe]
  have hp : 0 < volume (ball x r) := isOpen_ball.measure_pos volume ⟨x,mem_ball_self hr⟩
  haveI : (ae (volume.restrict (ball x r))).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hp.ne')
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hfint
  obtain ⟨z,hz⟩ := hfint.prod_right_ae.exists
  exact singular_slice (z := z) (N := N) (a := a) (ψ := ψ) (u := u) (v := v) hr hz

end Flatness.Local.SliceChart
