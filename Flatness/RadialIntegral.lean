import Flatness.Move
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The elementary radial integral in Proposition 5. Change variables to
the d independent complex coordinates and integrate out their complement.
The radial density in those coordinates has real dimension 2d. -/
noncomputable section
open Filter MeasureTheory Real Set Metric
open scoped Topology
namespace Flatness.Local
variable {n d k : ℕ}

lemma shift_integrable {f : Point n → ℝ} {x : Point n}
    (h : IntegrableAtFilter f (𝓝 x) volume) :
    IntegrableAtFilter (fun z => f (x+z)) (𝓝 0) volume := by
  have he : MeasurableEmbedding (fun z => x+z) :=
    (MeasurableEquiv.addLeft x).measurableEmbedding
  have hm : Filter.map (fun z => x+z) (𝓝 0) = 𝓝 x := by
    simp
  apply he.integrableAtFilter_map_iff.mp
  rwa [hm,(measurePreserving_add_left volume x).map_eq]

lemma chart_integrable {f : Point n → ℝ}
    (e : (Point d × Point k) ≃L[ℂ] Point n)
    (h : IntegrableAtFilter f (𝓝 0) volume) :
    IntegrableAtFilter (fun z => f (e z)) (𝓝 0) volume := by
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hm : Filter.map e (𝓝 0) = 𝓝 0 := by
    simpa using e.toHomeomorph.map_nhds_eq 0
  apply he.integrableAtFilter_map_iff.mp
  haveI : (volume : Measure (Point d × Point k)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Point d)) (volume : Measure (Point k))
  haveI := e.isAddHaarMeasure_map volume
  rw [hm,Measure.isAddLeftInvariant_eq_smul (volume.map e) volume]
  obtain ⟨s,hs,hint⟩ := h
  refine ⟨s,hs,?_⟩
  rw [IntegrableOn,Measure.restrict_smul]
  exact Integrable.smul_measure_nnreal hint

lemma integral_fst {f : Point d → ℝ}
    (h : IntegrableAtFilter (fun z : Point d × Point k => f z.1) (𝓝 0) volume) :
    IntegrableAtFilter f (𝓝 0) volume := by
  obtain ⟨U,hU,hi⟩ := h
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  let S := ball (0 : Point d) r
  let T := ball (0 : Point k) r
  have hst : S ×ˢ T ⊆ U := by
    intro z hz
    exact hsub (mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt hz.1 hz.2))
  have ht : 0 < volume T := isOpen_ball.measure_pos volume ⟨0,mem_ball_self hr⟩
  haveI : (ae (volume.restrict T)).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp ht.ne')
  have h' : Integrable (fun z : Point d × Point k => f z.1)
      ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact hi.mono_set hst
  obtain ⟨_,ha⟩ := h'.prod_left_ae.exists
  exact ⟨S,ball_mem_nhds _ hr,ha⟩

lemma radial_integral_limit (hd : 0 < d) {c : ℝ}
    (h : IntegrableAtFilter (fun z : Point d => exp (c * log ‖z‖)) (𝓝 0) volume) :
    -(2:ℝ)*d < c := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨U,hU,hint⟩ := h
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hi := (integrableOn_fun_norm_addHaar volume (f := fun t => exp (c*log t))).mp
    (hint.mono_set hsub)
  have hdim : Module.finrank ℝ (Point d) = 2*d := by
    rw [finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin]
  rw [hdim] at hi
  have hi' : IntegrableOn (fun t : ℝ => t ^ (((2*d-1:ℕ):ℝ)+c)) (Ioo 0 r) := by
    refine hi.congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp only [smul_eq_mul,rpow_add ht.1,rpow_natCast]
    rw [rpow_def_of_pos ht.1, mul_comm c]
  have hh := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp hi'
  rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_one] at hh
  norm_num at hh
  linarith

def linearLog (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (y : Point n) :=
  log ‖(e (y-x)).1‖

theorem linear_log_cap {x : Point n} (hd : 0 < d)
    (e : Point n ≃L[ℂ] (Point d × Point k)) {t : ℝ}
    (h : ClosedTest x (fun z => t * linearLog e x z)) : t ≤ d := by
  by_contra! hbad
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ht := hd'.trans hbad
  obtain ⟨a,ha,ha'⟩ := exists_between ((div_lt_one ht).mpr hbad)
  have ha0 := (div_pos hd' ht).trans ha
  have hm : Measurable (fun z => t * linearLog e x z) :=
    measurable_const.mul (Real.measurable_log.comp
      ((e.continuous.comp (continuous_id.sub continuous_const)).fst.norm.measurable))
  have hi := (closedTest_iff hm).mp h a ha0 ha'
  have he := chart_integrable e.symm (shift_integrable hi)
  simp only [linearLog,add_sub_cancel_left,ContinuousLinearEquiv.apply_symm_apply,
    ← mul_assoc] at he
  have hh := radial_integral_limit hd (integral_fst he)
  linarith [(div_lt_iff₀ ht).mp ha]

end Flatness.Local
