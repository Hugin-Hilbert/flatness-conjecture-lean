import Flatness.Exterior
import Mathlib.Algebra.MvPolynomial.Funext

/-! A logarithmic upper envelope is bounded below almost everywhere on
compact subsets of the logarithmic radius space. A product of circles is
large enough to avoid the zero set of a single nonzero polynomial. -/
noncomputable section
open MeasureTheory Real Set Filter MvPolynomial
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {ψ : Weight n}

local instance lowerCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance lowerCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance lowerCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Exterior

def Away (u : Weight n) : Prop :=
  ∃ P : Poly n, P ≠ 0 ∧ ∀ z, eval z P ≠ 0 → ∃ c : ℝ, ∀ᶠ w in 𝓝 z, c ≤ u w

lemma away_const (a : ℝ) : Away (fun _ : Point n => a) :=
  ⟨1,one_ne_zero,fun _ _ => ⟨a,Eventually.of_forall fun _ => le_rfl⟩⟩

lemma away_log (P : Poly n) : Away (L P) := by
  by_cases hp : P = 0
  · subst P
    unfold L
    simp only [map_zero,norm_zero,log_zero]
    exact away_const 0
  refine ⟨P,hp,fun z hz => ⟨L P z - 1,?_⟩⟩
  have hc : ContinuousAt (L P) z :=
    (continuous_eval P).continuousAt.norm.log (norm_ne_zero_iff.mpr hz)
  exact (hc.eventually (lt_mem_nhds (sub_lt_self _ one_pos))).mono fun _ h => h.le

lemma away_linear {d : ℕ} (e : Point n →L[ℂ] Point d) (x : Point n) :
    Away (fun z => log ‖e (z-x)‖) := by
  by_cases hz : ∀ z, e (z-x) = 0
  · simp only [hz,norm_zero,log_zero]
    exact away_const 0
  obtain ⟨z,hz⟩ := not_forall.mp hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  let P : Poly n := ∑ j, C (e (Pi.single j 1) i) * (X j - C (x j))
  have he (w : Point n) : eval w P = e (w-x) i := by
    have hv : w-x = ∑ j, (w j - x j) • (Pi.single j 1 : Point n) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv,map_sum e,Finset.sum_apply]
    simp only [P,map_sum,map_mul,eval_C,map_sub,eval_X,map_smul,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hp : P ≠ 0 := by
    intro h
    apply hi
    rw [← he,h,map_zero]
    rfl
  refine ⟨P,hp,fun w hw => ?_⟩
  have hne : e (w-x) ≠ 0 := by
    intro h
    rw [he,h,Pi.zero_apply] at hw
    exact hw rfl
  have hc : ContinuousAt (fun v => log ‖e (v-x)‖) w :=
    (e.continuous.comp (continuous_id.sub continuous_const)).continuousAt.norm.log
      (norm_ne_zero_iff.mpr hne)
  refine ⟨log ‖e (w-x)‖ - 1,?_⟩
  exact (hc.eventually (lt_mem_nhds (sub_lt_self _ one_pos))).mono fun _ h => h.le

lemma away_form (h : LogForm ψ) : Away ψ := by
  induction h with
  | zero => exact away_const 0
  | log f => exact away_log f
  | radius x => exact away_linear (ContinuousLinearMap.id ℂ _) x
  | @linear d k e x =>
    exact away_linear ((ContinuousLinearMap.fst ℂ (Point d) (Point k)).comp e.toContinuousLinearMap) x
  | tuple S h =>
    obtain ⟨P,hp,hP⟩ := away_log h.choose
    refine ⟨P,hp,fun z hz => ?_⟩
    obtain ⟨c,hc⟩ := hP z hz
    exact ⟨c,hc.mono fun w hw => hw.trans (block_le h h.choose_spec w)⟩
  | add hu hv ih jh =>
    obtain ⟨P,hp,hP⟩ := ih
    obtain ⟨Q,hq,hQ⟩ := jh
    refine ⟨P*Q,mul_ne_zero hp hq,fun z hz => ?_⟩
    rw [map_mul] at hz
    obtain ⟨a,ha⟩ := hP z (left_ne_zero_of_mul hz)
    obtain ⟨b,hb⟩ := hQ z (right_ne_zero_of_mul hz)
    exact ⟨a+b,(ha.and hb).mono fun _ hw => add_le_add hw.1 hw.2⟩
  | @scale u hu s hs ih =>
    obtain ⟨P,hp,hP⟩ := ih
    refine ⟨P,hp,fun z hz => ?_⟩
    obtain ⟨a,ha⟩ := hP z hz
    exact ⟨s*a,ha.mono fun _ h => mul_le_mul_of_nonneg_left h hs⟩

lemma polar_avoids (y : V n) {P : Poly n} (hp : P ≠ 0) :
    ∃ t : UnitAddTorus (Fin n), eval (polarPoint y t) P ≠ 0 := by
  let v (i : Fin n) (t : UnitAddCircle) :=
    Complex.exp (y i : ℂ) * (AddCircle.toCircle t : ℂ)
  have hv (i : Fin n) : (range (v i)).Infinite := by
    letI : Infinite (Icc (0:ℝ) π) := Set.Icc.infinite pi_pos
    letI : Infinite UnitAddCircle := Infinite.of_injective
      (fun t : Icc (0:ℝ) π => (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp t))
      ((AddCircle.homeomorphCircle one_ne_zero).symm.injective.comp
        (Circle.exp_injOn_Icc (a := 0) (b := π) (by linarith [pi_pos])).injective)
    refine Set.infinite_range_of_injective (f := v i) fun a b hab => ?_
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hab))
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set (fun i => range (v i)) hv
  intro z hz
  choose t ht using Set.mem_univ_pi.mp hz
  have he : polarPoint y t = z := funext ht
  rw [map_zero,← he]
  exact h t

lemma lower (h : LogForm ψ) {U : V n → ℝ} (hu : UpperLog ψ U) : Lower U := by
  obtain ⟨P,hp,hP⟩ := away_form h
  obtain ⟨C,hC⟩ := hu
  intro s hs
  let Q := fun W : Set (V n) => ∃ c : ℝ, ∀ᵐ y ∂volume, y ∈ W → c ≤ U y
  refine hs.induction_on (p := Q) ⟨0,Eventually.of_forall fun _ hx => hx.elim⟩ ?_ ?_ ?_
  · rintro A B hAB ⟨c,hc⟩
    exact ⟨c,hc.mono fun _ h hy => h (hAB hy)⟩
  · rintro A B ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨min a b,?_⟩
    filter_upwards [ha,hb] with y hy hz
    exact fun h => h.elim (fun h' => min_le_of_left_le (hy h'))
      (fun h' => min_le_of_right_le (hz h'))
  · intro y _
    obtain ⟨t,ht⟩ := polar_avoids y hp
    obtain ⟨c,hc⟩ := hP _ ht
    have hcont : Continuous (fun p : V n × UnitAddTorus (Fin n) => polarPoint p.1 p.2) := by
      apply continuous_pi
      intro i
      unfold polarPoint
      exact (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst))).mul
        (continuous_subtype_val.comp
          (AddCircle.continuous_toCircle.comp ((continuous_apply i).comp continuous_snd)))
    have hpairs : ∀ᶠ p : V n × UnitAddTorus (Fin n) in 𝓝 (y,t),
        c ≤ ψ (polarPoint p.1 p.2) :=
      (hcont.continuousAt (x := (y,t))).eventually (p := fun z => c ≤ ψ z) hc
    rw [nhds_prod_eq] at hpairs
    obtain ⟨f,hf,g,hg,he⟩ := eventually_prod_iff.mp hpairs
    refine ⟨{u | f u},mem_nhdsWithin_of_mem_nhds hf,c-C,?_⟩
    filter_upwards [polar_ae hC] with u hu
    intro hfu
    obtain ⟨v,hgv,hv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (Measure.measure_pos_of_mem_nhds (volume : Measure (UnitAddTorus (Fin n)))
        (show {v | g v} ∈ 𝓝 t from hg)).ne' (ae_restrict_of_ae hu)
    have hle : c ≤ C + U (logModuli (polarPoint u v)) :=
      (he hfu hgv).trans (hv (polarPoint_onTorus u v))
    rw [logModuli_polarPoint] at hle
    linarith

end Exterior

theorem ExteriorEstimate.extension (h : ExteriorEstimate n) : ExtensionEstimate n := by
  intro x ψ hx hψ hi U hu b ε he he'
  obtain ⟨H,hol,hne,R,_,hR,hf⟩ := h hx hψ hi b ε he he'
  exact Exterior.to_angles hx hψ hol hne hR b he hf hu (Exterior.lower hψ hu)

end Flatness.Local
