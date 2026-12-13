import Flatness.VolumeBoxesGeometry
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Fubini bounds on real semialgebraic fibers, retaining the interval
length as an independent parameter for the remaining coordinates. -/
noncomputable section
open Set MeasureTheory Real TS
open scoped ENNReal Classical
namespace Flatness.Local.VolumeBoxes
variable {ι : Type} {n : ℕ}

def domain (S : Set (ι ⊕ Fin n → ℝ)) (p : ι → ℝ) :=
  {x : Fin n → ℝ | Sum.elim p x ∈ S}

def intervalBase (S : Set (ι ⊕ Fin (n+1) → ℝ)) (p : ι → ℝ) (r : ℝ) :=
  domain (nextSet S) (prepend r p)

def line (S : Set (ι ⊕ Fin (n+1) → ℝ)) (p : ι → ℝ) (x : Fin n → ℝ) :=
  fiberSet (splitSet S) (Sum.elim p x)

lemma domain_measurable [Fintype ι] {S : Set (ι ⊕ Fin n → ℝ)}
    (hs : IsSemialgebraic S) (p : ι → ℝ) : MeasurableSet (domain S p) := by
  have hm : Measurable (fun x : Fin n → ℝ => Sum.elim p x) := by
    refine measurable_pi_lambda _ ?_
    rintro (j|j)
    · exact measurable_const
    · exact measurable_pi_apply j
  exact hs.measurableSet.preimage hm

lemma intervalBase_measurable [Fintype ι] {S : Set (ι ⊕ Fin (n+1) → ℝ)}
    (hs : IsSemialgebraic S) (p : ι → ℝ) (r : ℝ) : MeasurableSet (intervalBase S p r) :=
  domain_measurable (semialgebraic_nextSet hs) _

lemma split_integral {U : Set (Fin (n+1) → ℝ)} (hU : MeasurableSet U) :
    volume U = ∫⁻ x : Fin n → ℝ, volume {t : ℝ | Fin.cons t x ∈ U} := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he := MeasurePreserving.symm e
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
  have hm := hU.preimage e.symm.measurable
  rw [← he.measure_preimage hU.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  refine lintegral_congr fun x => ?_
  congr 1
  ext t
  change (Fin.insertNth (α := fun _ => ℝ) 0 t x) ∈ U ↔ _
  rw [Fin.insertNth_zero']
  rfl

lemma line_integral [Fintype ι] {S : Set (ι ⊕ Fin (n+1) → ℝ)}
    (hs : IsSemialgebraic S) (p : ι → ℝ) :
    volume (domain S p) = ∫⁻ x, volume (line S p x) := by
  rw [split_integral (domain_measurable hs p)]
  refine lintegral_congr fun x => ?_
  congr 1
  exact Set.ext fun _ => split_mem.symm

lemma interval_lower [Fintype ι] {S : Set (ι ⊕ Fin (n+1) → ℝ)}
    (hs : IsSemialgebraic S) (p : ι → ℝ) (r : ℝ) :
    ENNReal.ofReal r * volume (intervalBase S p r) ≤ volume (domain S p) := by
  have hm := intervalBase_measurable hs p r
  rw [line_integral hs p,← setLIntegral_const,← lintegral_indicator hm]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ intervalBase S p r
  · rw [indicator_of_mem hx]
    obtain ⟨_,a,ha⟩ := next_mem.mp hx
    exact le_trans (le_of_eq (by rw [Real.volume_Ioo,add_sub_cancel_left])) (measure_mono ha)
  · rw [indicator_of_notMem hx]
    exact bot_le

lemma interval_upper [Fintype ι] {S : Set (ι ⊕ Fin (n+1) → ℝ)}
    (hs : IsSemialgebraic S)
    (hb : ∀ p : ι → ℝ, ∀ x : Fin (n+1) → ℝ, Sum.elim p x ∈ S → ∀ i, |x i| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ι → ℝ,
      volume (domain S p) ≤ ENNReal.ofReal C * ∑' k : ℕ,
        ENNReal.ofReal (exp (-(k:ℝ))) * volume (intervalBase S p (exp (-(k:ℝ)))) := by
  obtain ⟨C,hC,bound⟩ := fiber_grid (splitSet S) (semialgebraic_splitSet hs)
  refine ⟨C,hC,fun p => ?_⟩
  let f (k : ℕ) := (intervalBase S p (exp (-(k:ℝ)))).indicator
    (fun _ => ENNReal.ofReal (exp (-(k:ℝ))))
  have hm (k : ℕ) : Measurable (f k) :=
    measurable_const.indicator (intervalBase_measurable hs p _)
  have hpoint (x : Fin n → ℝ) : volume (line S p x) ≤ ENNReal.ofReal C * ∑' k : ℕ, f k x := by
    have hsub : line S p x ⊆ Icc (-1) 1 := by
      intro t ht
      exact abs_le.mp (by simpa only [Fin.cons_zero] using hb _ _ (split_mem.mp ht) 0)
    apply (bound (Sum.elim p x) hsub).trans_eq
    congr 1
    apply tsum_congr
    intro k
    have hiff : x ∈ intervalBase S p (exp (-(k:ℝ))) ↔
        ∃ a, Ioo a (a + exp (-(k:ℝ))) ⊆ fiberSet (splitSet S) (Sum.elim p x) :=
      next_mem.trans (and_iff_right (exp_pos _))
    unfold f
    rw [indicator_apply]
    simp only [hiff]
  rw [line_integral hs p]
  refine (lintegral_mono hpoint).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum (fun k => (hm k).aemeasurable)]
  congr 1
  apply tsum_congr
  intro k
  unfold f
  rw [lintegral_indicator (intervalBase_measurable hs p _),setLIntegral_const]

end Flatness.Local.VolumeBoxes
