import Flatness.BinBounds
import Flatness.BinChart

/-! Comparisons of the actual integral with the series of masses of the bins. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Function
namespace Flatness.Local.BinData
variable {n k : ℕ} {x : Point n} {ψ v : Weight n} {r u w : ℝ}

lemma density_integrable_iff (hr : 0 < r) (s : Set (Point n))
    (hψ : LogForm ψ) (hv : LogForm v) :
    IntegrableOn (density (pair ψ v u w)) s volume ↔
    (∫⁻ y in chartPoint x r ⁻¹' s, integrand (x:=x) (ψ:=ψ) (v:=v) r u w y) < ⊤ := by
  rw [chart_integral x hr, IntegrableOn, Integrable, hasFiniteIntegral_iff_ofReal
    (f := fun y => density (pair ψ v u w) (chartPoint x r y)) (Eventually.of_forall fun y => (exp_pos _).le)]
  have hm : Measurable (density (pair ψ v u w)) :=
    (measurable_const.mul ((measurable_const.mul hψ.measurable).add
      (measurable_const.mul hv.measurable))).exp
  exact and_iff_right (hm.comp (continuous_chartPoint x r).measurable).aestronglyMeasurable

variable (D : BinData x ψ v k)

theorem parts_finite {ι : Type} [Countable ι] (hr : 0 < r)
    (s : Set (Point n)) (hψ : LogForm ψ) (hv : LogForm v)
    (hi : IntegrableOn (density (pair ψ v u w)) s volume)
    (f : ι → (Fin k → ℕ)) (hf : Function.Injective f)
    (hsub : ∀ i, binAt D.S r (f i) ⊆ chartPoint x r ⁻¹' s) :
    (∑' i, D.piece r u w (f i)) < ⊤ := by
  obtain ⟨M,hM,hle⟩ := D.comparison hr u w
  let g := integrand (x:=x) (ψ:=ψ) (v:=v) r u w
  have ht : (∫⁻ y in ⋃ i, binAt D.S r (f i), g y) < ⊤ :=
    (lintegral_mono_set (iUnion_subset hsub)).trans_lt
      ((density_integrable_iff hr s hψ hv).mp hi)
  rw [lintegral_iUnion (fun i => D.bin_meas r (f i))
    (fun _ _ hij => D.bin_disjoint hr (hf.ne hij))] at ht
  have hb := ENNReal.mul_lt_top hM ht
  rw [← ENNReal.tsum_mul_left] at hb
  exact (ENNReal.tsum_le_tsum fun i => (hle (f i)).1).trans_lt hb

theorem integral_of_parts (hr : 0 < r) (hψ : LogForm ψ) (hv : LogForm v)
    (h : (∑' i, D.piece r u w i) < ⊤) :
    IntegrableOn (density (pair ψ v u w)) (Metric.ball x r) volume := by
  obtain ⟨M,hM,hle⟩ := D.comparison hr u w
  rw [density_integrable_iff hr _ hψ hv,← D.bin_union hr,
    lintegral_iUnion (D.bin_meas _) (D.bin_disjoint hr)]
  have hb := ENNReal.mul_lt_top hM h
  rw [← ENNReal.tsum_mul_left] at hb
  exact (ENNReal.tsum_le_tsum fun i => (hle i).2).trans_lt hb

end Flatness.Local.BinData
