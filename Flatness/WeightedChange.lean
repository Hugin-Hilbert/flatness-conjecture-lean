import Flatness.Threshold
import CConvexGromov.Foundations.RealStructure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Transfer finiteness of lower integrals between the coordinate and
Euclidean realizations of complex n-space. A positive Haar normalization
factor has no effect on finiteness. -/
noncomputable section
open MeasureTheory CConvexGromov Filter
open scoped Topology
namespace Flatness.Weighted
open Flatness.Local
variable {n : ℕ}

lemma toLp_norm_sq (z : Point n) :
    ‖WithLp.toLp 2 z‖^2 = ∑ i, ‖z i‖^2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℂ) _

lemma norm_le_toLp (z : Point n) : ‖z‖ ≤ ‖WithLp.toLp 2 z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    PiLp.norm_apply_le (WithLp.toLp 2 z : Cn n) i

lemma toLp_finite (f : Cn n → ENNReal) (s : Set (Cn n)) :
    ((∫⁻ z in s, f z) < ⊤) ↔
      ((∫⁻ z in WithLp.toLp 2 ⁻¹' s, f (WithLp.toLp 2 z)) < ⊤) := by
  let e : Point n ≃L[ℂ] Cn n :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  have hm : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  haveI := e.isAddHaarMeasure_map volume
  change ((∫⁻ z in s, f z) < ⊤) ↔ ((∫⁻ z in e ⁻¹' s, f (e z)) < ⊤)
  rw [← hm.lintegral_map, ← hm.restrict_map]
  constructor
  · intro h
    rw [Measure.isAddLeftInvariant_eq_smul (volume.map e) (@MeasureSpace.volume (Cn n) inferInstance),Measure.restrict_smul,
      lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h
  · intro h
    rw [Measure.isAddLeftInvariant_eq_smul (@MeasureSpace.volume (Cn n) inferInstance) (volume.map e),Measure.restrict_smul,
      lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h

lemma toLp_locally (f : Cn n → ENNReal) (x : Point n) :
    (∃ V ∈ 𝓝 (WithLp.toLp 2 x), (∫⁻ z in V, f z) < ⊤) ↔
      (∃ V ∈ 𝓝 x, (∫⁻ z in V, f (WithLp.toLp 2 z)) < ⊤) := by
  let e : Point n ≃L[ℂ] Cn n :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  constructor
  · rintro ⟨V,hV,hi⟩
    exact ⟨e ⁻¹' V,e.continuous.continuousAt.preimage_mem_nhds hV,(toLp_finite f V).mp hi⟩
  · rintro ⟨V,hV,hi⟩
    refine ⟨e '' V,e.isOpenMap.image_mem_nhds hV,(toLp_finite f _).mpr ?_⟩
    change (∫⁻ z in e ⁻¹' (e '' V), f (WithLp.toLp 2 z)) < ⊤
    rwa [Set.preimage_image_eq _ e.injective]

end Flatness.Weighted
