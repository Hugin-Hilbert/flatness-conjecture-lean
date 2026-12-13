import Flatness.ParametricSlices
import Flatness.WeightedFactor
import Flatness.RadialIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The extra complex variable is placed first in the Euclidean space
used by the weighted estimate and second in the product for Tonelli. -/
noncomputable section
open MeasureTheory Real Set Filter Metric CConvexGromov
open scoped Topology ContDiff
namespace Flatness.Local.SliceChart

section CoordinateChange
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F]
    [MeasureSpace E] [MeasureSpace F] [BorelSpace E] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [Measure.IsAddHaarMeasure (volume : Measure F)] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ E] in
lemma finite_preimage (e : E ≃L[ℂ] F) {S : Set F} {g : F → ENNReal}
    (hg : (∫⁻ z in S, g z) < ⊤) :
    (∫⁻ z in e ⁻¹' S, g (e z)) < ⊤ := by
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  haveI := e.isAddHaarMeasure_map volume
  rw [← he.lintegral_map,← he.restrict_map,
    Measure.isAddLeftInvariant_eq_smul (volume.map e) volume,
    Measure.restrict_smul,lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hg

omit [FiniteDimensional ℂ F] in
lemma finite_of_preimage (e : E ≃L[ℂ] F) {S : Set F} {g : F → ENNReal}
    (hg : (∫⁻ z in e ⁻¹' S, g (e z)) < ⊤) :
    (∫⁻ z in S, g z) < ⊤ := by
  simpa [Set.preimage_preimage] using
    (finite_preimage e.symm (S := e ⁻¹' S) (g := fun z => g (e z)) hg)

omit [FiniteDimensional ℂ E] in
lemma ae_preimage (e : E ≃L[ℂ] F) {P : F → Prop}
    (h : ∀ᵐ z ∂volume, P z) : ∀ᵐ z ∂volume, P (e z) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  haveI := e.isAddHaarMeasure_map volume
  apply he.ae_map_iff.mp
  rw [Measure.isAddLeftInvariant_eq_smul (volume.map e) volume]
  exact Measure.ae_smul_measure h _

end CoordinateChange

variable {n : ℕ}

local instance : (volume : Measure (Point n × ℂ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Point n)) (volume : Measure ℂ)

def consLinear (n : ℕ) : (Point n × ℂ) ≃L[ℂ] Point (n+1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => Fin.cons p.2 p.1
    invFun := fun z => (fun i => z i.succ,z 0)
    map_add' := by
      intro p q
      funext i
      cases i using Fin.cases <;> simp
    map_smul' := by
      intro a p
      funext i
      cases i using Fin.cases <;> simp
    left_inv := by
      rintro ⟨p,w⟩
      simp
    right_inv := fun p => Fin.cons_self_tail p
  }

def euclid (n : ℕ) : Point n ≃L[ℂ] Cn n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm

def pack (n : ℕ) : (Point n × ℂ) ≃L[ℂ] Cn (n+1) := (consLinear n).trans (euclid (n+1))

lemma pack_zero (p : Point n × ℂ) : pack n p 0 = p.2 := by rfl

lemma pack_succ (p : Point n × ℂ) (i : Fin n) : pack n p i.succ = p.1 i :=
  by rfl

def base (x : Point n) (r : ℝ) := euclid n ⁻¹' ball (euclid n x) r

def sliceCylinder (U : Set (Point n)) := pack n '' (U ×ˢ (univ : Set ℂ))

lemma cylinder_preimage (U : Set (Point n)) :
    pack n ⁻¹' sliceCylinder U = U ×ˢ (univ : Set ℂ) :=
  Set.preimage_image_eq _ (pack n).injective

lemma cylinder_mem {U : Set (Point n)} {p : Point n × ℂ} :
    pack n p ∈ sliceCylinder U ↔ p.1 ∈ U := by
  change p ∈ pack n ⁻¹' sliceCylinder U ↔ p.1 ∈ U
  rw [cylinder_preimage]
  simp

lemma cylinder_open {U : Set (Point n)} (ho : IsOpen U) : IsOpen (sliceCylinder U) :=
  (pack n).isOpenMap _ (ho.prod isOpen_univ)

lemma base_open (x : Point n) (r : ℝ) : IsOpen (base x r) :=
  isOpen_ball.preimage (euclid n).continuous

lemma base_self (x : Point n) {r : ℝ} (hr : 0 < r) : x ∈ base x r := mem_ball_self hr

lemma base_of_nhds {x : Point n} {S : Set (Point n)} (hS : S ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ base x r ⊆ S ∧ base x r ⊆ ball 0 (‖x‖+1) := by
  have ht : S ∩ ball 0 (‖x‖+1) ∈ 𝓝 x :=
    inter_mem hS (isOpen_ball.mem_nhds (by rw [mem_ball,dist_zero_right]; linarith))
  have hu : (euclid n) '' (S ∩ ball 0 (‖x‖+1)) ∈ 𝓝 (euclid n x) :=
    (euclid n).isOpenMap.image_mem_nhds ht
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hu
  have hsub' : base x r ⊆ S ∩ ball 0 (‖x‖+1) :=
    (Set.preimage_mono (f := euclid n) hsub).trans (Set.preimage_image_eq _ (euclid n).injective).le
  exact ⟨r,hr,hsub'.trans inter_subset_left,hsub'.trans inter_subset_right⟩

def baseLog (N : ℕ) (a : ℝ) (ψ u v : Weight n) (p : Point n × ℂ) :=
  a*ψ p.1 + max (a*u p.1 + N*log ‖p.2‖) (a*v p.1)

def singularLog (N : ℕ) (a : ℝ) (ψ u v : Weight n) (p : Point n × ℂ) :=
  2*baseLog N a ψ u v p + 2*log ‖p.2-1‖

def Represents (φ : Cn (n+1) → EReal) (N : ℕ) (a : ℝ) (ψ u v : Weight n) : Prop :=
  ∀ᵐ p : Point n × ℂ ∂volume, φ (pack n p) = (singularLog N a ψ u v p : EReal)

lemma represents_of_coordinates {φ : Cn (n+1) → EReal} {N : ℕ} {a : ℝ} {ψ u v : Weight n}
    (h : ∀ᵐ y : Point (n+1) ∂volume, φ (WithLp.toLp 2 y) =
      ((2*(a*ψ (fun i => y i.succ) + max (a*u (fun i => y i.succ) + N*log ‖y 0‖)
      (a*v (fun i => y i.succ))) + 2*log ‖y 0-1‖ : ℝ) : EReal)) :
    Represents φ N a ψ u v := by
  filter_upwards [ae_preimage (consLinear n) h] with p hp
  simpa only [show ∀ i, consLinear n p i.succ = p.1 i from pack_succ p,
    show consLinear n p 0 = p.2 from pack_zero p] using! hp

end Flatness.Local.SliceChart
