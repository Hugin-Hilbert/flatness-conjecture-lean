import Flatness.SliceOutput
import Flatness.SliceFailure
import Flatness.Psh

/-! Use a cylinder over a small ball and a smooth cutoff which
interpolates on t=1. The base radius can depend on the weight. -/
noncomputable section
open MeasureTheory Real Set Filter Metric CConvexGromov
open scoped Topology ContDiff
namespace Flatness.Local.SliceChart
variable {n : ℕ}

lemma cylinder_pseudoconvex (x : Point n) {r : ℝ} (hr : 0 < r) :
    IsPseudoconvex (sliceCylinder (base x r)) := by
  let f := (euclid n).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℂ (Point n) ℂ).comp (pack n).symm.toContinuousLinearMap)
  have hs : sliceCylinder (base x r) = {z | f z + 0 ∈ ball (euclid n x) r} := by
    ext z
    obtain ⟨p,rfl⟩ := (pack n).surjective z
    simp [cylinder_mem,f,base]
  rw [hs]
  exact psh_preimage f 0 (psh_ball _ hr)


/-- The special case of the weighted cutoff theorem used in the slice
estimate. Here the loss exponent is exactly one. -/
def CylinderCutoff (n : ℕ) : Prop :=
  ∀ {Ω : Set (Cn (n+1))}, IsPseudoconvex Ω →
  ∀ {φ : Cn (n+1) → EReal}, Catlin.Standard.Psh.IsERealPshOn Ω φ →
  ∀ {x : Cn (n+1)}, x ∈ Ω → (∀ S ∈ 𝓝 x, (∫⁻ z in S, EReal.exp (-φ z)) = ⊤) →
  ∀ {χ : Cn (n+1) → ℂ}, ContDiff ℝ ∞ χ → χ x = 1 →
    (∫⁻ z in Ω, ENNReal.ofReal (∑ j, ‖dbarPartial j χ z‖ ^ 2) *
      EReal.exp (-Flatness.Weighted.adjusted 1 φ z)) < ⊤ →
    ∃ H : Cn (n+1) → ℂ, DifferentiableOn ℂ H Ω ∧ H x = 1 ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖H z - χ z‖ ^ 2 * (1+‖z‖^2)^(-1:ℝ)) *
        EReal.exp (-φ z)) < ⊤

theorem slice_extension (sol : CylinderCutoff n) : HolomorphicSliceEstimate n := by
  intro x ψ u v hψ hu hv N _ a ha _ hp
  obtain ⟨φ,hpsh,hcoord⟩ := slice_psh hψ hu hv ha.le N
  have hφ := represents_of_coordinates hcoord
  obtain ⟨S,hS,hs⟩ := hp
  obtain ⟨r,hr,hsub,hbound⟩ := base_of_nhds hS
  let U := base x r
  have hi : IntegrableOn (plain a ψ u v) U := hs.mono_set hsub
  have ho : IsOpen U := base_open _ _
  have hx : x ∈ U := base_self _ hr
  have hc : IsPseudoconvex (sliceCylinder U) := cylinder_pseudoconvex x hr
  have hmem : pack n (x,1) ∈ sliceCylinder U := cylinder_mem.mpr hx
  have hfail := singular_failure hφ hψ.measurable hu.measurable hv.measurable x
  have hinput := input_estimate hφ ha.le ho hbound hi
  obtain ⟨H,hol,h1,hout⟩ := sol hc (hpsh.mono (subset_univ _)) hmem hfail
    smooth_cutoff (cutoff_center x) hinput
  exact normalized_extension hφ ha.le hψ hu hv ho hx hbound hi hol h1 hout

end Flatness.Local.SliceChart
