import Flatness.SliceReduction
import Flatness.WeightedCutoff

/-! The extension estimate on the product domain with ε=1,
followed by Fourier slicing and the area formula. -/
noncomputable section
open MeasureTheory
open scoped Topology ContDiff
namespace Flatness.Local

theorem holomorphic_slice_estimate (n : ℕ) : HolomorphicSliceEstimate n := by
  apply SliceChart.slice_extension
  intro Ω hΩ φ hφ x hx hf χ hχ hχx hi
  apply Flatness.Weighted.cutoff (ε := 1) one_pos le_rfl (Nat.succ_pos n)
    hΩ hφ hx hf (hχ.of_le (by simp)) hχx
  simpa only [Catlin.dzbar_eq_dbarPartial] using hi

theorem slice_estimate (n : ℕ) : SliceEstimate n :=
  HolomorphicSliceEstimate.slice (holomorphic_slice_estimate n)

end Flatness.Local
