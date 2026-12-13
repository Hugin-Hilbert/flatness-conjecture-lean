import Flatness.DivisionSolution
import Flatness.SliceSolution
import Flatness.ExteriorBridge
import Flatness.WeightedPoint
import Flatness.WeightedDivision

/-! Instantiate the three uses of the scalar weighted estimate. -/
noncomputable section
namespace Flatness
open Local

theorem division_estimate {n : ℕ} (hn : 0 < n) : DivisionEstimate n :=
  Division.division_of_scalar
    (Division.scalar_of_psh hn (fun hpsh hg hf => Weighted.division_solution hn hpsh hg hf))
    (split_of_disc (slice_estimate n) (ball_tables n))

theorem extension_estimate {n : ℕ} (hn : 0 < n) : ExtensionEstimate n :=
  extension_of_psh_solution hn
    (fun he he' hn' hφ hfail hoff hR => Weighted.exterior he he' hn' hφ hfail hoff hR)

theorem local_data {n : ℕ} (hn : 0 < n) : LocalData n :=
  ⟨hn,slice_estimate n,division_estimate hn,extension_estimate hn⟩

end Flatness
