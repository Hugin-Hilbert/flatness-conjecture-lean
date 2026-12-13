import Flatness.ConeThreshold
import Flatness.Move

/-! Local analytic data for the division step. The cone inequality uses
the sup norm, as do the radial logarithms in the rest of the argument. -/
noncomputable section
open MvPolynomial Real Filter MeasureTheory
open scoped Topology
namespace Flatness.Local.Cone
variable {n d : ℕ}

def region (x : Point n) (w : Fin d → Poly n) (c : ℝ) : Set (Point n) :=
  {z | size w z ≤ 2*c*‖z-x‖}

lemma region_measurable (x : Point n) (w : Fin d → Poly n) (c : ℝ) :
    MeasurableSet (region x w c) := by
  have h : Continuous (fun y i => eval y (w i)) := continuous_pi fun i => continuous_eval _
  exact (isClosed_le h.norm (continuous_const.mul (continuous_id.sub continuous_const).norm)).measurableSet

structure DivisionWeight (A : Stage n) (w : Fin A.d → Poly n) where
  θ : Weight n
  form : LogForm θ
  closed : ClosedTest A.x θ
  mem : ∀ f : Poly n, IntegrableAtFilter (fun z => ‖eval z f‖^2 * density θ z)
    (𝓝 A.x) volume → f ∈ A.ideal
  c : ℝ
  positive : 0 < c
  damped : ∀ α : ℝ, 0 < α →
    IntegrableAtFilter ((region A.x w c).indicator (fun z => ‖z-A.x‖ ^ α * density θ z))
      (𝓝 A.x) volume

end Flatness.Local.Cone
