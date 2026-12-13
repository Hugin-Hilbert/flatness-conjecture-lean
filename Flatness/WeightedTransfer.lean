import Flatness.WeightedForms
import Flatness.WeightedDerivative
import Flatness.WeightedExterior
import Catlin.Core.Domain

/-! The two applications in lattice coordinates and the slice case in
Euclidean coordinates. All dependence on the weighted solution estimates
is isolated in the arguments of this module. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Catlin Filter
open scoped Topology ENNReal
namespace Flatness.Weighted
open Flatness.Local
variable {n : ℕ}

theorem division_of_solver {φ : Point n → ℝ} {g : Point n → ℂ}
    {Φ : Cn n → EReal} (sol : ScalarSolver Set.univ Φ Φ 2)
    (he : ∀ᵐ z ∂(volume : Measure (Point n)), Φ (WithLp.toLp 2 z) = (φ z : EReal))
    (hg : ContDiff ℝ 1 g)
    (hf : (∫⁻ z, ENNReal.ofReal (∑ i, ‖barDeriv g z i‖^2) *
      ENNReal.ofReal (Real.exp (-φ z))) < ⊤) :
    ∃ H : Point n → ℂ, Differentiable ℂ H ∧
      (∫⁻ z, ENNReal.ofReal (‖g z - H z‖ ^ 2 *
        (1 + ∑ i, ‖z i‖ ^ 2) ^ (-2 : ℝ)) * ENNReal.ofReal (Real.exp (-φ z))) < ⊤ := by
  have hg' : ContDiff ℝ 1 (g ∘ coords n) :=
    hg.comp ((coords n).toContinuousLinearMap.restrictScalars ℝ).contDiff
  obtain ⟨H,hd,hi⟩ := holomorphic_correction sol isOpen_univ hg' (transfer_input he hg hf)
  exact transfer_output he hd hi

theorem cutoff_of_solver {ε : ℝ} {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → EReal} (sol : ScalarSolver Ω φ (adjusted ε φ) ε)
    {x : Cn n} (hx : x ∈ Ω)
    (hfail : ∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ z)) = ⊤)
    {χ : Cn n → ℂ} (hχ : ContDiff ℝ 1 χ) (hχx : χ x = 1)
    (hf : (∫⁻ z in Ω, ENNReal.ofReal (∑ j : Fin n, ‖dzbar j χ z‖ ^ 2) *
      EReal.exp (-adjusted ε φ z)) < ⊤) :
    ∃ H : Cn n → ℂ, DifferentiableOn ℂ H Ω ∧ H x = 1 ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖H z - χ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
        EReal.exp (-φ z)) < ⊤ := by
  simp_rw [dzbar_eq_dbarPartial] at hf
  exact normalize_cutoff sol hΩ.1 hx hfail hχ hχx hf

theorem exterior_of_solver {ε : ℝ} {φ : Cn n → EReal}
    (sol : ScalarSolver Set.univ φ (adjusted ε φ) ε) {x : Point n}
    (hfail : ∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) = ⊤)
    (hoff : ∀ᶠ y in 𝓝 x, y ≠ x →
      ∃ V ∈ 𝓝 y, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤)
    {R : ℝ} (hR : 0 < R) :
    ∃ H : Point n → ℂ, Differentiable ℂ H ∧ H x = 1 ∧
      (∫⁻ z in {z | R ≤ ‖z-x‖},
        ENNReal.ofReal (‖H z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-ε)) *
          EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤ :=
  exterior_of_euclidean hR (exterior_euclidean sol hR) hfail hoff

end Flatness.Weighted
