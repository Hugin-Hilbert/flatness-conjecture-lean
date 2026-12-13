import Flatness.WeightedCutoff

/-! The weighted estimate outside any prescribed ball in lattice coordinates. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Catlin Filter
open scoped Topology ENNReal
namespace Flatness.Weighted
open Flatness.Local

theorem exterior {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Set.univ φ)
    {x : Point n}
    (hfail : ∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) = ⊤)
    (hoff : ∀ᶠ y in 𝓝 x, y ≠ x →
      ∃ V ∈ 𝓝 y, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤)
    {R : ℝ} (hR : 0 < R) :
    ∃ H : Point n → ℂ, Differentiable ℂ H ∧ H x = 1 ∧
      (∫⁻ z in {z | R ≤ ‖z-x‖},
        ENNReal.ofReal (‖H z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-ε)) *
          EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤ :=
  exterior_of_solver (variable_solver he he' hn (CConvexGromov.isPseudoconvex_univ n) hφ)
    hfail hoff hR

end Flatness.Weighted
