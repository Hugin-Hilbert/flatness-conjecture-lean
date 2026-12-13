import Flatness.WeightedTransfer
import Catlin.Cited.W9Hormander

/-! Global correction for the division argument with the fixed loss two. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Catlin
open scoped ENNReal
namespace Flatness.Weighted
open Flatness.Local

theorem fixed_solver {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hΩ : IsPseudoconvex Ω) {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ) :
    ScalarSolver Ω φ φ 2 := by
  apply solver_of_forms hΩ.1
  intro f hf hclosed
  obtain ⟨θ,hm,hl,hd,hi⟩ := Catlin.Cited.w9Hormander_zero_deg hn hΩ hφ hf hclosed
  exact ⟨θ,hm,hl,hd,hi.trans_lt hf.2⟩

theorem division_solution {n : ℕ} (hn : 1 ≤ n) {φ : Point n → ℝ} {g : Point n → ℂ}
    (hpsh : ∃ Φ : Cn n → EReal, Standard.Psh.IsERealPshOn Set.univ Φ ∧
      ∀ᵐ z ∂(volume : Measure (Point n)), Φ (WithLp.toLp 2 z) = (φ z : EReal))
    (hg : ContDiff ℝ 1 g)
    (hf : (∫⁻ z, ENNReal.ofReal (∑ i, ‖barDeriv g z i‖^2) *
      ENNReal.ofReal (Real.exp (-φ z))) < ⊤) :
    ∃ H : Point n → ℂ, Differentiable ℂ H ∧
      (∫⁻ z, ENNReal.ofReal (‖g z - H z‖ ^ 2 *
        (1 + ∑ i, ‖z i‖ ^ 2) ^ (-2 : ℝ)) * ENNReal.ofReal (Real.exp (-φ z))) < ⊤ := by
  obtain ⟨Φ,hΦ,he⟩ := hpsh
  exact division_of_solver (fixed_solver hn (CConvexGromov.isPseudoconvex_univ n) hΦ) he hg hf

end Flatness.Weighted
