import Flatness.WeightedTransfer
import Flatness.Weighted

/-! A prescribed-value correction on a pseudoconvex domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Catlin Filter
open scoped Topology ENNReal
namespace Flatness.Weighted

theorem variable_solver {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ) :
    ScalarSolver Ω φ (adjusted ε φ) ε := by
  apply solver_of_forms hΩ.1
  intro f hf hclosed
  obtain ⟨θ,hm,hl,hd,hi⟩ := hormander_scalar he he' hn hΩ hφ hf hclosed
  exact ⟨θ,hm,hl,hd,hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

theorem cutoff {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    {x : Cn n} (hx : x ∈ Ω)
    (hfail : ∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ z)) = ⊤)
    {χ : Cn n → ℂ} (hχ : ContDiff ℝ 1 χ) (hχx : χ x = 1)
    (hf : (∫⁻ z in Ω, ENNReal.ofReal (∑ j : Fin n, ‖dzbar j χ z‖ ^ 2) *
      EReal.exp (-adjusted ε φ z)) < ⊤) :
    ∃ H : Cn n → ℂ, DifferentiableOn ℂ H Ω ∧ H x = 1 ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖H z - χ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
        EReal.exp (-φ z)) < ⊤ :=
  cutoff_of_solver hΩ (variable_solver he he' hn hΩ hφ) hx hfail hχ hχx hf

end Flatness.Weighted
