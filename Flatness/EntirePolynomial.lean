import Flatness.EntirePolynomialMean
import Flatness.EntirePolynomialGrowth

/-! Passing from weighted entire functions to ordinary polynomials. -/
noncomputable section
open MeasureTheory
namespace Flatness.Local

/-- Entire functions square-integrable against a reciprocal polynomial
weight are polynomials. No distinguished variable or positive dimension
is required. -/
theorem entire_polynomial {n : ℕ} {H : Point n → ℂ} (hH : Differentiable ℂ H)
    (hi : ∃ N : ℕ, Integrable (fun z => ‖H z‖^2 / (1+‖z‖)^N) volume) :
    ∃ p : Poly n, ∀ z, H z = MvPolynomial.eval z p := by
  obtain ⟨N,hN⟩ := hi
  obtain ⟨C,hC,hbound⟩ := entire_integrable_growth hH hN
  exact entire_growth_polynomial hH hC hbound

end Flatness.Local
