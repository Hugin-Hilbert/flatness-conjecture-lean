import Flatness.PshTube
import Flatness.DivisionOrder

/-! Apply the scalar estimate to the logarithmic weight of the thin tube. -/
noncomputable section
open MeasureTheory Real Set
namespace Flatness.Local.Division
variable {n : ℕ}

theorem scalar_of_psh (hn : 0 < n)
    (solve : ∀ {φ : Point n → ℝ} {g : Point n → ℂ},
      (∃ Φ : Catlin.Cn n → EReal, Catlin.Standard.Psh.IsERealPshOn Set.univ Φ ∧
        ∀ᵐ z ∂(volume : Measure (Point n)), Φ (WithLp.toLp 2 z) = (φ z : EReal)) →
      ContDiff ℝ 1 g →
      (∫⁻ z, ENNReal.ofReal (∑ i, ‖barDeriv g z i‖^2) * ENNReal.ofReal (exp (-φ z))) < ⊤ →
      ∃ H : Point n → ℂ, Differentiable ℂ H ∧
        (∫⁻ z, ENNReal.ofReal (‖g z - H z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-(2:ℝ))) *
          ENNReal.ofReal (exp (-φ z))) < ⊤) :
    ScalarProblem n := by
  intro d k M e x θ hθ hM hd g hg hf
  obtain ⟨H,hH,hsol⟩ := solve (φ := phi e x M θ) (tube_psh e x hθ hM hn hd) hg hf
  refine ⟨H,hH,lt_of_le_of_lt ?_ hsol⟩
  apply lintegral_mono
  intro z
  simp only [weighted,phi,neg_add,← neg_mul,sub_eq_add_neg,le_refl]

end Flatness.Local.Division
