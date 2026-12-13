-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.PartBProfiles

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- `[lem:R-profiles]` Functions of the defining function. For `a = α ∘ ρ`:
`∂a ⌟ u = α'(ρ) ∂ρ ⌟ u` and `ℒ^a(u) = α'(ρ) ℒ^ρ(u) + α''(ρ) |∂ρ ⌟ u|²`; and the properties of the
twist profile `alpha1 = σ(-s)` and of the cut-off profile `cutTheta = σ(-2s-1)`. -/
theorem lem_18_23_15 {n : ℕ} (ρ : Cn n → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    (∀ (α : ℝ → ℝ), ContDiff ℝ ∞ α → ∀ (q : ℕ) (u : L2Form n (q + 1)) (x : Cn n),
      (∀ K : MultiIdx n q, dPhiContract (fun y => α (ρ y)) u K x =
        ((deriv α (ρ x) : ℝ) : ℂ) * dPhiContract ρ u K x) ∧
      leviFormForm (fun y => α (ρ y)) u x =
        deriv α (ρ x) * leviFormForm ρ u x +
          deriv (deriv α) (ρ x) * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) ∧
    (ContDiff ℝ ∞ alpha1 ∧ (∀ s, 0 ≤ alpha1 s ∧ alpha1 s ≤ 1) ∧ (∀ s, s ≤ -1 → alpha1 s = 1) ∧
      (∀ s, 0 ≤ s → alpha1 s = 0) ∧ (∀ s, deriv alpha1 s ≤ 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |alpha1 s| ≤ C * s ^ 2 ∧ |deriv alpha1 s| ≤ C * |s| ∧
        |deriv (deriv alpha1) s| ≤ C) ∧
    (ContDiff ℝ ∞ cutTheta ∧ (∀ s, 0 ≤ cutTheta s ∧ cutTheta s ≤ 1) ∧
      (∀ s, s ≤ -1 → cutTheta s = 1) ∧ (∀ s, -(1 / 2 : ℝ) ≤ s → cutTheta s = 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv cutTheta s| ≤ C) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro α hα q u x
    exact ⟨fun K => dPhiContract_comp_real ((hα.differentiable h0) _)
        ((hρ.differentiable h0) x) u K,
      leviFormForm_comp_real (hα.of_le h2) (hρ.of_le h2) u x⟩
  · exact ⟨contDiff_alpha1, fun s => ⟨alpha1_nonneg s, alpha1_le_one s⟩,
      fun s hs => alpha1_eq_one hs, fun s hs => alpha1_eq_zero hs, deriv_alpha1_nonpos,
      exists_bound_alpha1⟩
  · exact ⟨contDiff_cutTheta, fun s => ⟨cutTheta_nonneg s, cutTheta_le_one s⟩,
      fun s hs => cutTheta_eq_one hs, fun s hs => cutTheta_eq_zero hs,
      exists_bound_deriv_cutTheta⟩

end CConvexGromov.Paper
