import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Cut-off bundle `χ₁, χ₂` (Lemma 18.27.35(b))

The cut-offs are not definitions: node 18.27.35(b) proves that a bundle exists, and every
later node that uses `χ₁, χ₂` takes a bundle `Ξ : K2Cutoffs S p r χ` as a hypothesis. The fields are
exactly the properties of the cut-off bundle; the consequences (`χ̌χ₁ = χ̌`, `χ₁χ₂ = χ₁`, …,
`IsTanCoeff`) are clauses of node 35, not fields.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov
open scoped ContDiff

variable {n : ℕ}

/-- cut-offs `χ₁, χ₂` for `χ̌ = χ ∘ Φ⁻¹` inside `B̃ = Φ '' ball p r`: smooth, compactly
supported, real-valued in `[0,1]`, `tsupport ⊆ B̃`, `χ₁ = 1` on an open neighbourhood of `tsupport χ̌`,
`χ₂ = 1` on an open neighbourhood of `tsupport χ₁`. -/
structure K2Cutoffs (S : ShearData n) (p : Cn n) (r : ℝ) (χ : Cn n → ℂ) where
  /-- `χ₁`. -/
  χ₁ : Cn n → ℂ
  /-- `χ₂`. -/
  χ₂ : Cn n → ℂ
  smooth₁ : ContDiff ℝ ∞ χ₁
  smooth₂ : ContDiff ℝ ∞ χ₂
  compact₁ : HasCompactSupport χ₁
  compact₂ : HasCompactSupport χ₂
  mem_unit₁ : ∀ y, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ χ₁ y = t
  mem_unit₂ : ∀ y, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ χ₂ y = t
  tsupport₁ : tsupport χ₁ ⊆ k2BallY S p r
  tsupport₂ : tsupport χ₂ ⊆ k2BallY S p r
  one₁ : ∃ V : Set (Cn n), IsOpen V ∧ tsupport (k2ChiY S χ) ⊆ V ∧ ∀ y ∈ V, χ₁ y = 1
  one₂ : ∃ V : Set (Cn n), IsOpen V ∧ tsupport χ₁ ⊆ V ∧ ∀ y ∈ V, χ₂ y = 1

end CConvexGromov.Standard.KohnNirenberg
