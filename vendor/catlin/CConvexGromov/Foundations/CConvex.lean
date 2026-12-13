import CConvexGromov.Foundations.Basic
import CConvexGromov.Foundations.Domains
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# ℂ-convexity, complex supports, `m`-ℂ-convexity

* `IsCConvex Ω` (paper, §1.1): a domain whose slice by every complex affine line is empty
 or connected and simply connected.
* `IsComplexSupport Ω ℓ c`: the complex affine hyperplane `{ℓ = c}` misses `Ω` and touches
 `∂Ω` (paper, §2).
* `IsMCConvex m D` (paper, (1.4)).
-/

namespace CConvexGromov

open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-- `[def:cconvex]` ℂ-convexity: the slice of `Ω` by every complex affine line is empty, or
connected and simply connected. -/
def IsCConvex (Ω : Set (Cn n)) : Prop :=
  IsDomain Ω ∧ ∀ a v : Cn n, v ≠ 0 →
    lineSlice Ω a v = ∅ ∨
      (IsConnected (lineSlice Ω a v) ∧ SimplyConnectedSpace (lineSlice Ω a v))

/-- `[def:support]` The complex affine hyperplane `{z : ℓ z = c}` is a complex support of
`Ω`: it is a genuine hyperplane, it does not meet `Ω`, and it meets `∂Ω`. -/
def IsComplexSupport (Ω : Set (Cn n)) (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ) : Prop :=
  ℓ ≠ 0 ∧ (∀ z ∈ Ω, ℓ z ≠ c) ∧ ∃ p ∈ frontier Ω, ℓ p = c

/-- Every boundary point admits a complex support through it. -/
def HasComplexSupports (Ω : Set (Cn n)) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ), IsComplexSupport Ω ℓ c ∧ ℓ p = c

/-- The directional power bound (1.4) with exponent `1/m`, near the boundary. -/
def DirPowerBound (m : ℝ) (D : Set (Cn n)) : Prop :=
  ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧
    ∀ z ∈ D, bdist D z < t₀ → ∀ v : Cn n, v ≠ 0 → dirRadius D z v ≤ C₀ * bdist D z ^ (1 / m)

/-- `[def:mcconvex]` `m`-ℂ-convexity (paper, (1.4)). -/
def IsMCConvex (m : ℝ) (D : Set (Cn n)) : Prop :=
  0 < m ∧ Bornology.IsBounded D ∧ IsCConvex D ∧ DirPowerBound m D

/-- The boundary of `D` contains no nontrivial affine complex disc `{a + ζ v : |ζ| < 1}`,
`v ≠ 0`. -/
def HasNoAffineDiscInBoundary (D : Set (Cn n)) : Prop :=
  ∀ a v : Cn n, v ≠ 0 → ¬ ∀ ζ : ℂ, ‖ζ‖ < 1 → a + ζ • v ∈ frontier D

/-- `[def:dir]` The directional index `α_dir(D) = sup {α > 0 : DirPowerBound (1/α) D}`
(paper, Definition 16.1). -/
noncomputable def dirIndex (D : Set (Cn n)) : ℝ :=
  sSup {α : ℝ | 0 < α ∧ DirPowerBound (1 / α) D}

/-- An admissible frame `(p, e, ℓ, v)` at `p ∈ ∂Ω` with Lipschitz boundary chart parameters
`(r_chart, K)`: `e` is the inward unit direction of a `K`-Lipschitz boundary chart on
`B(p, r_chart)`, `{z : ℓ z = ℓ p}` is a complex support at `p`, and `v` is a unit vector in
`ker ℓ` (paper, §1.4, §5.1). -/
def IsAdmissibleFrame (Ω : Set (Cn n)) (r_chart : ℝ) (K : ℝ≥0) (p e : Cn n)
    (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n) : Prop :=
  p ∈ frontier Ω ∧ IsLipschitzBoundaryChart Ω p e r_chart K ∧
    IsComplexSupport Ω ℓ (ℓ p) ∧ ‖v‖ = 1 ∧ ℓ v = 0

end CConvexGromov
