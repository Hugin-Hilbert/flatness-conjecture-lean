import CConvexGromov.Standard.Mkh.Flat
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The boundary chart of Part E (plan of 13 November 2026, nodes 18.23.33–36)

`E` is a finite-dimensional real inner product space.

* `IsNormalChart ρ p e c₀ r Φ`: `Φ` is a *global* `C^∞` diffeomorphism of `E` (a homeomorphism,
 smooth in both directions) with `Φ p = 0`, which moves points only along the unit vector `e`
 (`Φ x - (x - p) ∈ ℝ e`), satisfies `⟨Φ x, e⟩ = ρ x / c₀` on the ball `B(p, r)`, is the translation
 `x ↦ x - p` far away, and whose derivative and Jacobian are uniformly controlled.
 This is the chart `Ψ(x) - p` of `lem:R-chart`, cut off outside `B(p, 2r)` so that it becomes a
 global diffeomorphism; no local inverse has to be carried around.
* `chartJ Φ y = (det DΦ(Φ⁻¹ y))⁻¹`: the Jacobian of `Φ⁻¹`.
* `chartB Φ y = chartJ Φ y • DΦ DΦᵀ` at `Φ⁻¹ y`: the coefficient field of the Laplacian in the chart
 (written as a sum over the standard orthonormal basis).
* `chartN Φ ζ N y = ζ(y) · chartJ Φ y · N(Φ⁻¹ y)`: the transferred function. The factor `chartJ`
 makes hypothesis `(α)` of `thm_18_23_30` hold without dividing a test function by the Jacobian.

This file has no reference to the paper's definitions.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A global straightening chart for `{ρ < 0}` at `p` along the unit vector `e`. -/
structure IsNormalChart (ρ : E → ℝ) (p e : E) (c₀ r : ℝ) (Φ : E ≃ₜ E) : Prop where
  norm_e : ‖e‖ = 1
  c_pos : 0 < c₀
  r_pos : 0 < r
  smooth : ContDiff ℝ ∞ Φ
  smooth_symm : ContDiff ℝ ∞ Φ.symm
  map_p : Φ p = 0
  /-- `Φ` moves points only in the direction `e`. -/
  tang : ∀ x, Φ x = x - p + (inner ℝ (Φ x) e - inner ℝ (x - p) e) • e
  /-- the normal coordinate is `ρ / c₀` near `p`. -/
  normal : ∀ x ∈ Metric.ball p r, inner ℝ (Φ x) e = ρ x / c₀
  /-- the Jacobian is the `e`-`e` entry of `DΦ` (rank-one perturbation of the identity). -/
  det_eq : ∀ x, (fderiv ℝ Φ x).det = inner ℝ (fderiv ℝ Φ x e) e
  det_lb : ∀ x, 1 / 2 ≤ (fderiv ℝ Φ x).det
  det_ub : ∀ x, (fderiv ℝ Φ x).det ≤ 2
  fderiv_le : ∀ x, ‖fderiv ℝ Φ x‖ ≤ 2
  fderiv_symm_le : ∀ y, ‖fderiv ℝ Φ.symm y‖ ≤ 2
  far : ∃ R : ℝ, ∀ x, R ≤ ‖x - p‖ → Φ x = x - p

/-- The Jacobian of `Φ⁻¹` at `y`. -/
noncomputable def chartJ (Φ : E ≃ₜ E) (y : E) : ℝ := ((fderiv ℝ Φ (Φ.symm y)).det)⁻¹

/-- The coefficient field `|det DΦ|⁻¹ DΦ DΦᵀ ∘ Φ⁻¹` of the Laplacian in the chart, written with the
standard orthonormal basis `b` (the one used by `divB`): with `A = DΦ(Φ⁻¹ y)`,
`B v = J ∑_i ⟨A b_i, v⟩ A b_i` (this is `J A Aᵀ v`). -/
noncomputable def chartB (Φ : E ≃ₜ E) (y : E) : E →L[ℝ] E :=
  chartJ Φ y • ∑ i, (innerSL ℝ (fderiv ℝ Φ (Φ.symm y) (stdOrthonormalBasis ℝ E i))).smulRight
    (fderiv ℝ Φ (Φ.symm y) (stdOrthonormalBasis ℝ E i))

theorem chartB_apply (Φ : E ≃ₜ E) (y v : E) :
    chartB Φ y v = chartJ Φ y • ∑ i,
      inner ℝ (fderiv ℝ Φ (Φ.symm y) (stdOrthonormalBasis ℝ E i)) v •
        fderiv ℝ Φ (Φ.symm y) (stdOrthonormalBasis ℝ E i) := by
  simp [chartB, ContinuousLinearMap.sum_apply]

/-- The transferred function `ζ · J · (N ∘ Φ⁻¹)`. -/
noncomputable def chartN (Φ : E ≃ₜ E) (ζ : E → ℝ) (N : E → ℂ) (y : E) : ℂ :=
  ((ζ y * chartJ Φ y : ℝ) : ℂ) * N (Φ.symm y)

end CConvexGromov.Standard.Mkh
