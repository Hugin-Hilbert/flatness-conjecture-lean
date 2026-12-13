import CConvexGromov.Foundations.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Boundary regularity

* `IsLocalDefiningFunction k Ω p ρ`: a real `C^k` function with `dρ(p) ≠ 0` and
 `Ω = {ρ < 0}` near `p` (paper, §1.1).
* `HasCkBoundary k Ω`, `HasSmoothBoundary Ω` (`k = ∞`).
* `HasLipschitzBoundary Ω`: near every boundary point the domain is the region above a
 Lipschitz graph in some unit real direction `e` (paper, (5.1)).
-/

namespace CConvexGromov

open scoped ContDiff InnerProductSpace Topology NNReal

variable {n : ℕ}

/-- A local defining function of class `C^k` for `Ω` at `p ∈ ∂Ω`. -/
def IsLocalDefiningFunction (k : WithTop ℕ∞) (Ω : Set (Cn n)) (p : Cn n)
    (ρ : Cn n → ℝ) : Prop :=
  ∃ U ∈ 𝓝 p, ContDiffOn ℝ k ρ U ∧ (∀ x ∈ U, x ∈ Ω ↔ ρ x < 0) ∧ fderiv ℝ ρ p ≠ 0

/-- `Ω` has `C^k` boundary. -/
def HasCkBoundary (k : WithTop ℕ∞) (Ω : Set (Cn n)) : Prop :=
  ∀ p ∈ frontier Ω, ∃ ρ : Cn n → ℝ, IsLocalDefiningFunction k Ω p ρ

/-- `[def:boundary]` `Ω` has `C^∞` boundary. (`∞` is `((⊤ : ℕ∞) : WithTop ℕ∞)`, not the
analytic class `ω`.) -/
def HasSmoothBoundary (Ω : Set (Cn n)) : Prop :=
  HasCkBoundary ∞ Ω

/-- Explicit Lipschitz boundary chart at `p ∈ ∂Ω` with inward unit direction `e`, ball radius `r`,
and Lipschitz constant `K` (paper, (5.1)). -/
def IsLipschitzBoundaryChart (Ω : Set (Cn n)) (p e : Cn n) (r : ℝ) (K : ℝ≥0) : Prop :=
  0 < r ∧ ‖e‖ = 1 ∧ ∃ g : Cn n → ℝ, LipschitzWith K g ∧
    (∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • e) = g x) ∧
    ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ g x < (⟪e, x - p⟫_ℂ).re

/-- `Ω` has Lipschitz boundary: near each boundary point `p` there are a unit vector `e`
and a Lipschitz function `g`, constant along `e`, with
`Ω ∩ B(p,r) = {x ∈ B(p,r) : g x < Re ⟪e, x - p⟫}`. -/
def HasLipschitzBoundary (Ω : Set (Cn n)) : Prop :=
  ∀ p ∈ frontier Ω, ∃ r : ℝ, 0 < r ∧ ∃ e : Cn n, ‖e‖ = 1 ∧
    ∃ (g : Cn n → ℝ) (K : ℝ≥0), LipschitzWith K g ∧
      (∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • e) = g x) ∧
      ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ g x < (⟪e, x - p⟫_ℂ).re

/-- The signed distance to `∂Ω`: `-dist(x, ∂Ω)` for `x ∈ closure Ω` and `+dist(x, ∂Ω)`
outside `closure Ω` (blueprint, §R.8). -/
noncomputable def signedDist (Ω : Set (Cn n)) (x : Cn n) : ℝ :=
  open Classical in
  if x ∈ closure Ω then -bdist Ω x else bdist Ω x

/-- The tubular neighbourhood `N_r = {x : (frontier Ω).Nonempty ∧ |signedDist Ω x| < r}` of `∂Ω`
of radius `r` (empty when `∂Ω = ∅`). -/
def tubularNbhd (Ω : Set (Cn n)) (r : ℝ) : Set (Cn n) :=
  {x : Cn n | (frontier Ω).Nonempty ∧ |signedDist Ω x| < r}

/-- The vector in `ℂⁿ` representing a real linear functional `L : ℂⁿ →L[ℝ] ℝ` via the
real inner product `Re ⟪v, w⟫_ℂ = L w`. -/
noncomputable def realLinearToVec (L : Cn n →L[ℝ] ℝ) : Cn n :=
  ∑ j : Fin n, ((L (EuclideanSpace.single j 1) : ℂ) • EuclideanSpace.single j (1 : ℂ) +
    (L (EuclideanSpace.single j Complex.I) : ℂ) • EuclideanSpace.single j Complex.I)

/-- The real gradient `∇f(x) ∈ ℂⁿ` of `f : ℂⁿ → ℝ`, satisfying `Re ⟪∇f(x), w⟫_ℂ = df(x)(w)`. -/
noncomputable def realGrad (f : Cn n → ℝ) (x : Cn n) : Cn n :=
  realLinearToVec (fderiv ℝ f x)

/-- The outward unit normal `ν(p)` of `Ω` at `p ∈ ∂Ω`, given by the real gradient of the
signed distance (paper, §2, blueprint §R.8). -/
noncomputable def outwardUnitNormal (Ω : Set (Cn n)) (p : Cn n) : Cn n :=
  realGrad (signedDist Ω) p

/-- The point `p_r = p - r ν(p)` at normal depth `r` from `p ∈ ∂Ω` (paper, (2.1)). -/
noncomputable def normalCollarPt (Ω : Set (Cn n)) (p : Cn n) (r : ℝ) : Cn n :=
  p - (r : ℂ) • outwardUnitNormal Ω p

/-- The logarithmic normal collar map `Ψ(p, t) = p_{r₀ e^{-t}}` (paper, (2.1)). -/
noncomputable def normalCollarMap (Ω : Set (Cn n)) (r₀ : ℝ) (p : Cn n) (t : ℝ) : Cn n :=
  normalCollarPt Ω p (r₀ * Real.exp (-t))

end CConvexGromov
