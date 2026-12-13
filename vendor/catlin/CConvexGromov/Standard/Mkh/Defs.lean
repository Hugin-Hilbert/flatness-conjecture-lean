import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.API.Dbar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Definitions for the Morrey–Kohn–Hörmander inequality

Classical (pointwise) forms and operators used inside the proof of `thm_18_23`:

* `CForm n q`: coefficient families `MultiIdx n q → ℂⁿ → ℂ` of a `(0,q)`-form;
* `cext a j K`: the antisymmetric extension `a_{jK}` as a function;
* `thetaC a`: the formal adjoint `(ϑa)_K = -∑_j ∂_j a_{jK}`; `deltaW φ j f = ∂_j f - φ_j f`;
 `thetaW φ a = ϑa + ∂φ ⌟ a = -∑_j δ_j a_{jK}`;
* `leviC φ a`: the pointwise induced Hessian of `φ` on `a`;
* `IsSmoothC a`: all coefficients are `C^∞` with compact support in `ℂⁿ`;
* `NeumannBC U a`: the `∂̄`-Neumann boundary condition `∑_j ρ_j a_{jK} = 0` on `∂U`, `ρ = signedDist U`;
* `cutTheta`, `cutoff U ε = cutTheta (signedDist U / ε)`: the cut-offs replacing Stokes' theorem;
* `WeakDbar`, `WeakTheta`, `L2C`, `GraphApprox`: function-level weak operators and the conclusion of
 the density theorem.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n q : ℕ}

/-- Coefficient functions of a classical `(0,q)`-form. -/
abbrev CForm (n q : ℕ) : Type := MultiIdx n q → Cn n → ℂ

/-- The antisymmetric extension `a_{jK}(x)`. -/
noncomputable def cext (a : CForm n (q + 1)) (j : Fin n) (K : MultiIdx n q) (x : Cn n) : ℂ :=
  formCoeffExt (fun I => a I x) j K

/-- The formal adjoint `(ϑa)_K = -∑_j ∂a_{jK}/∂z_j`. -/
noncomputable def thetaC (a : CForm n (q + 1)) (K : MultiIdx n q) (x : Cn n) : ℂ :=
  -∑ j : Fin n, dPartial j (cext a j K) x

/-- `δ_j f = e^φ ∂_j (f e^{-φ}) = ∂_j f - φ_j f`. -/
noncomputable def deltaW (φ : Cn n → ℝ) (j : Fin n) (f : Cn n → ℂ) (x : Cn n) : ℂ :=
  dPartial j f x - dPartial j (fun y => (φ y : ℂ)) x * f x

/-- The weighted formal adjoint `ϑ_φ a = ϑa + ∂φ ⌟ a`. -/
noncomputable def thetaW (φ : Cn n → ℝ) (a : CForm n (q + 1)) (K : MultiIdx n q) (x : Cn n) : ℂ :=
  thetaC a K x + ∑ j : Fin n, dPartial j (fun y => (φ y : ℂ)) x * cext a j K x

/-- The pointwise induced Hessian `∑'_K ∑_{j,k} φ_{j k̄} a_{jK} conj a_{kK}`. -/
noncomputable def leviC (φ : Cn n → ℝ) (a : CForm n (q + 1)) (x : Cn n) : ℝ :=
  ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
    (ddbarTest φ j k x * cext a j K x * star (cext a k K x)).re

/-- Smooth compactly supported coefficients. -/
def IsSmoothC (a : CForm n q) : Prop :=
  ∀ I, ContDiff ℝ ∞ (a I) ∧ HasCompactSupport (a I)

/-- The `∂̄`-Neumann boundary condition with respect to the signed distance. -/
def NeumannBC (U : Set (Cn n)) (a : CForm n (q + 1)) : Prop :=
  ∀ p ∈ frontier U, ∀ K : MultiIdx n q,
    ∑ j : Fin n, dPartial j (fun y => (signedDist U y : ℂ)) p * cext a j K p = 0

/-- The cut-off profile: `1` on `(-∞, -1]`, `0` on `[-1/2, ∞)`, nonincreasing. -/
noncomputable def cutTheta (t : ℝ) : ℝ := Real.smoothTransition (-2 * t - 1)

/-- The cut-off `χ_ε = θ(ρ/ε)` of the signed distance `ρ`. -/
noncomputable def cutoff (U : Set (Cn n)) (ε : ℝ) (x : Cn n) : ℝ :=
  cutTheta (signedDist U x / ε)

/-- `f = ∂̄u` weakly on `D`, for coefficient functions. -/
def WeakDbar (D : Set (Cn n)) (u : CForm n q) (f : CForm n (q + 1)) : Prop :=
  ∀ (J : MultiIdx n (q + 1)) (ψ : Cn n → ℂ), IsTestFn D ψ →
    (∫ x, f J x * ψ x) =
      -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 * ∫ x, u (J.erase j.1 j.2) x * dbarPartial j.1 ψ x

/-- `g = ϑu` in distributions on all of `ℂⁿ`, for coefficient functions. -/
def WeakTheta (u : CForm n (q + 1)) (g : CForm n q) : Prop :=
  ∀ (K : MultiIdx n q) (ψ : Cn n → ℂ), IsTestFn Set.univ ψ →
    (∫ x, g K x * ψ x) = ∑ j : Fin n, ∫ x, cext u j K x * dPartial j ψ x

/-- Square-integrable coefficients. -/
def L2C (u : CForm n q) : Prop := ∀ I, MemLp (u I) 2 volume

/-- `u` (with `∂̄u = f`, `ϑu = g`) is a limit in the graph norm on `U` of smooth compactly supported
forms satisfying the `∂̄`-Neumann boundary condition. -/
def GraphApprox (U : Set (Cn n)) (u : CForm n (q + 1)) (f : CForm n (q + 1 + 1))
    (g : CForm n q) : Prop :=
  ∃ a : ℕ → CForm n (q + 1), (∀ m, IsSmoothC (a m) ∧ NeumannBC U (a m)) ∧
    (∀ I, Tendsto (fun m => ∫ x in U, ‖a m I x - u I x‖ ^ 2) atTop (𝓝 0)) ∧
    (∀ J, Tendsto (fun m => ∫ x in U, ‖classicalDbarCoeff (a m) J x - f J x‖ ^ 2) atTop (𝓝 0)) ∧
    (∀ K, Tendsto (fun m => ∫ x in U, ‖thetaC (a m) K x - g K x‖ ^ 2) atTop (𝓝 0))

end CConvexGromov.Standard.Mkh
