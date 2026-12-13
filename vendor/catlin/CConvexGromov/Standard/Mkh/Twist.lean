import CConvexGromov.Standard.Mkh.Defs

/-!
# Definitions for the twisted route to Morrey–Kohn–Hörmander (plan of 13 November 2026)

Twisted weight and differential notation (Definitions 18.23.1 and 18.23.2):

* `extMul k α`: the wedge `e_k α` with `dz̄_k` of a pointwise form (`(e_k α)_J = ε(k,J) α_{J∖k}`);
 contraction `ι_j` is the existing `formCoeffExt`;
* `frm u`: the coefficient functions (representatives) of an `L²` form;
* `contrC a v = ∂a ⌟ v` and `wedgeC χ v = ∂̄χ ∧ v` for coefficient families;
* `gradbarSq v = |∇̄v|²`;
* `IsWeakTheta D u g`: `g = ϑu` weakly on `D` (tested with test forms on `D`);
* `IsDefiningFunction U ρ`: a global defining function, and `collar ρ L = {-L < ρ < 0}`;
* `alpha1`: the twist profile (`cutTheta` of `Defs.lean` is the cut-off profile `λ`).
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n q : ℕ}

/-- The wedge `e_k α = dz̄_k ∧ α` of a pointwise form: `(e_k α)_J = ε(k,J) α_{J∖{k}}` if `k ∈ J`,
and `0` otherwise. -/
noncomputable def extMul (k : Fin n) (α : MultiIdx n q → ℂ) (J : MultiIdx n (q + 1)) : ℂ :=
  if h : k ∈ J.1 then wedgeSign J.1 k * α (J.erase k h) else 0

/-- The coefficient functions (chosen representatives) of a form with `L²` coefficients. -/
noncomputable def frm (u : L2Form n q) : CForm n q :=
  fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ)

/-- The contraction `(∂a ⌟ v)_K = ∑_j a_j v_{jK}`. For `v = frm u` this is `dPhiContract a u`. -/
noncomputable def contrC (a : Cn n → ℝ) (v : CForm n (q + 1)) (K : MultiIdx n q) (x : Cn n) : ℂ :=
  ∑ j : Fin n, dPartial j (fun y => (a y : ℂ)) x * cext v j K x

/-- The wedge `(∂̄χ ∧ v)_J = ∑_k (∂χ/∂z̄_k) (e_k v)_J`. -/
noncomputable def wedgeC (χ : Cn n → ℝ) (v : CForm n q) (J : MultiIdx n (q + 1)) (x : Cn n) : ℂ :=
  ∑ k : Fin n, dbarPartial k (fun y => (χ y : ℂ)) x * extMul k (fun I => v I x) J

/-- `|∇̄v|² = ∑_I ∑_j |∂v_I/∂z̄_j|²`. -/
noncomputable def gradbarSq (v : CForm n q) (x : Cn n) : ℝ :=
  ∑ I : MultiIdx n q, ∑ j : Fin n, ‖dbarPartial j (v I) x‖ ^ 2

/-- `g = ϑu` weakly on `D`: `g` is supported in `D` and `(u, ∂̄w) = (g, w)` for every test
`(0,q)`-form `w` on `D`. No boundary condition is contained in this. -/
def IsWeakTheta (D : Set (Cn n)) (u : L2Form n (q + 1)) (g : L2Form n q) : Prop :=
  SupportedIn D g ∧ ∀ (w : CForm n q) (hw : ∀ K, IsTestFn D (w K)),
    inner ℂ (testFormToL2 (classicalDbarCoeff w) (fun J => isTestFn_classicalDbarCoeff hw J)) u =
      inner ℂ (testFormToL2 w hw) g

/-- A global defining function of `U`: smooth on `ℂⁿ`, negative exactly on `U`, zero exactly on
the boundary, with nonzero differential on the boundary. -/
structure IsDefiningFunction (U : Set (Cn n)) (ρ : Cn n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  mem_iff : ∀ x, x ∈ U ↔ ρ x < 0
  frontier_iff : ∀ x, x ∈ frontier U ↔ ρ x = 0
  fderiv_ne : ∀ x ∈ frontier U, fderiv ℝ ρ x ≠ 0

/-- The collar `C_L = {x : -L < ρ(x) < 0}` of width `L`. -/
def collar (ρ : Cn n → ℝ) (L : ℝ) : Set (Cn n) := {x | -L < ρ x ∧ ρ x < 0}

/-- The twist profile `α₁(s) = σ(-s)`: `1` on `(-∞,-1]`, `0` on `[0,∞)`, nonincreasing. -/
noncomputable def alpha1 (s : ℝ) : ℝ := Real.smoothTransition (-s)

end CConvexGromov.Standard.Mkh
