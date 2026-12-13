import CConvexGromov.Foundations.Sobolev
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The `L²` `∂̄`-complex without boundary regularity

Paper, (1.1): `∂̄` is the maximal distributional operator on square-integrable forms,
`∂̄*` its Hilbert-space adjoint, `𝒱_q(D) = Dom ∂̄_q ∩ Dom ∂̄*_{q-1}` and
`Q_D(u) = ‖∂̄u‖² + ‖∂̄*u‖²`.

Degree convention: a form of degree `q + 1` has type `L2Form n (q + 1)`, so the paper's
degrees `1 ≤ q ≤ n` correspond to `q + 1` with `q < n` here.

Instead of building `∂̄` as a `LinearPMap` we define its graph (`IsDbar`) and the graph of
its adjoint (`IsDbarStar`) directly. Both relations are functional (weak derivatives and
adjoint values are unique), as proved in `CConvexGromov.Foundations.API.Dbar`; `Qform` is then the
paper's `Q_D`.
-/

namespace CConvexGromov

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

/-- `∂φ/∂z̄_j = ½ (∂φ/∂x_j + i ∂φ/∂y_j)`. -/
noncomputable def dbarPartial (j : Fin n) (φ : Cn n → ℂ) (x : Cn n) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ x (EuclideanSpace.single j 1) +
    Complex.I * fderiv ℝ φ x (EuclideanSpace.single j Complex.I))

/-- `∂φ/∂z_j = ½ (∂φ/∂x_j - i ∂φ/∂y_j)`. -/
noncomputable def dPartial (j : Fin n) (φ : Cn n → ℂ) (x : Cn n) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ x (EuclideanSpace.single j 1) -
    Complex.I * fderiv ℝ φ x (EuclideanSpace.single j Complex.I))

/-- Test functions on `D`: smooth, compactly supported, support inside `D`. -/
def IsTestFn (D : Set (Cn n)) (φ : Cn n → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

/-- Remove `j` from a multi-index of length `q + 1`. -/
def MultiIdx.erase {q : ℕ} (J : MultiIdx n (q + 1)) (j : Fin n) (hj : j ∈ J.1) : MultiIdx n q :=
  ⟨J.1.erase j, by rw [Finset.card_erase_of_mem hj, J.2]; simp⟩

/-- The sign in `dz̄_j ∧ dz̄^{J∖{j}} = ε dz̄^J`: `(-1)^{#{i ∈ J : i < j}}`. -/
def wedgeSign (J : Finset (Fin n)) (j : Fin n) : ℂ :=
  (-1) ^ (J.filter (· < j)).card

/-- `f = ∂̄u` weakly on `D`: for every `J` and every test function `φ`,
`∫ f_J φ = -∑_{j ∈ J} ε(j,J) ∫ u_{J∖j} ∂φ/∂z̄_j`. -/
def IsDbar (D : Set (Cn n)) {q : ℕ} (u : L2Form n q) (f : L2Form n (q + 1)) : Prop :=
  SupportedIn D f ∧ ∀ (J : MultiIdx n (q + 1)) (φ : Cn n → ℂ), IsTestFn D φ →
    (∫ x, ((f.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) =
      -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, ((u.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x

/-- `g = ∂̄*u`: `⟪∂̄w, u⟫ = ⟪w, g⟫` for every `w ∈ Dom ∂̄`. -/
def IsDbarStar (D : Set (Cn n)) {q : ℕ} (u : L2Form n (q + 1)) (g : L2Form n q) : Prop :=
  SupportedIn D g ∧ ∀ (w : L2Form n q) (f : L2Form n (q + 1)),
    SupportedIn D w → IsDbar D w f → ⟪f, u⟫_ℂ = ⟪w, g⟫_ℂ

/-- `[def:dbar]` `u ∈ 𝒱_{q+1}(D) = Dom ∂̄_{q+1} ∩ Dom ∂̄*_q`. -/
def InV (D : Set (Cn n)) {q : ℕ} (u : L2Form n (q + 1)) : Prop :=
  SupportedIn D u ∧ (∃ f : L2Form n (q + 1 + 1), IsDbar D u f) ∧
    ∃ g : L2Form n q, IsDbarStar D u g

/-- `Q_D(u) = ‖∂̄u‖² + ‖∂̄*u‖²`. -/
noncomputable def Qform (D : Set (Cn n)) {q : ℕ} (u : L2Form n (q + 1)) : ℝ :=
  sInf {r : ℝ | ∃ (f : L2Form n (q + 1 + 1)) (g : L2Form n q),
    IsDbar D u f ∧ IsDbarStar D u g ∧ r = ‖f‖ ^ 2 + ‖g‖ ^ 2}

/-- A subelliptic estimate of gain `s` in degree `q + 1` (paper, (1.2)). -/
def SubellipticEstimate (D : Set (Cn n)) (q : ℕ) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : L2Form n (q + 1), InV D u →
    restrSobolevNormSq D s u ≤ ENNReal.ofReal (C * (Qform D u + ‖u‖ ^ 2))

/-- The zero-extension estimate `‖E₀u‖²_{H^{s,-b}} ≤ C Q_D(u)` in degree `q + 1`
(paper, (1.8)). -/
def ZeroExtensionEstimate (D : Set (Cn n)) (q : ℕ) (s b C : ℝ) : Prop :=
  ∀ u : L2Form n (q + 1), InV D u → sobolevNormSq s b u ≤ ENNReal.ofReal (C * Qform D u)

/-- Alias for the restriction Sobolev norm `‖u‖²_{H^a(D)}` on `(0,q)`-forms. -/
noncomputable abbrev sobolevRestrNormSq (D : Set (Cn n)) {q : ℕ} (a : ℝ) (u : L2Form n q) :
    ℝ≥0∞ :=
  restrSobolevNormSq D a u

/-- A `(0,q)`-form supported in `D` is `∂̄`-closed (`∂̄u = 0` weakly on `D`). -/
def IsDbarClosed (D : Set (Cn n)) {q : ℕ} (u : L2Form n q) : Prop :=
  SupportedIn D u ∧ IsDbar D u 0

/-- A function `h : ℂⁿ → ℂ` is distributionally harmonic on `U` (`Δh = 4 ∑_j ∂_j ∂̄_j h = 0`
weakly on `U`; paper, §7.2, (7.1), §10, Lemma 10.2). -/
def IsHarmonicOn (U : Set (Cn n)) (h : Cn n → ℂ) : Prop :=
  ∀ φ : Cn n → ℂ, IsTestFn U φ →
    ∫ x, h x * (∑ j : Fin n, dPartial j (dbarPartial j φ) x) = 0

/-- The subelliptic exponent `ε_sub(Ω) = sup {ε > 0 : SubellipticEstimate Ω 0 ε}` in degree 1
(paper, §17.2). -/
noncomputable def subellipticIndex (Ω : Set (Cn n)) : ℝ :=
  sSup {ε : ℝ | 0 < ε ∧ SubellipticEstimate Ω 0 ε}

end CConvexGromov
