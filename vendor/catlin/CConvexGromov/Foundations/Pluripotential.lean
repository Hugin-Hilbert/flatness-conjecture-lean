import CConvexGromov.Foundations.DbarComplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Plurisubharmonic functions, pseudoconvexity, induced Hessians in distributions

* `IsContinuousPSH D u`: continuous on `D` with the sub-mean-value property on every closed
 complex disc in `D` (for continuous functions this is plurisubharmonicity).
* `IsPseudoconvex D` (paper, §1.2): `D` admits a continuous plurisubharmonic exhaustion.
* `HessGeOn U λ a` (paper, (1.6)–(1.7)): `H^{[q]}_λ ≥ a · Id` in distributions on `U`, i.e.
 for every constant form `η` and every `0 ≤ χ ∈ C_c^∞(U)`,
 `∫ λ ∑'_K ∑_{j,k} ∂_j∂̄_k χ · η_{jK} \overline{η_{kK}} ≥ ∫ a χ |η|²`.
-/

namespace CConvexGromov

open MeasureTheory
open scoped ContDiff

variable {n : ℕ}

/-- Continuous plurisubharmonic function on `D`. -/
def IsContinuousPSH (D : Set (Cn n)) (u : Cn n → ℝ) : Prop :=
  ContinuousOn u D ∧ ∀ a b : Cn n, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ D) →
    u a ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), u (a + Complex.exp ((θ : ℂ) * Complex.I) • b)

/-- `[def:psh]` Pseudoconvexity: a continuous plurisubharmonic exhaustion exists. -/
def IsPseudoconvex (D : Set (Cn n)) : Prop :=
  IsOpen D ∧ ∃ u : Cn n → ℝ, IsContinuousPSH D u ∧ ∀ c : ℝ, IsCompact {z | z ∈ D ∧ u z ≤ c}

/-- `∂²χ/∂z_j∂z̄_k` of a real test function. -/
noncomputable def ddbarTest (χ : Cn n → ℝ) (j k : Fin n) (x : Cn n) : ℂ :=
  dPartial j (dbarPartial k (fun y => (χ y : ℂ))) x

/-- The antisymmetric extension `η_{jK}` of a constant `(0,q+1)`-form, `|K| = q`. -/
noncomputable def formCoeffExt {q : ℕ} (η : MultiIdx n (q + 1) → ℂ) (j : Fin n)
    (K : MultiIdx n q) : ℂ :=
  if h : j ∈ K.1 then 0
  else wedgeSign K.1 j * η ⟨insert j K.1, by rw [Finset.card_insert_of_notMem h, K.2]⟩

/-- The pairing `⟨H^{[q+1]}_λ η, η⟩(χ)` of the distributional induced Hessian with `χ`. -/
noncomputable def hessPairing {q : ℕ} (lam χ : Cn n → ℝ) (η : MultiIdx n (q + 1) → ℂ) : ℝ :=
  ∫ x, lam x * (∑ K : MultiIdx n q, ∑ j, ∑ k,
    ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re

/-- `H^{[q+1]}_λ ≥ a · Id` in distributions on `U`. -/
def HessGeOn {q : ℕ} (U : Set (Cn n)) (lam a : Cn n → ℝ) : Prop :=
  ∀ (η : MultiIdx n (q + 1) → ℂ) (χ : Cn n → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
    tsupport χ ⊆ U → (∀ x, 0 ≤ χ x) →
      (∫ x, a x * χ x * (∑ I, ‖η I‖ ^ 2)) ≤ hessPairing (q := q) lam χ η

/-- The essential oscillation `osc_D λ = ess sup_D λ - ess inf_D λ`. -/
noncomputable def essOsc (D : Set (Cn n)) (lam : Cn n → ℝ) : ℝ :=
  essSup lam (volume.restrict D) - essInf lam (volume.restrict D)

/-- The `(1,0)`-differential `∂Ψ(z)(v) = ∑_j (∂Ψ/∂z_j)(z) v_j` of a real function `Ψ`
at `z` in direction `v` (paper, §14, (14.1)). -/
noncomputable def dFormReal (Ψ : Cn n → ℝ) (z v : Cn n) : ℂ :=
  ∑ j : Fin n, dPartial j (fun y => (Ψ y : ℂ)) z * v.ofLp j

/-- The complex Hessian (Levi form) `ℒ^Ψ(z;v) = ∑_{j,k} (∂²Ψ/∂z_j∂z̄_k)(z) v_j v̄_k`
of a real function `Ψ` at `z` in direction `v` (paper, §14). -/
noncomputable def leviFormVec (Ψ : Cn n → ℝ) (z v : Cn n) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, (ddbarTest Ψ j k z * v.ofLp j * star (v.ofLp k)).re

/-- The pointwise induced Hessian `ℒ^φ_{q+1}(u)(x) = ∑'_K ∑_{j,k} φ_{j k̄}(x) u_{jK}(x) ū_{kK}(x)`
of a real `C²` weight `φ` on a `(0,q+1)`-form `u` (paper, (1.6), §7.4). -/
noncomputable def leviFormForm {q : ℕ} (φ : Cn n → ℝ) (u : L2Form n (q + 1)) (x : Cn n) : ℝ :=
  let η : MultiIdx n (q + 1) → ℂ := fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x
  ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
    (ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re

/-- The `K`-th coefficient of the interior product `(∂φ) ⌟ u` at `x`:
`∑_j (∂φ/∂z_j)(x) u_{jK}(x)` (paper, §7.4, (7.4)). -/
noncomputable def dPhiContract {q : ℕ} (φ : Cn n → ℝ) (u : L2Form n (q + 1))
    (K : MultiIdx n q) (x : Cn n) : ℂ :=
  let η : MultiIdx n (q + 1) → ℂ := fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x
  ∑ j : Fin n, dPartial j (fun y => (φ y : ℂ)) x * formCoeffExt η j K

end CConvexGromov
