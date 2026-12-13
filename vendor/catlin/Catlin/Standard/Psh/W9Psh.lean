-- Split off the Hessian-independent statements in W9Basic for Lean 4.32.0.
import Catlin.Standard.Psh.W9Basic
import Catlin.Standard.Psh.PshHessian

/-!
# Catlin.Standard.Psh.W9Psh

General `[-\infty, +\infty)` (`EReal`) plurisubharmonicity on open subsets `U ⊆ ℂᴺ` (Hörmander,
*An Introduction to Complex Analysis in Several Variables*, 3rd ed., §1.6 and §2.6):

1. **Intrinsic `EReal` plurisubharmonicity on `U ⊆ ℂᴺ` (`IsERealPshOn`, `IsProperERealPshOn`):**
   upper semicontinuity, `< ⊤`, and the circle sub-mean-value inequality against continuous real
   majorants on `[0, 2π]` along closed complex discs in `U` (Hörmander Def. 1.6.1, Thm. 1.6.3,
   Def. 2.6.1), matching verbatim on `U = Set.univ` the 4-conjunct predicate of
   `Catlin.C83.W9.logPsh` (`Catlin/C83/W9b/LogPsh.lean`).
2. **`C⁰` and `C²` complex Hessian equivalences (`found:W9-psh`(a)):**
   for continuous `u : Cn N → ℝ` on `U`, `CConvexGromov.IsContinuousPSH U u`,
   `IsERealPshOn U (fun z => (u z : EReal))`, and `IsProperERealPshOn U (fun z => (u z : EReal))`
   coincide; for `C²` real `u` on open `U ⊆ ℂᴺ`, all three are equivalent to
   `∀ z ∈ U, ∀ v : Cn N, 0 ≤ (∑ j, ∑ k, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re`
   (`Catlin.C84.IsPshOn U u` and `∀ z ∈ U, (Catlin.DF78.complexHessian u z).PosSemidef`).
3. **Polar-locus identity principle on connected components (`IsOpen U`):**
   for any `φ` satisfying `IsERealPshOn U φ` on open `U ⊆ ℂᴺ`, `{z ∈ U | ∀ᶠ w in 𝓝 z, φ w = ⊥}`
   is clopen in `U`; hence on every connected component `connectedComponentIn U z` (`z ∈ U`),
   either `φ ≡ ⊥` or `φ` is proper plurisubharmonic with `{φ ≠ ⊥}` dense in that component.
4. **Decreasing pointwise limits (`found:W9-psh`(b)):**
   if `φ_seq : ℕ → Cn N → EReal` is a decreasing sequence of plurisubharmonic functions on `U`
   converging pointwise on `U` to `φ` (in particular `φ z = ⨅ m, φ_seq m z`), then `φ` satisfies
   `IsERealPshOn U φ`, and on every connected component of open `U`, either `φ ≡ ⊥` or `φ` is
   proper plurisubharmonic (with `{φ ≠ ⊥}` dense).

This module has zero `Catlin.Cited` imports and serves as the shared `Catlin/Standard/Psh/`
foundation for `found:W9-psh` (`Catlin.Cited.W9Psh`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder Topology
open MeasureTheory Catlin

namespace Catlin.Standard.Psh

section PartA

/-- Hörmander §2.6 (`found:W9-psh`(a), `IsProperERealPshOn` form): a real `C²` function `u` on an
open set `U ⊆ ℂᴺ` satisfies `IsProperERealPshOn U (fun z => (u z : EReal))` iff
`0 ≤ (∑ j, ∑ k, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re` for all `z ∈ U` and `v ∈ ℂᴺ`. -/
theorem isProperERealPshOn_coe_iff_hessian_sum_nonneg {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    IsProperERealPshOn U (fun z => (u z : EReal)) ↔
      ∀ z ∈ U, ∀ v : Cn N,
        0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re := by
  rw [← isContinuousPSH_iff_isProperERealPshOn hu.continuousOn, isContinuousPSH_iff_isPshOn hU hu]
  exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩

/-- Hörmander §2.6 (`found:W9-psh`(a), `IsERealPshOn` form): a real `C²` function `u` on an open
set `U ⊆ ℂᴺ` satisfies `IsERealPshOn U (fun z => (u z : EReal))` iff
`0 ≤ (∑ j, ∑ k, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re` for all `z ∈ U` and `v ∈ ℂᴺ`. -/
theorem isERealPshOn_coe_iff_hessian_sum_nonneg {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    IsERealPshOn U (fun z => (u z : EReal)) ↔
      ∀ z ∈ U, ∀ v : Cn N,
        0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re :=
  isProperERealPshOn_coe_iff_isERealPshOn.symm.trans
    (isProperERealPshOn_coe_iff_hessian_sum_nonneg hU hu)

/-- Hörmander §2.6 (`found:W9-psh`(a), `IsContinuousPSH` form): a real `C²` function `u` on an
open set `U ⊆ ℂᴺ` satisfies `CConvexGromov.IsContinuousPSH U u` iff
`0 ≤ (∑ j, ∑ k, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re` for all `z ∈ U` and `v ∈ ℂᴺ`. -/
theorem isContinuousPSH_iff_hessian_sum_nonneg {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    CConvexGromov.IsContinuousPSH U u ↔
      ∀ z ∈ U, ∀ v : Cn N,
        0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re := by
  rw [isContinuousPSH_iff_isPshOn hU hu]
  exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩

/-- Equivalence between `IsProperERealPshOn U (fun z => (u z : EReal))` and `Catlin.C84.IsPshOn U u`
for real `C²` functions `u` on open `U ⊆ ℂᴺ`. -/
theorem isProperERealPshOn_coe_iff_isPshOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    IsProperERealPshOn U (fun z => (u z : EReal)) ↔ C84.IsPshOn U u :=
  (isContinuousPSH_iff_isProperERealPshOn hu.continuousOn).symm.trans
    (isContinuousPSH_iff_isPshOn hU hu)

/-- Equivalence between `IsProperERealPshOn U (fun z => (u z : EReal))` and
`∀ z ∈ U, (Catlin.DF78.complexHessian u z).PosSemidef` for real `C²` functions `u` on open
`U ⊆ ℂᴺ`. -/
theorem isProperERealPshOn_coe_iff_complexHessian_posSemidef {N : ℕ} {U : Set (Cn N)}
    (hU : IsOpen U) {u : Cn N → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    IsProperERealPshOn U (fun z => (u z : EReal)) ↔
      ∀ z ∈ U, (DF78.complexHessian u z).PosSemidef :=
  (isContinuousPSH_iff_isProperERealPshOn hu.continuousOn).symm.trans
    (isContinuousPSH_iff_complexHessian_posSemidef hU hu)

/-- Global `ℂᴺ` constructor for `IsProperERealPshOn Set.univ` from `ContDiff ℝ 2 u` and
nonnegativity of the complex Hessian quadratic form (`c83:aux:W9-log-psh` Step 2). -/
theorem isProperERealPshOn_univ_of_contDiff_hessian_nonneg {N : ℕ} {u : Cn N → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hhess : ∀ z v : Cn N,
      0 ≤ (∑ j : Fin N, ∑ k : Fin N, dz j (dzbar k (cplx u)) z * v j * conj (v k)).re) :
    IsProperERealPshOn Set.univ (fun z => (u z : EReal)) :=
  (isProperERealPshOn_coe_iff_hessian_sum_nonneg isOpen_univ hu.contDiffOn).mpr fun z _ v =>
    hhess z v

end PartA

section PartB

/-- Combined `C²`-regularization + decreasing-limit pipeline on `ℂᴺ` (`c83:aux:W9-log-psh`
Steps 2–4): if `u_seq : ℕ → Cn N → ℝ` is a sequence of real `C²` functions with nonnegative Levi
form whose `EReal` coercions decrease pointwise to `φ` with `∃ z, φ z ≠ ⊥`, then `φ` satisfies the
4-conjunct `EReal` plurisubharmonicity predicate on `ℂᴺ`. -/
theorem ereal_psh_univ_of_contDiff_antitone_tendsto {N : ℕ}
    {u_seq : ℕ → Cn N → ℝ} {φ : Cn N → EReal}
    (hu : ∀ m : ℕ, ContDiff ℝ 2 (u_seq m))
    (hhess : ∀ (m : ℕ) (z v : Cn N),
      0 ≤ (∑ j : Fin N, ∑ k : Fin N,
        dz j (dzbar k (cplx (u_seq m))) z * v j * conj (v k)).re)
    (hanti : ∀ z : Cn N, Antitone (fun m : ℕ => u_seq m z))
    (hlim : ∀ z : Cn N,
      Filter.Tendsto (fun m : ℕ => (u_seq m z : EReal)) Filter.atTop (nhds (φ z)))
    (hne : ∃ z : Cn N, φ z ≠ ⊥) :
    UpperSemicontinuous φ ∧
      (∀ z : Cn N, φ z < ⊤) ∧
      (∃ z : Cn N, φ z ≠ ⊥) ∧
      ∀ (a b : Cn N) (g : ℝ → ℝ),
        ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) →
        (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (g θ : EReal)) →
        φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal) :=
  ereal_psh_univ_of_antitone_tendsto
    (fun m => (isProperERealPshOn_univ_of_contDiff_hessian_nonneg (hu m) (hhess m)).isERealPshOn)
    (fun z _ _ hmk => EReal.coe_le_coe_iff.mpr (hanti z hmk))
    hlim hne

end PartB

end Catlin.Standard.Psh
