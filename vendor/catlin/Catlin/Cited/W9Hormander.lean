-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import Catlin.Standard.DbarTheory.W9Hormander
import Catlin.Core.Domain
import Catlin.Standard.DbarTheory.Hormander.LimitSolve

/-!
# Catlin.Cited.W9Hormander

Foundational result `found:W9-hormander` (Chapter W9 Foundations, Hörmander *An Introduction to
Complex Analysis in Several Variables*, 3rd ed., Theorem 4.4.2):

* `Catlin.Cited.w9Hormander`: on any pseudoconvex open set `Ω ⊆ ℂⁿ` (`Catlin.IsPseudoconvex Ω`)
  and plurisubharmonic function `φ : ℂⁿ → [-∞, +∞)` on `Ω` (`Standard.Psh.IsERealPshOn Ω φ`),
  for `0 ≤ p ≤ n`, `0 ≤ q < n`, and any `f ∈ L²_{(p, q + 1)}(Ω, e^{-φ} dλ)` with `∂̄ f = 0`
  distributionally on `Ω`, there exists `u ∈ L²_{(p, q), loc}(Ω)` with `∂̄ u = f`
  distributionally on `Ω` and
  `∫⁻_Ω |u|² (1 + |z|²)^{-2} e^{-φ} dλ ≤ ∫⁻_Ω |f|² e^{-φ} dλ`.
* `Catlin.Cited.w9Hormander_zero_deg` gives the scalar solution for singular `EReal` weights.

The proof uses `Catlin.Standard.DbarTheory.Hormander.LimitSolve.hormander_ereal_full`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open MeasureTheory Catlin
open Catlin.Standard.DbarTheory.Hormander

namespace Catlin.Cited

/-- [found:W9-hormander] Hörmander's `L²` existence theorem (Hörmander, *An Introduction to
Complex Analysis in Several Variables*, 3rd ed., Theorem 4.4.2): let `Ω ⊆ ℂⁿ` be a
pseudoconvex open set (`Catlin.IsPseudoconvex Ω`) and `φ : ℂⁿ → EReal` a plurisubharmonic
function on `Ω` (`Standard.Psh.IsERealPshOn Ω φ`). For `0 ≤ p ≤ n`, `0 ≤ q ≤ n - 1` (`q < n`),
and every `f ∈ L²_{(p, q + 1)}(Ω, φ)` (`MemWeightedL2Form Ω φ f`) with `∂̄ f = 0` in the sense
of distributions (`IsDistributionalDbar Ω f 0`), there is `u ∈ L²_{(p, q), loc}(Ω)`
(`MemEuclidL2LocForm Ω u`) with `∂̄ u = f` in the sense of distributions
(`IsDistributionalDbar Ω u f`) and
`∫_Ω |u|² e^{-φ} (1 + |z|²)⁻² dλ ≤ ∫_Ω |f|² e^{-φ} dλ`. -/
theorem w9Hormander {n p q : ℕ} {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    (hp : p ≤ n) (hq : q < n)
    {f : PQForm n p (q + 1)}
    (hf_l2 : MemWeightedL2Form Ω φ f)
    (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm Ω u ∧
      IsDistributionalDbar Ω u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) :=
  Catlin.Standard.DbarTheory.Hormander.LimitSolve.hormander_ereal_full hΩ hφ hp hq hf_l2 hf_dbar

/-- Scalar `(0, 0)` specialization of `w9Hormander` for singular `EReal` weights
(`c83:aux:W9-holo-h` Step 10): given `∂̄ f = 0` for `f ∈ L²_{(0, 1)}(Ω, φ)`, produces
`θ ∈ L²_{loc}(Ω)` with `∫_Ω f_j ψ = -∫_Ω θ ∂̄_j ψ` for every `j : Fin n` and `ψ ∈ C_c^∞(Ω)`
and `∫⁻_Ω |θ|² (1 + |z|²)⁻² e^{-φ} dλ ≤ ∫⁻_Ω |f|² e^{-φ} dλ`. -/
theorem w9Hormander_zero_deg {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    {f : PQForm n 0 1}
    (hf_l2 : MemWeightedL2Form Ω φ f)
    (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ θ : Cn n → ℂ,
      AEStronglyMeasurable θ (volume.restrict Ω) ∧
      (∀ K : Set (Cn n), IsCompact K → K ⊆ Ω → IntegrableOn (fun z => ‖θ z‖ ^ 2) K volume) ∧
      (∀ (j : Fin n) (ψ : Cn n → ℂ), CConvexGromov.IsTestFn Ω ψ →
        (∫ z in Ω, PQForm.coeff f default ⟨{j}, Finset.card_singleton j⟩ z * ψ z) =
          -∫ z in Ω, θ z * dzbar j ψ z) ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) := by
  obtain ⟨u, hu_loc, hu_dbar, hle⟩ := w9Hormander hΩ hφ (Nat.zero_le n) hn hf_l2 hf_dbar
  let θ : Cn n → ℂ := PQForm.coeff u default default
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · have hproj : Continuous (fun v : FormFiber n 0 0 => FormFiber.coeff v default default) :=
      PiLp.continuous_apply 2 (fun _ => ℂ) (default, default)
    exact hproj.comp_aestronglyMeasurable hu_loc.1
  · intro K hK_comp hK_sub
    have hnorm : (fun z => ‖θ z‖ ^ 2) = fun z => ‖u z‖ ^ 2 := by
      ext z
      rw [norm_zero_zero_form_apply u z]
    rw [hnorm]
    exact hu_loc.2 K hK_comp hK_sub
  · intro j ψ hψ
    let J : MultiIdx n 1 := ⟨{j}, Finset.card_singleton j⟩
    have hd := hu_dbar default J ψ hψ
    have hkos : koszulSign 0 = 1 := by simp [koszulSign]
    have hJ : J.1.attach = {⟨j, Finset.mem_singleton_self j⟩} := by
      ext ⟨x, hx⟩
      simp [J] at hx ⊢
      exact hx
    have hws : wedgeSign J.1 j = 1 := by
      have hempty : ({x ∈ ({j} : Finset (Fin n)) | x < j} : Finset (Fin n)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (by simp)
      simp [wedgeSign, CConvexGromov.wedgeSign, J, hempty]
    have herase : MultiIdx.erase J j (Finset.mem_singleton_self j) = default :=
      Subsingleton.elim _ _
    rw [hd, hkos, one_mul, hJ, Finset.sum_singleton, hws, one_mul, herase]
  · refine le_trans (le_of_eq ?_) hle
    congr 1
    ext z
    rw [norm_zero_zero_form_apply u z]

end Catlin.Cited
