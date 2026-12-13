/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

-- Adapted for Lean 4.32.0. See vendor/cslib/README.md.

import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Module Metric MeasureTheory

open ZLattice

namespace Cslib.ForMathlib.ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Minkowski's first theorem for closed balls: if the closed ball of radius `r` has measure at
least `2ⁿ` times the covolume of `L`, then `L` has a nonzero vector of norm at most `r`. -/
theorem exists_ne_zero_mem_norm_le [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ}
    (h : ENNReal.ofReal (covolume L μ) * 2 ^ finrank ℝ E ≤ μ (closedBall 0 r)) :
    ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ≤ r := by
  let b := Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b μ
  have hμF : μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) = ENNReal.ofReal (covolume L μ) := by
    rw [covolume_eq_measure_fundamentalDomain L μ hF, measureReal_def, ENNReal.ofReal_toReal]
    exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  obtain ⟨⟨v, hv⟩, hv0, hvr⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (L := L.toAddSubgroup) hF (fun x hx => by simpa using hx) (convex_closedBall 0 r)
    (isCompact_closedBall 0 r) (hμF ▸ h)
  exact ⟨v, hv, by simpa using hv0, by simpa using hvr⟩

end Cslib.ForMathlib.ZLattice

namespace ZLattice

section Minkowski

/-- Minkowski's bound in the supremum norm: a full-rank lattice in `ℝⁿ`, `n ≥ 1`, has a nonzero
vector of supremum norm at most `det(L)^{1/n}`. -/
theorem exists_ne_zero_mem_norm_le_covolume_rpow {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ≤ covolume L ^ ((Fintype.card ι : ℝ)⁻¹) := by
  refine Cslib.ForMathlib.ZLattice.exists_ne_zero_mem_norm_le L volume (le_of_eq ?_)
  have hc := (covolume_pos L volume).le
  have hn : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  rw [Real.volume_pi_closedBall _ (Real.rpow_nonneg hc _), mul_pow,
    Real.rpow_inv_natCast_pow hc hn, Module.finrank_fintype_fun_eq_card, mul_comm,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

end Minkowski
end ZLattice
