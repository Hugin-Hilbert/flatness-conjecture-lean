import Flatness.Bounds
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.Analysis.Mahler.MainTheorem

/-! The volume product in the width proof, using the symmetric Mahler
inequality in exactly the same lattice coordinates. -/
open MeasureTheory Real Set
noncomputable section
namespace Flatness

/-- The symmetric volume product used in Section 1, only for positive volume. -/
def VolumeProduct : Prop :=
  ∀ d : ℕ, 0 < d → ∀ U : Set (V d), IsCompact U → Convex ℝ U →
    (∀ x ∈ U, -x ∈ U) → 0 < (volume U).toReal →
    π^d / d.factorial ≤ (volume U).toReal * (volume (polar U)).toReal

theorem polar_eq_coordinatePolar {d : ℕ} (U : Set (V d)) :
    polar U = OAI.SymmetricMahler.coordinatePolar U := by
  ext y
  simp only [polar, OAI.SymmetricMahler.coordinatePolar, Set.mem_setOf_eq]
  simp_rw [mul_comm (y _)]

theorem volume_product : VolumeProduct := by
  intro d hd U hU hconv hsym hvol
  have hint : (interior U).Nonempty := by
    by_contra h
    have hsub : U ⊆ frontier U := by
      rw [frontier, not_nonempty_iff_eq_empty.mp h, sdiff_empty]
      exact subset_closure
    have hz := measure_mono_null hsub (hconv.addHaar_frontier volume)
    simp [hz] at hvol
  rw [polar_eq_coordinatePolar]
  exact (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ pi_pos.le pi_lt_four.le d) (Nat.cast_nonneg _)).trans
    (OAI.SymmetricMahler.symmetric_mahler hd hU hconv hsym hint)

end Flatness
