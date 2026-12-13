import Flatness.Walls

/-! Each family of active grid directions gives a normalized finite table.
For damping, the directions with zero second coefficient already satisfy
the strict test. Every remaining row becomes strict for all large powers. -/
noncomputable section
open Filter Finset
namespace Flatness.Local

theorem grid_rows {ι : Type} (D : Finset ι) (a b c : ι → ℝ) :
    ∃ Q : Finset Rows, ∀ T ⊆ D, (∀ i ∈ T, 0 < c i) → ∃ R ∈ Q,
      ∀ u v, inside R u v ↔ ∀ i ∈ T, 2 * (u*a i + v*b i) - c i < 0 := by
  classical
  let row (i : ι) := (2*a i / c i, 2*b i / c i)
  let table (T : Finset ι) := T.image row
  refine ⟨D.powerset.image table, fun T hT hc =>
    ⟨table T, mem_image.mpr ⟨T,mem_powerset.mpr hT,rfl⟩,?_⟩⟩
  intro u v
  unfold inside table
  rw [Finset.forall_mem_image]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  dsimp only [row]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_lt_iff₀ (hc i hi)]
  constructor <;> intro h <;> linarith only [h]

theorem grid_damp {ι : Type} (T : Finset ι) (a b c : ι → ℝ)
    (hb : ∀ i ∈ T, 0 ≤ b i) (h : ∀ i ∈ T, b i = 0 → 2*a i - c i < 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ i ∈ T, 2*(1*a i + (-(N:ℝ))*b i) - c i < 0 := by
  have hrows : ∀ᶠ N : ℕ in atTop, ∀ i ∈ T, 2*(1*a i + (-(N:ℝ))*b i) - c i < 0 := by
    rw [eventually_all_finset]
    intro i hi
    rcases (hb i hi).eq_or_lt with he | hp
    · exact Eventually.of_forall fun _ => by simpa [← he] using h i hi he.symm
    obtain ⟨m,hm⟩ := exists_nat_gt ((a i - c i / 2) / b i)
    filter_upwards [eventually_ge_atTop m] with N hN
    have hlt := (div_lt_iff₀ hp).mp (hm.trans_le (Nat.cast_le.mpr hN))
    linarith only [hlt]
  exact ((eventually_gt_atTop 0).and hrows).exists

end Flatness.Local
