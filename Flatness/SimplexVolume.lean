import Flatness.Simplex
import Mathlib.Data.Fin.Tuple.Sort

/-! The lower volume bound d! vol(Δ) ≥ 1 from the d! orderings of the cube.
Only the covering direction is needed. Boundaries can overlap. -/
noncomputable section
open MeasureTheory
namespace Flatness

def unitSimplex (d : ℕ) : Set (V d) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

variable {d : ℕ}

private def staircase (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if j ≤ i then 1 else 0

private def stairs (σ : Equiv.Perm (Fin d)) :=
  Matrix.toLin' ((staircase d).submatrix σ id)

private lemma stairs_det (σ : Equiv.Perm (Fin d)) :
    |LinearMap.det (stairs σ)| = 1 := by
  have ht : (staircase d).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    simp [staircase,not_le.mpr hij]
  have he : (staircase d).det = 1 := by
    rw [Matrix.det_of_lowerTriangular _ ht]
    simp [staircase]
  rw [stairs, ← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin', Matrix.det_permute, he]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

private lemma partial_sums (f : ℕ → ℝ) (i : Fin d) :
    (∑ j : Fin d, if j ≤ i then f (j.val+1) - f j.val else 0) = f (i.val+1) - f 0 := by
  let g (j : ℕ) := if j ≤ i.val then f (j+1) - f j else 0
  change ∑ j : Fin d, g j.val = _
  rw [Fin.sum_univ_eq_sum_range g, ← Finset.sum_range_add_sum_Ico g i.isLt]
  have hz : ∑ k ∈ Finset.Ico (i.val+1) d, g k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    simp [g, show ¬ k ≤ i.val by omega]
  rw [hz, add_zero, ← Finset.sum_range_sub f]
  exact Finset.sum_congr rfl fun j hj => if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

private lemma cover_cube : Set.Icc (0 : V d) 1 ⊆
    ⋃ σ : Equiv.Perm (Fin d), stairs σ '' unitSimplex d := by
  intro y hy
  let σ := Tuple.sort y
  have hmono : Monotone (y ∘ σ) := Tuple.monotone_sort y
  let f : ℕ → ℝ
    | 0 => 0
    | i+1 => if h : i < d then y (σ ⟨i,h⟩) else 1
  have hf (i : Fin d) : f (i.val+1) = y (σ i) := by simp [f,i.isLt]
  let x (i : Fin d) := f (i.val+1) - f i.val
  refine Set.mem_iUnion.mpr ⟨σ.symm,x,⟨?_,?_⟩,?_⟩
  · intro i
    unfold x
    rw [hf, sub_nonneg]
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact hy.1 _
    | succ i =>
      rw [show f (i+1) = _ from hf ⟨i,by omega⟩]
      exact hmono (by simp [Fin.le_def])
  · change ∑ j : Fin d, (f (j.val+1) - f j.val) ≤ 1
    rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j), Finset.sum_range_sub]
    have hfd : f d ≤ 1 := by
      generalize he : d = k
      cases k with
      | zero => simp [f]
      | succ k =>
        simp only [f, dif_pos (show k < d by omega)]
        exact hy.2 _
    simpa [show f 0 = 0 from rfl] using hfd
  · ext i
    simp only [stairs, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      staircase, Matrix.of_apply, id_eq, ite_mul, one_mul, zero_mul, x]
    rw [partial_sums, hf, Equiv.apply_symm_apply]
    simp [f]

theorem simplex_volume_lower (d : ℕ) :
    1 ≤ (d.factorial : ENNReal) * volume (unitSimplex d) := by
  have hc : volume (Set.Icc (0:V d) 1) = 1 := by simp [Real.volume_Icc_pi]
  calc
    _ = volume (Set.Icc (0:V d) 1) := hc.symm
    _ ≤ _ := measure_mono (cover_cube (d := d))
    _ ≤ _ := measure_iUnion_fintype_le _ _
    _ = _ := by simp [Measure.addHaar_image_linearMap, stairs_det, Fintype.card_perm]

end Flatness
