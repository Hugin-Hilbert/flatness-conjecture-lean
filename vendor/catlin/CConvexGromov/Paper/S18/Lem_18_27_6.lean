import CConvexGromov.Standard.KohnNirenberg.Basic
import CConvexGromov.Standard.KohnNirenberg.Cover


set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finite cover of the closure by an interior cutoff and small boundary cutoffs, node 18.27.6
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace

/-- For a bounded open set `D` and radii `r p > 0` at the boundary points, there are a test
function `χ₀` in `D` and finitely many boundary points `p` with test functions `χ p` in
`B(p, r p)` such that `χ₀ + ∑ χ p = 1` on `D`. -/
theorem lem_18_27_6 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (r : Cn n → ℝ) (hr : ∀ p ∈ frontier D, 0 < r p) :
    ∃ (χ₀ : Cn n → ℂ) (s : Finset (Cn n)) (χ : Cn n → Cn n → ℂ),
      IsTestFn D χ₀ ∧ (∀ p ∈ s, p ∈ frontier D ∧ IsTestFn (Metric.ball p (r p)) (χ p)) ∧
      ∀ x ∈ D, χ₀ x + ∑ p ∈ s, χ p x = 1 := by
  classical
  -- positive radii everywhere
  let r' : Cn n → ℝ := fun p => if p ∈ frontier D then r p else 1
  have hr' : ∀ p, 0 < r' p := by
    intro p
    by_cases hp : p ∈ frontier D
    · simp only [r', if_pos hp]; exact hr p hp
    · simp only [r', if_neg hp]; exact one_pos
  have hr'eq : ∀ p ∈ frontier D, r' p = r p := fun p hp => by simp only [r', if_pos hp]
  have hcl : IsCompact (closure D) := hb.isCompact_closure
  have hfr : IsCompact (frontier D) :=
    hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s, hsfr, hcov⟩ := hfr.elim_nhds_subcover (fun p => Metric.ball p (r' p / 2))
    (fun p _ => Metric.ball_mem_nhds p (half_pos (hr' p)))
  obtain ⟨χ, π, hχ, hπ, hsum, hzero⟩ := exists_bump_family s r' fun p _ => hr' p
  let W : Set (Cn n) := ⋃ p ∈ s, Metric.ball p (r' p / 2)
  have hW : IsOpen W := isOpen_biUnion fun p _ => Metric.isOpen_ball
  have hKc : IsCompact (closure D \ W) := hcl.diff hW
  have hKD : closure D \ W ⊆ D := by
    intro x hx
    by_contra hxD
    have hxf : x ∈ frontier D := by
      rw [frontier, hD.interior_eq]
      exact ⟨hx.1, hxD⟩
    exact hx.2 (hcov hxf)
  obtain ⟨θ, hθ, hθ1⟩ := exists_isTestFn_eq_one hKc hD hKD
  refine ⟨fun x => θ x * π x, s, χ, isTestFn_mul_contDiff hθ hπ, fun p hp => ⟨hsfr p hp, ?_⟩, ?_⟩
  · rw [← hr'eq p (hsfr p hp)]
    exact hχ p hp
  · intro x hx
    change θ x * π x + ∑ p ∈ s, χ p x = 1
    by_cases hxW : x ∈ W
    · obtain ⟨p, hp, hxp⟩ : ∃ p ∈ s, x ∈ Metric.ball p (r' p / 2) := by
        simpa [W] using hxW
      have h := hsum x
      rw [hzero p hp x hxp, zero_add] at h
      rw [hzero p hp x hxp, mul_zero, zero_add]
      exact h
    · rw [hθ1 x ⟨subset_closure hx, hxW⟩, one_mul]
      exact hsum x

end CConvexGromov.Paper
