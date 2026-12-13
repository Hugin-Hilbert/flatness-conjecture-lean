import CConvexGromov.Standard.SignedDistance.Basic

namespace CConvexGromov.Paper

open CConvexGromov.Standard.SignedDistance
open Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

/-- `[lem:R-sdist-lipschitz]` The signed distance to the boundary of any set in a real inner
product space is `1`-Lipschitz. -/
theorem lem_18_18_1 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (Ω : Set F) :
    LipschitzWith 1 (sdist Ω) := by
  have key : ∀ x y : F, x ∈ closure Ω → y ∉ closure Ω →
      infDist x (frontier Ω) + infDist y (frontier Ω) ≤ dist x y := by
    intro x y hx hy
    obtain ⟨z, hz, hzf⟩ := exists_mem_segment_frontier hx hy
    have h0 := dist_add_dist_of_mem_segment hz
    have h1 := infDist_le_dist_of_mem (x := x) hzf
    have h2 := infDist_le_dist_of_mem (x := y) hzf
    rw [dist_comm y z] at h2
    linarith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have hx1 := infDist_le_infDist_add_dist (s := frontier Ω) (x := x) (y := y)
  have hx2 := infDist_le_infDist_add_dist (s := frontier Ω) (x := y) (y := x)
  rw [dist_comm y x] at hx2
  have hnx := infDist_nonneg (x := x) (s := frontier Ω)
  have hny := infDist_nonneg (x := y) (s := frontier Ω)
  by_cases hx : x ∈ closure Ω <;> by_cases hy : y ∈ closure Ω
  · rw [sdist_of_mem hx, sdist_of_mem hy]
    constructor <;> linarith
  · have := key x y hx hy
    rw [sdist_of_mem hx, sdist_of_notMem hy]
    constructor <;> linarith
  · have := key y x hy hx
    rw [dist_comm y x] at this
    rw [sdist_of_notMem hx, sdist_of_mem hy]
    constructor <;> linarith
  · rw [sdist_of_notMem hx, sdist_of_notMem hy]
    constructor <;> linarith

end CConvexGromov.Paper

