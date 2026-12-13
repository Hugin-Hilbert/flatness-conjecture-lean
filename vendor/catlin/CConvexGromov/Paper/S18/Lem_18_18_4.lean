import CConvexGromov.Standard.SignedDistance.Basic

namespace CConvexGromov.Paper

open CConvexGromov.Standard.SignedDistance
open Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

/-- `[lem:R-foot]` If every boundary point has two-sided tangent balls of radius `r`, then every
point `x` is `p + sdist Ω x • ν` for a nearest boundary point `p` and its outer normal `ν`. -/
theorem lem_18_18_4 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} {r : ℝ} (hr : 0 < r)
    (hN : ∀ p ∈ frontier Ω, ∃ ν, IsOuterNormal Ω p ν r) (hne : (frontier Ω).Nonempty) (x : F) :
    ∃ p ∈ frontier Ω, ∃ ν, IsOuterNormal Ω p ν r ∧ x = p + sdist Ω x • ν := by
  obtain ⟨p, hp, hd⟩ := isClosed_frontier.exists_infDist_eq_dist hne x
  obtain ⟨ν, hν⟩ := hN p hp
  refine ⟨p, hp, ν, hν, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = infDist x (frontier Ω) := ⟨_, rfl⟩
  rw [← hs] at hd
  have hnear : ∀ w ∈ frontier Ω, s ≤ dist x w := fun w hw => hs ▸ infDist_le_dist_of_mem hw
  have hs0 : 0 ≤ s := hs ▸ infDist_nonneg
  rcases hs0.eq_or_lt with h0 | hpos
  · have hxp : x = p := dist_eq_zero.1 (by rw [← hd, ← h0])
    have hsd : sdist Ω x = 0 := by
      have := abs_sdist Ω x
      rw [← hs, ← h0] at this
      exact abs_eq_zero.1 this
    rw [hsd, zero_smul, add_zero]
    exact hxp
  by_cases hx : x ∈ closure Ω
  · have hdis : Disjoint (ball x s) (ball (p + r • ν) r) := by
      refine Set.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨w, hw, hwf⟩ := exists_mem_segment_frontier hx (hν.2.1 hz')
      have hwb : w ∈ ball x s := (convex_ball x s).segment_subset (mem_ball_self hpos) hz hw
      rw [mem_ball, dist_comm] at hwb
      exact absurd (hnear w hwf) (not_le.2 hwb)
    have hdd := (disjoint_ball_ball_iff hpos hr).1 hdis
    have e : dist x (p + r • ν) = ‖(p - x) + r • ν‖ := by
      rw [dist_comm, dist_eq_norm]
      congr 1
      abel
    have hpx : ‖p - x‖ = s := by rw [← dist_eq_norm, dist_comm, ← hd]
    have key := eq_norm_smul_of_le_norm_add hν.1 hr (u := p - x) (by rw [hpx, ← e]; exact hdd)
    rw [hpx] at key
    rw [sdist_of_mem hx, ← hs, neg_smul, ← key]
    abel
  · have hdis : Disjoint (ball x s) (ball (p - r • ν) r) := by
      refine Set.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨w, hw, hwf⟩ := exists_mem_segment_frontier (subset_closure (hν.2.2 hz')) hx
      have hwb : w ∈ ball x s := (convex_ball x s).segment_subset hz (mem_ball_self hpos) hw
      rw [mem_ball, dist_comm] at hwb
      exact absurd (hnear w hwf) (not_le.2 hwb)
    have hdd := (disjoint_ball_ball_iff hpos hr).1 hdis
    have e : dist x (p - r • ν) = ‖(x - p) + r • ν‖ := by
      rw [dist_eq_norm]
      congr 1
      abel
    have hxp : ‖x - p‖ = s := by rw [← dist_eq_norm, ← hd]
    have key := eq_norm_smul_of_le_norm_add hν.1 hr (u := x - p) (by rw [hxp, ← e]; exact hdd)
    rw [hxp] at key
    rw [sdist_of_notMem hx, ← hs, ← key]
    abel

end CConvexGromov.Paper

