import CConvexGromov.Paper.S18.Lem_18_18_5

namespace CConvexGromov.Paper

open CConvexGromov.Standard.SignedDistance
open Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

/-- `[lem:R-balls]` Uniform two-sided balls: for a bounded open set with `C^k` boundary
(`k ≥ 2`) in a finite-dimensional real inner product space there are `r > 0` and `L` with
`r * L < 1` such that every boundary point `p` has a local defining function `ρ` and a ball
`ball p δ` on which the normalised gradient of `ρ` is an outer normal of radius `r` at every
boundary point and has derivative of norm at most `L` (the curvature bound). -/
theorem lem_18_17 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k)
    (hC : ∀ p ∈ frontier Ω, ∃ ρ : F → ℝ, IsLocalDefFun k Ω p ρ) :
    ∃ r L : ℝ, 0 < r ∧ r * L < 1 ∧
      ∀ p ∈ frontier Ω, ∃ (ρ : F → ℝ) (δ : ℝ), LocalData k Ω r L p ρ δ := by
  have hcpt : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  choose! ρ hρ using hC
  have H := fun p (hp : p ∈ frontier Ω) => lem_18_18_5 hΩ hk (hρ p hp)
  choose! δ hδ r₀ hr₀ L₀ hL₀ hdata using H
  obtain ⟨t, htf, hcov⟩ := hcpt.elim_nhds_subcover (fun p => ball p (δ p))
    (fun p hp => ball_mem_nhds p (hδ p hp))
  obtain ⟨Lm, hLmd⟩ : ∃ Lm, Lm = ∑ i ∈ t, L₀ i := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = ∑ i ∈ t, (r₀ i)⁻¹ := ⟨_, rfl⟩
  have hLm : ∀ i ∈ t, L₀ i ≤ Lm := fun i hi =>
    hLmd ▸ Finset.single_le_sum (fun j hj => hL₀ j (htf j hj)) hi
  have hS : ∀ i ∈ t, (r₀ i)⁻¹ ≤ S := fun i hi =>
    hSd ▸ Finset.single_le_sum (f := fun i => (r₀ i)⁻¹)
      (fun j hj => (inv_pos.2 (hr₀ j (htf j hj))).le) hi
  have hLm0 : 0 ≤ Lm := hLmd ▸ Finset.sum_nonneg fun j hj => hL₀ j (htf j hj)
  have hS0 : 0 ≤ S := hSd ▸ Finset.sum_nonneg fun j hj => (inv_pos.2 (hr₀ j (htf j hj))).le
  have hpos : 0 < S + Lm + 1 := by linarith
  refine ⟨(S + Lm + 1)⁻¹, Lm, inv_pos.2 hpos, ?_, ?_⟩
  · rw [inv_mul_lt_iff₀ hpos]
    linarith
  · intro p hp
    obtain ⟨i, hi, hpi⟩ : ∃ i ∈ t, p ∈ ball i (δ i) := by simpa using hcov hp
    refine ⟨ρ i, δ i, hdata i (htf i hi) p hpi _ (inv_pos.2 hpos) ?_ Lm (hLm i hi)⟩
    rw [inv_le_comm₀ hpos (hr₀ i (htf i hi))]
    linarith [hS i hi]

end CConvexGromov.Paper

