import Flatness.Growth
import Flatness.Comparison
import Flatness.LRRConstants

/-! The Euclidean order-of-growth proof, in lattice basis coordinates and
in the orthogonal projection notation of Letwin, Reis and Rothvoss. -/
noncomputable section
open Real Filter Asymptotics
namespace Flatness

namespace Elementary

theorem rank {n : ℕ} (hn : 0 < n) {K : Set (V n)} (hK : Body K) :
    largest K ≤ radius K ∧ radius K ≤ 3 * exp 1 ^ 2 * rankSum n (coeff (profile K)) :=
  rank_bound hn hK

theorem unconditional {n : ℕ} (hn : 0 < n) :
    ((harmonic n : ℝ) ≤ C_KL n ∧ C_KL n ≤ 3 * exp 1 ^ 3 * (harmonic n : ℝ)) ∧
    ((n : ℝ) ≤ Flt n ∧ Flt n ≤ 24 * exp 1 ^ 2 / π * n) :=
  ⟨subspace_orders hn,classic_orders hn⟩

theorem growth :
    (C_KL =Θ[atTop] (fun n : ℕ => log (2 * n : ℝ))) ∧
    (Flt =Θ[atTop] (fun n : ℕ => (n : ℝ))) :=
  ⟨subspace_growth,classic_growth⟩

end Elementary

namespace LRR
variable {n : ℕ} {K : Set (Space n)}

/-- The projection bound for every lattice basis and every convex body. -/
theorem rank (hn : 0 < n) (B : BasisMap n) (hK : ConvexBody K) :
    R_star B K ≤ mu B K ∧
    mu B K ≤ 3 * exp 1 ^ 2 * rankSum n (coeff (R_d B K)) := by
  rw [largest_eq B hK, mu_eq, profile_eq B hK]
  exact Elementary.rank hn ((body_iff B _).mp hK)

theorem subspace (hn : 0 < n) (B : BasisMap n) (hK : ConvexBody K) :
    mu B K ≤ 3 * exp 1 ^ 3 * (harmonic n : ℝ) * R_star B K := by
  rw [largest_eq B hK, mu_eq]
  exact subspace_bound_of_rank (rank_bound hn ((body_iff B _).mp hK)).2

theorem flatness (hn : 0 < n) (B : BasisMap n) (hK : ConvexBody K)
    (hf : LatticeFree B K) : width B K ≤ 24 * exp 1 ^ 2 / π * n :=
  (le_csSup ⟨_,hollowWidths_bounded hn⟩ (width_mem hn B hK hf)).trans (classic_orders hn).2

theorem constants (hn : 0 < n) :
    ((harmonic n : ℝ) ≤ sSup (ratios n) ∧
      sSup (ratios n) ≤ 3 * exp 1 ^ 3 * (harmonic n : ℝ)) ∧
    ((n : ℝ) ≤ sSup (widths n) ∧ sSup (widths n) ≤ 24 * exp 1 ^ 2 / π * n) := by
  rw [subspace_constant hn,flatness_constant hn]
  exact Elementary.unconditional hn

/-- Orders of the suprema over all full-rank lattices. -/
theorem growth :
    ((fun n => sSup (ratios n)) =Θ[atTop] (fun n : ℕ => log (2 * n : ℝ))) ∧
    ((fun n => sSup (widths n)) =Θ[atTop] (fun n : ℕ => (n : ℝ))) := by
  have h₁ : (fun n => sSup (ratios n)) =ᶠ[atTop] C_KL :=
    (eventually_gt_atTop 0).mono fun _ hn => subspace_constant hn
  have h₂ : (fun n => sSup (widths n)) =ᶠ[atTop] Flt :=
    (eventually_gt_atTop 0).mono fun _ hn => flatness_constant hn
  exact ⟨h₁.trans_isTheta subspace_growth,h₂.trans_isTheta classic_growth⟩

end LRR
end Flatness
