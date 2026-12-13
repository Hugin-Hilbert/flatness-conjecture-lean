import Catlin.Core.Domain
import CConvexGromov.Foundations.API.Psh

/-! The ambient domains used by the weighted estimates. An affine pullback
of a pseudoconvex domain is exhausted by taking the maximum with an
exhaustion of the whole space. -/
noncomputable section
namespace Flatness.Local
open Catlin Set
variable {n d : ℕ}

theorem psh_univ (n : ℕ) : Catlin.IsPseudoconvex (Set.univ : Set (Cn n)) :=
  CConvexGromov.isPseudoconvex_univ n

lemma psh_cont_preimage (f : Cn n →L[ℂ] Cn d) (a : Cn d) {U : Set (Cn d)}
    {u : Cn d → ℝ} (hu : CConvexGromov.IsContinuousPSH U u) :
    CConvexGromov.IsContinuousPSH {z | f z + a ∈ U} (fun z => u (f z + a)) := by
  refine ⟨hu.1.comp (f.continuous.add continuous_const).continuousOn (fun _ h => h), ?_⟩
  intro x y h
  have he (t : ℂ) : f (x + t • y) + a = f x + a + t • f y := by
    rw [map_add, map_smul, add_right_comm]
  have h' : ∀ t : ℂ, ‖t‖ ≤ 1 → f x + a + t • f y ∈ U := by
    intro t ht
    rw [← he]
    exact h t ht
  simp_rw [he]
  exact hu.2 _ _ h'

theorem psh_preimage (f : Cn n →L[ℂ] Cn d) (a : Cn d) {U : Set (Cn d)}
    (hs : Catlin.IsPseudoconvex U) : Catlin.IsPseudoconvex {z | f z + a ∈ U} := by
  obtain ⟨ho,u,hu,hc⟩ := hs
  obtain ⟨_,v,hv,hk⟩ := psh_univ n
  have he : Continuous (fun z => f z + a) := f.continuous.add continuous_const
  refine ⟨ho.preimage he, fun z => max (v z) (u (f z + a)),
    (hv.mono (subset_univ _)).max (psh_cont_preimage f a hu), fun c => ?_⟩
  have hset : {z | z ∈ {z | f z + a ∈ U} ∧ max (v z) (u (f z + a)) ≤ c} =
      {z | z ∈ (univ : Set (Cn n)) ∧ v z ≤ c} ∩
        (fun z => f z + a) ⁻¹' {w | w ∈ U ∧ u w ≤ c} := by
    ext z
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_univ, true_and, max_le_iff]
    tauto
  rw [hset]
  exact (hk c).inter_right ((hc c).isClosed.preimage he)

theorem psh_ball (x : Cn n) {r : ℝ} (hr : 0 < r) :
    Catlin.IsPseudoconvex (Metric.ball x r) := by
  let f := (r : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Cn n)
  have hset : Metric.ball x r = {z | f z + -f x ∈ Metric.ball 0 1} := by
    ext z
    simp only [mem_setOf_eq, Metric.mem_ball, dist_eq_norm, sub_zero, ← sub_eq_add_neg, ← map_sub]
    rw [show f (z-x) = (r:ℂ)⁻¹ • (z-x) from rfl, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
  rw [hset]
  exact psh_preimage f (-f x) (CConvexGromov.ball_isPseudoconvex n)

end Flatness.Local
