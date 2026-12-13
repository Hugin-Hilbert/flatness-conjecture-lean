import CConvexGromov.Paper.S18.Lem_18_17
import CConvexGromov.Paper.S18.Lem_18_18_3
import CConvexGromov.Paper.S18.Lem_18_18_4
import CConvexGromov.Paper.S18.Lem_18_18_7

namespace CConvexGromov.Paper

open CConvexGromov.Standard.SignedDistance
open Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

/-- `[lem:R-abstract]` Regularity of the signed distance in a finite-dimensional real inner
product space: for a bounded open set `Ω` with `C^k` boundary (`k : ℕ∞`, `k ≥ 2`) there are
`r > 0` and a unit normal field `ν` on `frontier Ω` such that, for `p ∈ frontier Ω` and
`|t| < r`, the signed distance of `p + t ν(p)` is `t`, it is `C^k` at that point and its
derivative there is `⟪ν(p), ·⟫`; and every point `x` is `p + sdist Ω x • ν(p)` for some
`p ∈ frontier Ω` (when `frontier Ω` is nonempty). -/
theorem lem_18_18_8 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (k : ℕ∞) (hk : 2 ≤ k)
    (hC : ∀ p ∈ frontier Ω, ∃ ρ : F → ℝ, IsLocalDefFun (k : WithTop ℕ∞) Ω p ρ) :
    ∃ r : ℝ, 0 < r ∧ ∃ ν : F → F,
      (∀ p ∈ frontier Ω, ‖ν p‖ = 1 ∧ ∀ t : ℝ, |t| < r →
        sdist Ω (p + t • ν p) = t ∧
        ContDiffAt ℝ (k : WithTop ℕ∞) (sdist Ω) (p + t • ν p) ∧
        fderiv ℝ (sdist Ω) (p + t • ν p) = innerSL ℝ (ν p)) ∧
      ((frontier Ω).Nonempty → ∀ x : F, ∃ p ∈ frontier Ω, x = p + sdist Ω x • ν p) := by
  have hk' : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) :=
    (WithTop.coe_le_coe.2 hk : ((2 : ℕ∞) : WithTop ℕ∞) ≤ k)
  obtain ⟨r, L, hr, hrL, hloc⟩ := lem_18_17 hΩ hb hk' hC
  have hN : ∀ p ∈ frontier Ω, ∃ ν, IsOuterNormal Ω p ν r := fun p hp => by
    obtain ⟨ρ, δ, hD⟩ := hloc p hp
    exact ⟨_, hD.isOuterNormal p (mem_ball_self hD.pos) hp⟩
  choose! ν hν using hN
  refine ⟨r, hr, ν, ?_, ?_⟩
  · intro p hp
    refine ⟨(hν p hp).1, fun t ht => ?_⟩
    obtain ⟨ρ, δ, hD⟩ := hloc p hp
    have hνρ : unitGrad ρ p = ν p :=
      lem_18_18_3 hr hr (hD.isOuterNormal p (mem_ball_self hD.pos) hp) (hν p hp)
    refine ⟨lem_18_18_2 hΩ hp (hν p hp) ht, ?_, ?_⟩
    · rw [← hνρ]
      induction k using ENat.recTopCoe with
      | top =>
        rw [show ((⊤ : ℕ∞) : WithTop ℕ∞) = ∞ from rfl, contDiffAt_infty]
        intro j
        have h := (lem_18_18_7 hΩ hrL hD hp ht (m := j + 1) (by omega)
          (by exact_mod_cast le_top)).1
        exact h.of_le (by norm_cast; omega)
      | coe j =>
        have hj : 2 ≤ j := by exact_mod_cast hk
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        exact (lem_18_18_7 hΩ hrL hD hp ht (m := m) (by omega) le_rfl).1
    · rw [← hνρ]
      exact (lem_18_18_7 hΩ hrL hD hp ht (m := 1) le_rfl (by exact_mod_cast hk')).2
  · intro hne x
    obtain ⟨p, hp, ν', hν', hx⟩ := lem_18_18_4 hr (fun p hp => ⟨ν p, hν p hp⟩) hne x
    exact ⟨p, hp, by rw [lem_18_18_3 hr hr (hν p hp) hν']; exact hx⟩

end CConvexGromov.Paper

