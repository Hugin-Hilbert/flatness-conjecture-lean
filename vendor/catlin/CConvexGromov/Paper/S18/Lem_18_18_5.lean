import CConvexGromov.Standard.SignedDistance.Basic

namespace CConvexGromov.Paper

open CConvexGromov.Standard.SignedDistance
open Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

/-- `[lem:R-balls-local]` Local two-sided balls: near a boundary point `p₀` with a `C^k` defining
function `ρ` (`k ≥ 2`), there are `δ, r₀ > 0` and `L₀ ≥ 0` such that `ρ` gives local data on
`ball p δ` for every `p ∈ ball p₀ δ`, every radius `r ≤ r₀` and every bound `L ≥ L₀`. -/
theorem lem_18_18_5 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} (hΩ : IsOpen Ω) {k : WithTop ℕ∞}
    (hk : (2 : WithTop ℕ∞) ≤ k) {p₀ : F} {ρ : F → ℝ} (hρ : IsLocalDefFun k Ω p₀ ρ) :
    ∃ δ > 0, ∃ r₀ > 0, ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ p ∈ ball p₀ δ, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ L : ℝ, L₀ ≤ L → LocalData k Ω r L p ρ δ := by
  obtain ⟨U, hU, hcd, hiff, hne⟩ := hρ
  have hcdp : ContDiffAt ℝ k ρ p₀ := hcd.contDiffAt hU
  have hcd2 : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) ρ p₀ := hcdp.of_le (by exact_mod_cast hk)
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ ρ) p₀ := hcd2.fderiv_right (by norm_cast)
  obtain ⟨K, t₁, ht₁, hK⟩ := hf1.exists_lipschitzOnWith
  have hN1 : ContDiffAt ℝ 1 (unitGrad ρ) p₀ := by
    exact_mod_cast contDiffAt_unitGrad (m := 1) hcd2 hne
  obtain ⟨KN, t₂, ht₂, hKN⟩ := hN1.exists_lipschitzOnWith
  obtain ⟨m, hm⟩ : ∃ m, m = ‖fderiv ℝ ρ p₀‖ / 2 := ⟨_, rfl⟩
  have hnp : 0 < ‖fderiv ℝ ρ p₀‖ := norm_pos_iff.2 hne
  have hm0 : 0 < m := by rw [hm]; positivity
  have ht₃ : {x | m < ‖fderiv ℝ ρ x‖} ∈ 𝓝 p₀ :=
    hf1.continuousAt.norm.eventually (lt_mem_nhds (by rw [hm]; linarith))
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (interior_mem_nhds.2 hU) ht₁) (inter_mem ht₂ ht₃))
  -- facts on the good ball
  have gU : ∀ x ∈ ball p₀ η, x ∈ interior U := fun x hx => (hηsub hx).1.1
  have gK : LipschitzOnWith K (fderiv ℝ ρ) (ball p₀ η) := hK.mono fun x hx => (hηsub hx).1.2
  have gKN : LipschitzOnWith KN (unitGrad ρ) (ball p₀ η) := hKN.mono fun x hx => (hηsub hx).2.1
  have gm : ∀ x ∈ ball p₀ η, m < ‖fderiv ℝ ρ x‖ := fun x hx => (hηsub hx).2.2
  have gcd : ∀ x ∈ ball p₀ η, ContDiffAt ℝ k ρ x := fun x hx =>
    hcd.contDiffAt (mem_interior_iff_mem_nhds.1 (gU x hx))
  have gk0 : k ≠ 0 := by
    rintro rfl
    exact absurd hk (by norm_num)
  have gd : ∀ x ∈ ball p₀ η, DifferentiableAt ℝ ρ x := fun x hx =>
    (gcd x hx).differentiableAt gk0
  have giff : ∀ x ∈ ball p₀ η, (x ∈ Ω ↔ ρ x < 0) := fun x hx => hiff x (interior_subset (gU x hx))
  have gne : ∀ x ∈ ball p₀ η, fderiv ℝ ρ x ≠ 0 := fun x hx =>
    norm_pos_iff.1 (hm0.trans (gm x hx))
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  refine ⟨η / 4, by positivity, min (η / 4) (m / (2 * K + 1)), lt_min (by positivity)
    (by positivity), KN, KN.coe_nonneg, ?_⟩
  intro p hp r hr hr₀ L hL
  have hrη : r ≤ η / 4 := hr₀.trans (min_le_left _ _)
  have hrm : r * (2 * K + 1) ≤ m := by
    have := hr₀.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hsub : ball p (η / 4) ⊆ ball p₀ (η / 2) := by
    intro x hx
    rw [mem_ball] at hx hp ⊢
    linarith [dist_triangle x p p₀]
  have hsub' : ball p (η / 4) ⊆ ball p₀ η := hsub.trans (ball_subset_ball (by linarith))
  refine ⟨by positivity, fun x hx => gcd x (hsub' hx), fun x hx => giff x (hsub' hx),
    fun x hx => gne x (hsub' hx), ?_, ?_⟩
  · intro q hq hqf
    have hqη : q ∈ ball p₀ η := hsub' hq
    have hq2 : dist q p₀ < η / 2 := hsub hq
    have hν1 : ‖unitGrad ρ q‖ = 1 := norm_unitGrad (gne q hqη)
    have hρq : ρ q = 0 := eq_zero_of_mem_frontier hΩ (isOpen_ball.mem_nhds hqη) giff
      (gd q hqη).continuousAt hqf
    have hgq : m < ‖fderiv ℝ ρ q‖ := gm q hqη
    obtain ⟨g, hg⟩ : ∃ g, g = ‖fderiv ℝ ρ q‖ := ⟨_, rfl⟩
    rw [← hg] at hgq
    refine ⟨hν1, ?_, ?_⟩
    · have hsubΩ : ball (q + r • unitGrad ρ q) r ⊆ Ωᶜ := by
        intro y hy hyΩ
        have hyq : dist y q < 2 * r := by
          have h1 : dist (q + r • unitGrad ρ q) q = r := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hν1, mul_one, Real.norm_eq_abs,
              abs_of_pos hr]
          have := dist_triangle y (q + r • unitGrad ρ q) q
          rw [mem_ball] at hy
          linarith
        have hyη : y ∈ ball p₀ η := by
          rw [mem_ball]
          linarith [dist_triangle y q p₀]
        have hT := (abs_le.1 (taylor_bound gd gK hqη hyη)).1
        rw [hρq, fderiv_apply_eq, ← hg] at hT
        have hD : ‖y - q‖ ^ 2 < 2 * (r * ⟪unitGrad ρ q, y - q⟫) := by
          rw [mem_ball, dist_eq_norm] at hy
          have h2 : ‖y - (q + r • unitGrad ρ q)‖ ^ 2 < r ^ 2 :=
            pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
          rw [show y - (q + r • unitGrad ρ q) = (y - q) - r • unitGrad ρ q by abel,
            norm_sub_sq_real, real_inner_smul_right, norm_smul, hν1, Real.norm_eq_abs,
            abs_of_pos hr, real_inner_comm] at h2
          nlinarith
        have hρy : ρ y < 0 := (giff y hyη).1 hyΩ
        obtain ⟨a, ha⟩ : ∃ a, a = ⟪unitGrad ρ q, y - q⟫ := ⟨_, rfl⟩
        obtain ⟨D, hDd⟩ : ∃ D, D = ‖y - q‖ ^ 2 := ⟨_, rfl⟩
        rw [← ha, ← hDd] at hD hT
        have hD0 : 0 ≤ D := hDd ▸ sq_nonneg _
        have hra : 0 < r * a := by linarith
        have ha0 : 0 < a := by
          by_contra hcon
          exact absurd (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.1 hcon)) (not_le.2 hra)
        have h1 : m * a ≤ g * a := mul_le_mul_of_nonneg_right hgq.le ha0.le
        have h2 : r * (2 * K + 1) * a ≤ m * a := mul_le_mul_of_nonneg_right hrm ha0.le
        have h3 : (K : ℝ) * D ≤ K * (2 * (r * a)) := mul_le_mul_of_nonneg_left hD.le hK0
        nlinarith
      rw [← interior_compl]
      exact (isOpen_ball.subset_interior_iff).2 hsubΩ
    · intro y hy
      have hyq : dist y q < 2 * r := by
        have h1 : dist (q - r • unitGrad ρ q) q = r := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hν1, mul_one,
            Real.norm_eq_abs, abs_of_pos hr]
        have := dist_triangle y (q - r • unitGrad ρ q) q
        rw [mem_ball] at hy
        linarith
      have hyη : y ∈ ball p₀ η := by
        rw [mem_ball]
        linarith [dist_triangle y q p₀]
      have hT := (abs_le.1 (taylor_bound gd gK hqη hyη)).2
      rw [hρq, fderiv_apply_eq, ← hg] at hT
      have hD : ‖y - q‖ ^ 2 + 2 * (r * ⟪unitGrad ρ q, y - q⟫) < 0 := by
        rw [mem_ball, dist_eq_norm] at hy
        have h2 : ‖y - (q - r • unitGrad ρ q)‖ ^ 2 < r ^ 2 :=
          pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
        rw [show y - (q - r • unitGrad ρ q) = (y - q) + r • unitGrad ρ q by abel,
          norm_add_sq_real, real_inner_smul_right, norm_smul, hν1, Real.norm_eq_abs,
          abs_of_pos hr, real_inner_comm] at h2
        nlinarith
      refine (giff y hyη).2 ?_
      obtain ⟨a, ha⟩ : ∃ a, a = ⟪unitGrad ρ q, y - q⟫ := ⟨_, rfl⟩
      obtain ⟨D, hDd⟩ : ∃ D, D = ‖y - q‖ ^ 2 := ⟨_, rfl⟩
      rw [← ha, ← hDd] at hD hT
      have hD0 : 0 ≤ D := hDd ▸ sq_nonneg _
      have hra : r * a < 0 := by linarith
      have ha0 : a < 0 := by
        by_contra hcon
        push Not at hcon
        exact absurd (mul_nonneg hr.le hcon) (not_le.2 hra)
      have h1 : g * a ≤ m * a := mul_le_mul_of_nonpos_right hgq.le ha0.le
      have h2 : m * a ≤ r * (2 * K + 1) * a := mul_le_mul_of_nonpos_right hrm ha0.le
      have h3 : (K : ℝ) * D ≤ K * (-(2 * (r * a))) :=
        mul_le_mul_of_nonneg_left (by linarith) hK0
      nlinarith
  · intro q hq
    have := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds (hsub' hq)) gKN
    exact this.trans hL

end CConvexGromov.Paper

