import CConvexGromov.Foundations.API.Dbar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finite families of bump functions with sum one

`exists_bump_family`: for finitely many centres `p` with radii `r p > 0` there are test functions
`χ p` in `B(p, r p)` and a smooth `π` with `π + ∑ χ p = 1` everywhere and `π = 0` on every
`B(p, r p / 2)` (the telescoping product construction, no division).
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory Set Metric
open scoped ContDiff Topology

variable {n : ℕ}

/-- The product of a test function in `U` with a smooth function is a test function in `U`. -/
lemma isTestFn_mul_contDiff {U : Set (Cn n)} {φ ψ : Cn n → ℂ} (hφ : IsTestFn U φ)
    (hψ : ContDiff ℝ ∞ ψ) : IsTestFn U (fun x => φ x * ψ x) :=
  ⟨hφ.1.mul hψ, hφ.2.1.mul_right, (tsupport_mul_subset_left (f := φ) (g := ψ)).trans hφ.2.2⟩

theorem exists_bump_family (s : Finset (Cn n)) (r : Cn n → ℝ) (hr : ∀ p ∈ s, 0 < r p) :
    ∃ (χ : Cn n → Cn n → ℂ) (π : Cn n → ℂ),
      (∀ p ∈ s, IsTestFn (ball p (r p)) (χ p)) ∧ ContDiff ℝ ∞ π ∧
      (∀ x, π x + ∑ p ∈ s, χ p x = 1) ∧ ∀ p ∈ s, ∀ x ∈ ball p (r p / 2), π x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0, fun _ => 1, by simp, contDiff_const, by simp, by simp⟩
  | insert a t ha ih =>
    obtain ⟨χ, π, hχ, hπ, hsum, hzero⟩ := ih fun p hp => hr p (Finset.mem_insert_of_mem hp)
    have hra : 0 < r a := hr a (Finset.mem_insert_self a t)
    let b : ContDiffBump a := ⟨r a / 2, 3 * r a / 4, by linarith, by linarith⟩
    have hb_test : IsTestFn (ball a (r a)) (fun x => ((b x : ℝ) : ℂ)) := by
      refine isTestFn_ofReal_comp b.contDiff b.hasCompactSupport ?_
      rw [b.tsupport_eq]
      exact closedBall_subset_ball (by change 3 * r a / 4 < r a; linarith)
    refine ⟨Function.update χ a (fun x => ((b x : ℝ) : ℂ) * π x),
      fun x => π x * (1 - ((b x : ℝ) : ℂ)), ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpt
      · rw [Function.update_self]
        exact isTestFn_mul_contDiff hb_test hπ
      · have hne : p ≠ a := fun h => ha (h ▸ hpt)
        rw [Function.update_of_ne hne]
        exact hχ p hpt
    · exact hπ.mul (contDiff_const.sub hb_test.1)
    · intro x
      rw [Finset.sum_insert ha, Function.update_self]
      have hrest : ∑ p ∈ t, Function.update χ a (fun x => ((b x : ℝ) : ℂ) * π x) p x =
          ∑ p ∈ t, χ p x := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p ≠ a := fun h => ha (h ▸ hp)
        rw [Function.update_of_ne hne]
      rw [hrest]
      linear_combination hsum x
    · intro p hp x hx
      rcases Finset.mem_insert.mp hp with rfl | hpt
      · have h1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
        simp [h1]
      · simp [hzero p hpt x hx]

/-- A test function in the open set `U` that equals `1` on the compact set `K ⊆ U`. -/
theorem exists_isTestFn_eq_one {K U : Set (Cn n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ θ : Cn n → ℂ, IsTestFn U θ ∧ ∀ x ∈ K, θ x = 1 := by
  classical
  have hρ : ∀ x : Cn n, ∃ ρ : ℝ, 0 < ρ ∧ (x ∈ U → ball x ρ ⊆ U) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hU x hx
      exact ⟨ρ, hρ, fun _ => hsub⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose ρ hρpos hρsub using hρ
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x / 2))
    (fun x _ => ball_mem_nhds x (half_pos (hρpos x)))
  obtain ⟨χ, π, hχ, -, hsum, hzero⟩ := exists_bump_family t ρ fun p _ => hρpos p
  refine ⟨fun x => ∑ p ∈ t, χ p x,
    IsTestFn.finset_sum t fun p hp => (hχ p hp).mono (hρsub p (hKU (htK p hp))), ?_⟩
  intro x hx
  obtain ⟨p, hp, hxp⟩ : ∃ p ∈ t, x ∈ ball p (ρ p / 2) := by
    simpa using hcov hx
  have := hsum x
  rw [hzero p hp x hxp, zero_add] at this
  exact this

end CConvexGromov.Standard.KohnNirenberg
