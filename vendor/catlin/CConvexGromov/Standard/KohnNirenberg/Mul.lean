import CConvexGromov.Standard.KohnNirenberg.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Multiplication of `L²` functions and forms by bounded continuous functions
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

lemma memLp_mul_of_bdd {φ : Cn n → ℂ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C)
    (f : L2Fn n) : MemLp (fun x => φ x * (f : Cn n → ℂ) x) 2 volume :=
  (Lp.memLp f).of_le_mul (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- For bounded continuous `φ`, `mulFn φ f` is the pointwise product a.e. -/
lemma coeFn_mulFn {φ : Cn n → ℂ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C)
    (f : L2Fn n) :
    (mulFn φ f : Cn n → ℂ) =ᵐ[volume] fun x => φ x * (f : Cn n → ℂ) x := by
  unfold mulFn
  rw [dif_pos (memLp_mul_of_bdd hφ hC f)]
  exact MemLp.coeFn_toLp _

/-- A finite sum of products is the product with the sum, a.e. -/
lemma coeFn_sum_mulFn {ι : Type*} (s : Finset ι) (χ : ι → Cn n → ℂ)
    (hχ : ∀ i ∈ s, Continuous (χ i) ∧ ∃ C : ℝ, ∀ x, ‖χ i x‖ ≤ C) (f : L2Fn n) :
    ((∑ i ∈ s, mulFn (χ i) f : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun x => (∑ i ∈ s, χ i x) * (f : Cn n → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul]
    exact Lp.coeFn_zero _ _ _
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨hc, C, hC⟩ := hχ a (Finset.mem_insert_self a t)
    have ih' := ih fun i hi => hχ i (Finset.mem_insert_of_mem hi)
    filter_upwards [Lp.coeFn_add (mulFn (χ a) f) (∑ i ∈ t, mulFn (χ i) f),
      coeFn_mulFn hc hC f, ih'] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha, add_mul]

end CConvexGromov.Standard.KohnNirenberg
