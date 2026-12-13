import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical estimates for the Euclidean division and the Taylor filtration. -/
open Finset Real
noncomputable section
namespace Flatness

def root (d : ℕ) (x : ℝ) : ℝ := x ^ (d : ℝ)⁻¹
def scale (d : ℕ) : ℝ := root d d.factorial
def multiplicity (E d : ℕ) : ℕ := (E + d).choose (2*d)
def jetCount (E d l : ℕ) : ℕ := multiplicity E d * (l+d-1).choose d

lemma root_pow {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    root d x ^ d = x := Real.rpow_inv_natCast_pow hx hd.ne'

lemma root_mono {d : ℕ} {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    root d x ≤ root d y := Real.rpow_le_rpow hx h (by positivity)

lemma scale_pos (d : ℕ) : 0 < scale d :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos d) _

/-- One term of the series for exp d gives the required factorial estimate. -/
lemma factorial_lower (d : ℕ) : ((d : ℝ) / exp 1) ^ d ≤ (d.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := d) (by positivity) d
  rw [show exp d = (exp 1) ^ d by simp [← Real.exp_nat_mul]] at h
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos d)).mp h

lemma scale_lower {d : ℕ} (hd : 0 < d) : (d : ℝ) / exp 1 ≤ scale d := by
  have h := root_mono (d := d) (by positivity) (factorial_lower d)
  unfold root at h
  rw [Real.pow_rpow_inv_natCast (by positivity) hd.ne'] at h
  exact h

lemma choose_bound {m k : ℕ} (hk : 0 < k) :
    (m.choose k : ℝ) ≤ (exp 1 * m / k) ^ k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ (m : ℝ)^k / k.factorial := Nat.choose_le_pow_div k m
    _ ≤ (m : ℝ)^k / ((k : ℝ) / exp 1)^k :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_lower k)
    _ = _ := by rw [← div_pow]; congr 1; field_simp

lemma multiplicity_pos {E d : ℕ} (h : d ≤ E) : 0 < multiplicity E d :=
  Nat.choose_pos (by omega)

lemma multiplicity_bound {E d : ℕ} (hd : 0 < d) (h : d ≤ E) :
    root d (multiplicity E d) ≤ (exp 1 * E / d) ^ 2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h' : (d : ℝ) ≤ E := by exact_mod_cast h
  have hb : exp 1 * ((E+d : ℕ) : ℝ) / ((2*d : ℕ) : ℝ) ≤ exp 1 * E / d := by
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h' (exp_pos 1).le]
  have hp : (multiplicity E d : ℝ) ≤ ((exp 1 * E / d) ^ 2) ^ d := by
    rw [← pow_mul]
    exact (choose_bound (m := E+d) (k := 2*d) (by omega)).trans
      (pow_le_pow_left₀ (by positivity) hb _)
  exact (root_mono (d := d) (by positivity) hp).trans_eq
    (Real.pow_rpow_inv_natCast (by positivity) hd.ne')

/-- Separate powers of the d forms, then count the layers. -/
lemma jet_layers (E : ℕ) {d l : ℕ} (hd : 0 < d) (hl : 0 < l) :
    ∑ j ∈ range l, multiplicity E d * (j + (d-1)).choose (d-1) =
      jetCount E d l := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  simp only [Nat.succ_sub_one, ← Finset.mul_sum, Nat.sum_range_add_choose, jetCount]
  rw [show b.succ + a.succ - 1 = b+a+1 by omega]

/-- The derivative of the cutoff costs one inverse power and each differentiated
division factor costs two. The last error still vanishes to positive order. -/
lemma error_order {j d : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d) :
    1 + 1 + 2 * (j-1) + 1 ≤ 2*d+1 := by omega

end Flatness
