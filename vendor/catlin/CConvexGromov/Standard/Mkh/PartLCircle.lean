import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Part L of the `mkh` project: circle integrals of `Re (A e^{ikθ})`
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory

theorem re_mul_exp_pow (A : ℂ) (k : ℕ) (θ : ℝ) :
    (A * Complex.exp ((θ : ℂ) * Complex.I) ^ k).re =
      A.re * Real.cos (k * θ) - A.im * Real.sin (k * θ) := by
  have h : Complex.exp ((θ : ℂ) * Complex.I) ^ k =
      Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem integral_cos_nat_mul (k : ℕ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (k * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk', integral_cos, mul_zero,
    Real.sin_zero]
  have := (Real.sin_periodic.nat_mul k) 0
  rw [zero_add, Real.sin_zero] at this
  rw [this]
  simp

theorem integral_sin_nat_mul (k : ℕ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (k * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hk', integral_sin, mul_zero,
    Real.cos_zero]
  have := (Real.cos_periodic.nat_mul k) 0
  rw [zero_add, Real.cos_zero] at this
  rw [this]
  simp

/-- `∫_0^{2π} Re (A e^{ikθ}) dθ = 0` for `k ≥ 1`. -/
theorem integral_re_mul_exp_pow (A : ℂ) (k : ℕ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (A * Complex.exp ((θ : ℂ) * Complex.I) ^ k).re = 0 := by
  simp only [re_mul_exp_pow]
  have h1 : IntervalIntegrable (fun θ : ℝ => A.re * Real.cos (k * θ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : IntervalIntegrable (fun θ : ℝ => A.im * Real.sin (k * θ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_nat_mul k hk, integral_sin_nat_mul k hk]
  simp

theorem continuous_re_mul_exp_pow (A : ℂ) (k : ℕ) :
    Continuous (fun θ : ℝ => (A * Complex.exp ((θ : ℂ) * Complex.I) ^ k).re) := by
  fun_prop

end CConvexGromov.Standard.Mkh
