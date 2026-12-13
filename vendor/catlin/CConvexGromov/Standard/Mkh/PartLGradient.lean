import CConvexGromov.Standard.Mkh.PartLHessian
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Part L of the `mkh` project: the real gradient and the `(1,0)`-differential

For a real function `ρ` on `ℂⁿ` and its real gradient `G = rgrad ρ p`:
`dρ(p)(u • G) = Re(u) |G|²`, `∑_j ρ_j(p) (u • G)_j = ½ u |G|²`, and `dFormReal ρ p` is complex
linear with `dρ(p) v = 2 Re (dFormReal ρ p v)` and `|dFormReal ρ p v| ≤ ‖dρ(p)‖ |v|`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov Filter Topology
open scoped ContDiff

variable {n : ℕ}

theorem smul_re_im (u : ℂ) (v : Cn n) : u • v = u.re • v + u.im • (Complex.I • v) := by
  conv_lhs => rw [← Complex.re_add_im u]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem norm_I_smul (v : Cn n) : ‖Complex.I • v‖ = ‖v‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

theorem dFormReal_add (ρ : Cn n → ℝ) (p v w : Cn n) :
    dFormReal ρ p (v + w) = dFormReal ρ p v + dFormReal ρ p w := by
  unfold dFormReal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [WithLp.ofLp_add, Pi.add_apply]
  ring

theorem dFormReal_smul (ρ : Cn n → ℝ) (p : Cn n) (u : ℂ) (v : Cn n) :
    dFormReal ρ p (u • v) = u * dFormReal ρ p v := by
  unfold dFormReal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem dFormReal_sub (ρ : Cn n → ℝ) (p v w : Cn n) :
    dFormReal ρ p (v - w) = dFormReal ρ p v - dFormReal ρ p w := by
  have h : v - w = v + (-1 : ℂ) • w := by simp [sub_eq_add_neg]
  rw [h, dFormReal_add, dFormReal_smul]
  ring

/-- `dρ(p) v = 2 Re ∑_j ρ_j(p) v_j`. -/
theorem fderiv_eq_two_re_dFormReal (ρ : Cn n → ℝ) (p v : Cn n) :
    fderiv ℝ ρ p v = 2 * (dFormReal ρ p v).re := by
  rw [dFormReal_eq_fderiv]
  simp

/-- A complex tangent vector: `∑_j ρ_j(p) t_j = 0` implies `dρ(p)(ζ t) = 0` for all `ζ ∈ ℂ`. -/
theorem fderiv_smul_eq_zero_of_dFormReal (ρ : Cn n → ℝ) (p t : Cn n) (ht : dFormReal ρ p t = 0)
    (ζ : ℂ) : fderiv ℝ ρ p (ζ • t) = 0 := by
  rw [fderiv_eq_two_re_dFormReal, dFormReal_smul, ht]
  simp

/-- `|∑_j (ρ_j(p) - ρ_j(x)) t_j| ≤ ‖dρ(p) - dρ(x)‖ |t|`. -/
theorem norm_dFormReal_sub_le (ρ : Cn n → ℝ) (p x t : Cn n) :
    ‖dFormReal ρ p t - dFormReal ρ x t‖ ≤ ‖fderiv ℝ ρ p - fderiv ℝ ρ x‖ * ‖t‖ := by
  rw [dFormReal_eq_fderiv, dFormReal_eq_fderiv]
  have h1 : |(fderiv ℝ ρ p - fderiv ℝ ρ x) t| ≤ ‖fderiv ℝ ρ p - fderiv ℝ ρ x‖ * ‖t‖ := by
    rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
  have h2 : |(fderiv ℝ ρ p - fderiv ℝ ρ x) (Complex.I • t)| ≤
      ‖fderiv ℝ ρ p - fderiv ℝ ρ x‖ * ‖t‖ := by
    rw [← Real.norm_eq_abs, ← norm_I_smul t]; exact ContinuousLinearMap.le_opNorm _ _
  simp only [FunLike.coe_sub, Pi.sub_apply] at h1 h2
  have he : (1 / 2 : ℂ) * ((fderiv ℝ ρ p t : ℝ) - Complex.I * (fderiv ℝ ρ p (Complex.I • t) : ℝ)) -
      (1 / 2 : ℂ) * ((fderiv ℝ ρ x t : ℝ) - Complex.I * (fderiv ℝ ρ x (Complex.I • t) : ℝ)) =
      (1 / 2 : ℂ) * (((fderiv ℝ ρ p t - fderiv ℝ ρ x t : ℝ) : ℂ) -
        Complex.I * ((fderiv ℝ ρ p (Complex.I • t) - fderiv ℝ ρ x (Complex.I • t) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [he]
  calc ‖(1 / 2 : ℂ) * (((fderiv ℝ ρ p t - fderiv ℝ ρ x t : ℝ) : ℂ) -
        Complex.I * ((fderiv ℝ ρ p (Complex.I • t) - fderiv ℝ ρ x (Complex.I • t) : ℝ) : ℂ))‖
      ≤ (1 / 2) * (|fderiv ℝ ρ p t - fderiv ℝ ρ x t| +
          |fderiv ℝ ρ p (Complex.I • t) - fderiv ℝ ρ x (Complex.I • t)|) := by
        rw [norm_mul]
        have h3 := norm_sub_le ((fderiv ℝ ρ p t - fderiv ℝ ρ x t : ℝ) : ℂ)
          (Complex.I * ((fderiv ℝ ρ p (Complex.I • t) - fderiv ℝ ρ x (Complex.I • t) : ℝ) : ℂ))
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs] at h3
        have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [h4]
        linarith
    _ ≤ ‖fderiv ℝ ρ p - fderiv ℝ ρ x‖ * ‖t‖ := by linarith

/-- `|∑_j ρ_j(p) t_j| ≤ ‖dρ(p)‖ |t|`. -/
theorem norm_dFormReal_le (ρ : Cn n → ℝ) (p t : Cn n) :
    ‖dFormReal ρ p t‖ ≤ ‖fderiv ℝ ρ p‖ * ‖t‖ := by
  rw [dFormReal_eq_fderiv]
  have ha : |fderiv ℝ ρ p t| ≤ ‖fderiv ℝ ρ p‖ * ‖t‖ := by
    rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
  have hb : |fderiv ℝ ρ p (Complex.I • t)| ≤ ‖fderiv ℝ ρ p‖ * ‖t‖ := by
    rw [← Real.norm_eq_abs, ← norm_I_smul t]; exact ContinuousLinearMap.le_opNorm _ _
  rw [norm_mul]
  have h3 := norm_sub_le ((fderiv ℝ ρ p t : ℝ) : ℂ)
    (Complex.I * ((fderiv ℝ ρ p (Complex.I • t) : ℝ) : ℂ))
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at h3
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h4]
  linarith

/-- The real gradient of `ρ` at `p` (Riesz representative of `dρ(p)` for `Re ⟨·,·⟩`). -/
noncomputable def rgrad (ρ : Cn n → ℝ) (p : Cn n) : Cn n :=
  (InnerProductSpace.toDual ℝ (Cn n)).symm (fderiv ℝ ρ p)

theorem fderiv_eq_inner_rgrad (ρ : Cn n → ℝ) (p v : Cn n) :
    fderiv ℝ ρ p v = inner ℝ (rgrad ρ p) v :=
  (InnerProductSpace.toDual_symm_apply).symm

theorem norm_rgrad (ρ : Cn n → ℝ) (p : Cn n) : ‖rgrad ρ p‖ = ‖fderiv ℝ ρ p‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem rgrad_ne_zero (ρ : Cn n → ℝ) (p : Cn n) (h : fderiv ℝ ρ p ≠ 0) : rgrad ρ p ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_rgrad]
  exact norm_ne_zero_iff.2 h

/-- `dρ(p)(u • G) = Re(u) |G|²` for the real gradient `G`. -/
theorem fderiv_smul_rgrad (ρ : Cn n → ℝ) (p : Cn n) (u : ℂ) :
    fderiv ℝ ρ p (u • rgrad ρ p) = u.re * ‖rgrad ρ p‖ ^ 2 := by
  have h0 : inner ℝ (rgrad ρ p) (Complex.I • rgrad ρ p) = 0 :=
    real_inner_I_smul_self (𝕜 := ℂ) (rgrad ρ p)
  rw [smul_re_im, map_add, map_smul, map_smul, fderiv_eq_inner_rgrad ρ p (rgrad ρ p),
    fderiv_eq_inner_rgrad ρ p (Complex.I • rgrad ρ p), real_inner_self_eq_norm_sq, h0]
  simp

/-- `∑_j ρ_j(p) (u • G)_j = ½ u |G|²` for the real gradient `G`. -/
theorem dFormReal_smul_rgrad (ρ : Cn n → ℝ) (p : Cn n) (u : ℂ) :
    dFormReal ρ p (u • rgrad ρ p) = (1 / 2 : ℂ) * u * ((‖rgrad ρ p‖ ^ 2 : ℝ) : ℂ) := by
  rw [dFormReal_eq_fderiv, smul_smul, fderiv_smul_rgrad, fderiv_smul_rgrad]
  apply Complex.ext <;> simp <;> ring

end CConvexGromov.Standard.Mkh
