import CConvexGromov.Standard.Mkh.PartLGradient
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Part L of the `mkh` project: estimates for the Levi form used in the collar

* `lipschitz_on_closedBall`: a `C¹` map is Lipschitz on closed balls.
* `abs_leviFormVec_sub_le_of_hessian`, `abs_leviFormVec_sub_le_vec`: the Levi form depends
 Lipschitz-continuously on the Hessian and on the vector.
* `exists_tangent_approx`: the complex tangential part `t'` of a vector `t` at a point where
 `dρ ≠ 0`, with `|t - t'| ‖dρ(p)‖ = 2 |∑_j ρ_j(p) t_j|`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov Filter Topology
open scoped ContDiff

variable {n : ℕ}

theorem lipschitz_on_closedBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Cn n → F) (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : Cn n) R, ∀ y ∈ Metric.closedBall (0 : Cn n) R,
      ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy => ?_⟩
  exact (convex_closedBall (0 : Cn n) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable one_ne_zero z)
    (fun z hz => (hC z hz).trans (le_max_left _ _)) hy hx

theorem abs_leviFormVec_sub_le_of_hessian (ρ : Cn n → ℝ) (x p t : Cn n)
    (hx : ContDiffAt ℝ 2 ρ x) (hp : ContDiffAt ℝ 2 ρ p) :
    |leviFormVec ρ x t - leviFormVec ρ p t| ≤
      (1 / 2) * ‖fderiv ℝ (fderiv ℝ ρ) x - fderiv ℝ (fderiv ℝ ρ) p‖ * ‖t‖ ^ 2 := by
  rw [leviFormVec_eq_hessian ρ x hx t, leviFormVec_eq_hessian ρ p hp t]
  obtain ⟨Bx, hBx⟩ : ∃ B : Cn n →L[ℝ] Cn n →L[ℝ] ℝ, B = fderiv ℝ (fderiv ℝ ρ) x := ⟨_, rfl⟩
  obtain ⟨Bp, hBp⟩ : ∃ B : Cn n →L[ℝ] Cn n →L[ℝ] ℝ, B = fderiv ℝ (fderiv ℝ ρ) p := ⟨_, rfl⟩
  rw [← hBx, ← hBp]
  have h1 := (Bx - Bp).le_opNorm₂ t t
  have h2 := (Bx - Bp).le_opNorm₂ (Complex.I • t) (Complex.I • t)
  rw [norm_I_smul] at h2
  have e1 : (Bx - Bp) t t = Bx t t - Bp t t := rfl
  have e2 : (Bx - Bp) (Complex.I • t) (Complex.I • t) =
      Bx (Complex.I • t) (Complex.I • t) - Bp (Complex.I • t) (Complex.I • t) := rfl
  rw [e1, Real.norm_eq_abs] at h1
  rw [e2, Real.norm_eq_abs] at h2
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  have h5 : ‖Bx - Bp‖ * ‖t‖ * ‖t‖ = ‖Bx - Bp‖ * ‖t‖ ^ 2 := by ring
  rw [h5] at h3 h4
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem abs_leviFormVec_sub_le_vec (ρ : Cn n → ℝ) (p t t' : Cn n) (hp : ContDiffAt ℝ 2 ρ p) :
    |leviFormVec ρ p t - leviFormVec ρ p t'| ≤
      (1 / 2) * ‖fderiv ℝ (fderiv ℝ ρ) p‖ * ‖t - t'‖ * (‖t‖ + ‖t'‖) := by
  rw [leviFormVec_eq_hessian ρ p hp t, leviFormVec_eq_hessian ρ p hp t']
  obtain ⟨B, hB⟩ : ∃ B : Cn n →L[ℝ] Cn n →L[ℝ] ℝ, B = fderiv ℝ (fderiv ℝ ρ) p := ⟨_, rfl⟩
  rw [← hB]
  have key : ∀ v v' : Cn n, |B v v - B v' v'| ≤ ‖B‖ * ‖v - v'‖ * (‖v‖ + ‖v'‖) := by
    intro v v'
    have e : B v v - B v' v' = B (v - v') v + B v' (v - v') := by
      simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
      ring
    have h1 := B.le_opNorm₂ (v - v') v
    have h2 := B.le_opNorm₂ v' (v - v')
    rw [Real.norm_eq_abs] at h1 h2
    rw [e]
    have h3 := abs_add_le (B (v - v') v) (B v' (v - v'))
    have h4 : ‖B‖ * ‖v - v'‖ * (‖v‖ + ‖v'‖) =
        ‖B‖ * ‖v - v'‖ * ‖v‖ + ‖B‖ * ‖v'‖ * ‖v - v'‖ := by ring
    linarith
  have h1 := key t t'
  have h2 := key (Complex.I • t) (Complex.I • t')
  rw [← smul_sub, norm_I_smul, norm_I_smul, norm_I_smul] at h2
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- The complex tangential part of a vector at a point where `dρ ≠ 0`. -/
theorem exists_tangent_approx (ρ : Cn n → ℝ) (p t : Cn n) (hne : fderiv ℝ ρ p ≠ 0) :
    ∃ t' : Cn n, dFormReal ρ p t' = 0 ∧
      ‖t - t'‖ * ‖fderiv ℝ ρ p‖ = 2 * ‖dFormReal ρ p t‖ := by
  have hG0 : rgrad ρ p ≠ 0 := rgrad_ne_zero ρ p hne
  have hGn : 0 < ‖rgrad ρ p‖ := norm_pos_iff.2 hG0
  have hGc : ((‖rgrad ρ p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ‖rgrad ρ p‖ ^ 2 := by positivity
    exact_mod_cast this.ne'
  refine ⟨t - ((2 * dFormReal ρ p t) / ((‖rgrad ρ p‖ ^ 2 : ℝ) : ℂ)) • rgrad ρ p, ?_, ?_⟩
  · rw [dFormReal_sub, dFormReal_smul_rgrad]
    field_simp
    ring
  · rw [sub_sub_cancel, norm_smul, ← norm_rgrad, norm_div, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ‖rgrad ρ p‖ ^ 2)]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    field_simp

end CConvexGromov.Standard.Mkh
