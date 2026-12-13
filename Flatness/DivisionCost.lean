import Flatness.DivisionBar
import Flatness.ConeWeightDefs

/-! The squared derivative contributes r^(4d). The transverse loss is at
most a constant times r^(-2d-1). The remaining exponent is positive. -/
noncomputable section
open Real MeasureTheory Set MvPolynomial
open scoped Topology
namespace Flatness.Local.Division
variable {n d k M : ℕ} {g : Point n → ℂ} {x : Point n}
  {e : Point n ≃L[ℂ] (Point d × Point k)}

lemma radial_loss {r m a : ℝ} (hd : 0 < d) (hr : 0 < r) (ha : 0 < a)
    (hm : a*r ≤ m) :
    (r^(2*d))^2 * exp (-(2*(d:ℝ)+1) * log m) ≤
      (a^(2*d+1))⁻¹ * r^(2*d-1) := by
  have hm' := (mul_pos ha hr).trans_le hm
  rw [neg_mul,exp_neg,show 2*(d:ℝ)+1 = ((2*d+1:ℕ):ℝ) by push_cast; rfl,
    ← log_pow,exp_log (pow_pos hm' _)]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (mul_pos ha hr) (2*d+1))
    (pow_le_pow_left₀ (mul_pos ha hr).le hm _)) (sq_nonneg (r^(2*d)))).trans_eq ?_
  rw [mul_pow,← pow_mul,show 2*d*2 = (2*d-1)+(2*d+1) by omega,pow_add]
  field_simp

def phi (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (M : ℕ)
    (θ : Weight n) : Weight n :=
  fun z => 2 * θ z + (2 * (d:ℝ) + 1) * tubeLog e x M z

def rhs (g : Point n → ℂ) (φ : Weight n) (z : Point n) :=
  ENNReal.ofReal (∑ i, ‖barDeriv g z i‖ ^ 2) * ENNReal.ofReal (exp (-φ z))

lemma rhs_bound {c R C : ℝ} (hd : 0 < d) (hM : 0 < M) {P : Poly n}
    (hc : 0 < c) (hR : 0 < R) (hC : 0 < C)
    (hcore : ∀ z, ‖z-x‖ ≤ R/2 → ‖(e (z-x)).1‖ ≤ c*‖z-x‖ → g z = eval z P)
    (hder : ∀ z, ‖fderiv ℝ g z‖ ≤ C*‖z-x‖^(2*d))
    (θ : Weight n) (z : Point n) :
    rhs g (phi e x M θ) z ≤ ENNReal.ofReal
      (((n:ℝ)*C^2 * ((min c ((R/2)^(M-1)))^(2*d+1))⁻¹) *
      (‖z-x‖^(2*d-1) * density θ z)) := by
  by_cases h : DifferentiableAt ℂ g z
  · simp [rhs,bar_holomorphic h]
  have hs : (∑ i, ‖barDeriv g z i‖ ^ 2) ≤ (n:ℝ) * (C*‖z-x‖^(2*d))^2 := by
    simpa using Finset.sum_le_card_nsmul (s := Finset.univ)
      (fun i : Fin n => ‖barDeriv g z i‖^2) ((C*‖z-x‖^(2*d))^2)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((bar_bound g z i).trans (hder z)) 2)
  unfold rhs
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans ?_
  by_cases hz : z = x
  · subst z
    simp only [sub_self, norm_zero, zero_pow (by omega : 2*d ≠ 0), mul_zero, zero_pow
      (by decide : 2 ≠ 0), zero_mul]
    unfold density
    positivity
  have hl := transverse_lower e hM hR hcore h
  have hu := radial_loss hd (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
    (lt_min hc (by positivity)) hl
  unfold phi density
  rw [neg_add,← neg_mul,← neg_mul,exp_add]
  unfold tubeLog
  unfold transverse at hu
  convert mul_le_mul_of_nonneg_left hu
    (show 0 ≤ n*C^2 * exp (-2 * θ z) by positivity) using 1 <;> ring

end Flatness.Local.Division
