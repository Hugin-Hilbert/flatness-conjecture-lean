import Flatness.RadialIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform local Lipschitz control of the polynomial and inverse chart. -/
noncomputable section
open MvPolynomial Set MeasureTheory Metric Real Filter
open scoped Topology ENNReal
namespace Flatness.Local.ThinTube

variable {n d k : ℕ}

lemma eval_smooth (P : Poly n) : ContDiff ℂ 1 (fun z => eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (contDiff_apply ℂ ℂ i)

lemma chart_bound (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (P : Poly n) :
    ∃ (L : ℝ) (U : Set (Point d × Point k)), 0 < L ∧ U ∈ 𝓝 0 ∧
      ∀ z ∈ U, ∀ z' ∈ U,
        |‖eval (x + e.symm z) P‖ - ‖eval (x + e.symm z') P‖| ≤ L * dist z z' ∧
        |‖e.symm z‖ - ‖e.symm z'‖| ≤ L * dist z z' := by
  let F := fun z => eval (x + e.symm z) P
  have hc : ContDiff ℂ 1 F := (eval_smooth P).comp (contDiff_const.add e.symm.contDiff)
  obtain ⟨K,U,hU,hK⟩ := (hc.contDiffAt (x := 0)).exists_lipschitzOnWith
  let K' : ℝ := ‖e.symm.toContinuousLinearMap‖
  have hk : 0 ≤ K' := norm_nonneg _
  refine ⟨(K:ℝ)+K'+1,U,by positivity,hU,?_⟩
  intro z hz z' hz'
  constructor
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← dist_eq_norm]
    exact (hK.dist_le_mul z hz z' hz').trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← dist_eq_norm]
    have h : dist (e.symm z) (e.symm z') ≤ K' * dist z z' :=
      e.symm.lipschitz.dist_le_mul z z'
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [K.coe_nonneg]) dist_nonneg)

lemma choose_width {L R C c : ℝ} (hL : 0 < L) (hR : 0 < R) (hC : 0 < C) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ L*a ≤ C/2 ∧ L*a ≤ R/2 ∧ a ≤ c*(R/2) := by
  let a := min (min 1 (C/2 / L)) (min (R/2 / L) (c*(R/2)))
  have ha : 0 < a := by unfold a; positivity
  have h1 := min_le_left (min 1 (C/2 / L)) (min (R/2 / L) (c*(R/2)))
  have h2 := min_le_right (min 1 (C/2 / L)) (min (R/2 / L) (c*(R/2)))
  refine ⟨a,ha,h1.trans (min_le_left _ _),?_,?_,h2.trans (min_le_right _ _)⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hL).mp (h1.trans (min_le_right _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ hL).mp (h2.trans (min_le_left _ _))

lemma exp_eq_pow_inv {r : ℝ} (hr : 0 < r) :
    exp (-(2*(d:ℝ)+1) * log r) = (r^(2*d+1))⁻¹ := by
  rw [neg_mul,Real.exp_neg]
  congr 1
  simpa only [Nat.cast_add, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,exp_log hr] using
    (exp_nat_mul (log r) (2*d+1))

lemma weight_lower {r s u b : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hb : 0 ≤ b) (hu : b ≤ u) :
    b^2 ≤ s^(2*d+1) * ‖u^2 * exp (-(2*(d:ℝ)+1) * log r)‖ := by
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le),exp_eq_pow_inv hr]
  calc
    _ ≤ u^2 := pow_le_pow_left₀ hb hu _
    _ = r^(2*d+1) * (u^2 * (r^(2*d+1))⁻¹) := by
      rw [mul_left_comm,mul_inv_cancel₀ (pow_pos hr _).ne',mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrs _) (by positivity)

end Flatness.Local.ThinTube
