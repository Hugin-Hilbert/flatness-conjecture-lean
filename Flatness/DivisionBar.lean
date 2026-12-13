import Flatness.BarDeriv
import Flatness.DivisionGrowth
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A scalar cutoff suffices for the division argument. On the inner
cone it is holomorphic, hence its antiholomorphic derivative vanishes.
On the remaining support the transverse weight has only a radial pole. -/
noncomputable section
open Set MeasureTheory Real Filter MvPolynomial
open scoped Topology ContDiff
namespace Flatness.Local.Division
variable {n k d M : ℕ} {x z : Point n} {g : Point n → ℂ}

lemma bar_bound (g : Point n → ℂ) (z : Point n) (i : Fin n) :
    ‖barDeriv g z i‖ ≤ ‖fderiv ℝ g z‖ := by
  let A := fderiv ℝ g z
  have h₁ : ‖A (Pi.single i 1)‖ ≤ ‖A‖ := by
    simpa [Pi.norm_single] using A.le_opNorm (Pi.single i 1)
  have h₂ : ‖Complex.I * A (Pi.single i Complex.I)‖ ≤ ‖A‖ := by
    rw [norm_mul,Complex.norm_I,one_mul]
    simpa [Pi.norm_single] using A.le_opNorm (Pi.single i Complex.I)
  unfold barDeriv
  rw [norm_mul,norm_div,norm_one,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : 0 ≤ (1:ℝ)/2)).trans_eq ?_
  change _ = ‖A‖
  ring

lemma bar_holomorphic (hg : DifferentiableAt ℂ g z) (i : Fin n) : barDeriv g z i = 0 := by
  have he : (Pi.single i Complex.I : Point n) = Complex.I • Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [barDeriv,(hg.hasFDerivAt.restrictScalars ℝ).fderiv,he]
  let L := fderiv ℂ g z
  change (1/2:ℂ) * (L (Pi.single i 1) + Complex.I * L (Complex.I • Pi.single i 1)) = 0
  simp only [map_smul,smul_eq_mul,← mul_assoc,
    Complex.I_mul_I,neg_one_mul,add_neg_cancel,mul_zero]

lemma holomorphic_poly (P : Poly n) :
    Differentiable ℂ (fun z => eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul,eval_X]
    exact ha.mul (differentiable_apply i)

def transverse (e : Point n ≃L[ℂ] (Point d × Point k)) (x z : Point n) (M : ℕ) :=
  max ‖(e (z-x)).1‖ (‖z-x‖^M)

lemma transverse_lower (e : Point n ≃L[ℂ] (Point d × Point k))
    {c R : ℝ} {P : Poly n} (hM : 0 < M) (hR : 0 < R)
    (hcore : ∀ z, ‖z-x‖ ≤ R/2 → ‖(e (z-x)).1‖ ≤ c*‖z-x‖ → g z = eval z P)
    (hbad : ¬DifferentiableAt ℂ g z) :
    min c ((R/2)^(M-1)) * ‖z-x‖ ≤ transverse e x z M := by
  by_cases hr : R/2 ≤ ‖z-x‖
  · apply le_trans _ (le_max_right _ _)
    rw [show ‖z-x‖^M = ‖z-x‖^(M-1) * ‖z-x‖ by rw [← pow_succ,Nat.sub_add_cancel hM]]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (min_le_right _ _).trans (pow_le_pow_left₀ (by positivity) hr _)
  by_cases ht : c * ‖z-x‖ ≤ ‖(e (z-x)).1‖
  · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ht).trans
      (le_max_left _ _)
  have he : g =ᶠ[𝓝 z] (fun y => eval y P) := by
    have h₁ : Continuous (fun y => ‖y-x‖) := (continuous_id.sub continuous_const).norm
    have h₂ : Continuous (fun y => ‖(e (y-x)).1‖) :=
      (e.continuous.comp (continuous_id.sub continuous_const)).fst.norm
    filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hr)),
      (isOpen_lt h₂ (continuous_const.mul h₁)).mem_nhds (lt_of_not_ge ht)] with y hy hw
    exact hcore y (le_of_lt hy) (le_of_lt hw)
  exact (hbad ((holomorphic_poly P z).congr_of_eventuallyEq he)).elim

end Flatness.Local.Division
