import Flatness.WeightedFactor

/-! Linearity of the complex Hessian under a constant rescaling. This
transfers the Levi lower bound with coefficient two to the prescribed
coefficient ε without differentiating the logarithm again. -/

noncomputable section
set_option autoImplicit false
open CConvexGromov
namespace Flatness.Weighted
variable {n : ℕ}

lemma dbarPartial_smul (c : ℂ) (f : Cn n → ℂ) (k : Fin n) :
    dbarPartial k (c • f) = c • dbarPartial k f := by
  ext x : 1
  simp only [dbarPartial, fderiv_const_smul_field,Pi.smul_apply,
    smul_apply,smul_eq_mul]
  ring

lemma dPartial_smul (c : ℂ) (f : Cn n → ℂ) (k : Fin n) :
    dPartial k (c • f) = c • dPartial k f := by
  ext x : 1
  simp only [dPartial, fderiv_const_smul_field,Pi.smul_apply,
    smul_apply,smul_eq_mul]
  ring

lemma ddbarTest_scale (c : ℝ) (φ : Cn n → ℝ) (j k : Fin n) (x : Cn n) :
    ddbarTest (fun z => c * φ z) j k x = (c:ℂ) * ddbarTest φ j k x := by
  have he : (fun z => ((c * φ z : ℝ) : ℂ)) = (c:ℂ) • (fun z => (φ z : ℂ)) :=
    funext fun _ => Complex.ofReal_mul _ _
  unfold ddbarTest
  rw [he,dbarPartial_smul,dPartial_smul]
  rfl

lemma leviFormVec_scale (c : ℝ) (φ : Cn n → ℝ) (x ξ : Cn n) :
    leviFormVec (fun z => c * φ z) x ξ = c * leviFormVec φ x ξ := by
  unfold leviFormVec
  simp only [ddbarTest_scale,mul_assoc,Complex.re_ofReal_mul,Finset.mul_sum]

lemma leviFormForm_scale {q : ℕ} (c : ℝ) (φ : Cn n → ℝ) (v : L2Form n (q+1)) (x : Cn n) :
    leviFormForm (fun z => c * φ z) v x = c * leviFormForm φ v x := by
  unfold leviFormForm
  simp only [ddbarTest_scale,mul_assoc,Complex.re_ofReal_mul,Finset.mul_sum]

lemma leviFormForm_adjusted {q : ℕ} {ε : ℝ} (he : 0 < ε)
    (φ : Cn n → ℝ) (v : L2Form n (q+1)) (x : Cn n) :
    leviFormForm (fun z => φ z - correction ε z + 2 * Real.log (1 + ‖z‖ ^ 2)) v x =
      (ε/2) * leviFormForm (fun z => (2/ε)*φ z + 2 * Real.log (1 + ‖z‖ ^ 2)) v x := by
  rw [← leviFormForm_scale]
  congr 1
  funext z
  unfold correction
  field_simp
  ring

end Flatness.Weighted
