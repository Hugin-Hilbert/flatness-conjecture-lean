-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Defs
import CConvexGromov.Foundations.API.Psh

/-!
# Wirtinger calculus for the Morrey–Kohn–Hörmander inequality

Product rules for `dPartial`/`dbarPartial`, conjugation, the weight `e^{-φ}`, and the weighted
integration by parts `∫ δ_j A · conj B · e^{-φ} = -∫ A · conj(∂̄_j B) · e^{-φ}`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- The weight `e^{-φ}` as a complex function. -/
noncomputable def wE (φ : Cn n → ℝ) (x : Cn n) : ℂ := ((Real.exp (-φ x) : ℝ) : ℂ)

lemma dPartial_mul {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dPartial j (fun y => f y * g y) x = dPartial j f x * g x + f x * dPartial j g x := by
  unfold dPartial
  have h : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [h]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma dbarPartial_mul {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dbarPartial j (fun y => f y * g y) x = dbarPartial j f x * g x + f x * dbarPartial j g x := by
  unfold dbarPartial
  have h : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [h]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma dPartial_sub {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dPartial j (fun y => f y - g y) x = dPartial j f x - dPartial j g x := by
  unfold dPartial
  have h : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [h]
  simp only [_root_.sub_apply]
  ring

lemma dbarPartial_sub {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dbarPartial j (fun y => f y - g y) x = dbarPartial j f x - dbarPartial j g x := by
  unfold dbarPartial
  have h : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [h]
  simp only [_root_.sub_apply]
  ring

lemma dPartial_star (h : Cn n → ℂ) (j : Fin n) (x : Cn n) :
    dPartial j (fun y => star (h y)) x = star (dbarPartial j h x) := by
  unfold dPartial dbarPartial
  rw [fderiv_star_comp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def, map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

lemma dbarPartial_star (h : Cn n → ℂ) (j : Fin n) (x : Cn n) :
    dbarPartial j (fun y => star (h y)) x = star (dPartial j h x) := by
  unfold dPartial dbarPartial
  rw [fderiv_star_comp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def, map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

lemma star_dbarPartial_ofReal (χ : Cn n → ℝ) (j : Fin n) (x : Cn n) :
    star (dbarPartial j (fun y => (χ y : ℂ)) x) = dPartial j (fun y => (χ y : ℂ)) x := by
  rw [← star_dPartial_ofReal, star_star]

lemma dPartial_wE {φ : Cn n → ℝ} {x : Cn n} (hφ : DifferentiableAt ℝ φ x) (j : Fin n) :
    dPartial j (wE φ) x = -(dPartial j (fun y => (φ y : ℂ)) x * wE φ x) := by
  have h : HasFDerivAt (fun y => Real.exp (-φ y)) (Real.exp (-φ x) • -fderiv ℝ φ x) x :=
    hφ.hasFDerivAt.neg.exp
  unfold dPartial wE
  rw [fderiv_ofReal_comp, fderiv_ofReal_comp, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    _root_.smul_apply, _root_.neg_apply, smul_eq_mul]
  push_cast
  ring

lemma contDiff_wE {φ : Cn n → ℝ} {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ) : ContDiff ℝ k (wE φ) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg)

lemma contDiff_ofReal {χ : Cn n → ℝ} {k : WithTop ℕ∞} (hχ : ContDiff ℝ k χ) :
    ContDiff ℝ k (fun y => (χ y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hχ

lemma contDiff_deltaW {φ : Cn n → ℝ} {f : Cn n → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hf : ContDiff ℝ 2 f) (j : Fin n) : ContDiff ℝ 1 (deltaW φ j f) := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  exact (contDiff_dPartial hf h12 j).sub
    ((contDiff_dPartial (contDiff_ofReal hφ) h12 j).mul (hf.of_le (by norm_num)))

lemma continuous_deltaW {φ : Cn n → ℝ} {f : Cn n → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hf : ContDiff ℝ 1 f) (j : Fin n) : Continuous (deltaW φ j f) := by
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  exact ((contDiff_dPartial hf h01 j).continuous).sub
    (((contDiff_dPartial (contDiff_ofReal hφ) h01 j).continuous).mul hf.continuous)

/-- The integral of `∂F/∂z_j` of a compactly supported `C¹` function vanishes. -/
lemma integral_dPartial_eq_zero {F : Cn n → ℂ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (j : Fin n) : ∫ x, dPartial j F x = 0 := by
  have hi : ∀ v : Cn n, Integrable (fun x => fderiv ℝ F x v) volume := fun v =>
    (cont_fderiv_apply_of_c1 hF v).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hc v)
  rw [dPartial_eq]
  simp only []
  rw [integral_const_mul, integral_sub (hi _) ((hi _).const_mul _), integral_const_mul,
    integral_fderiv_eq_zero hF hc, integral_fderiv_eq_zero hF hc]
  simp

/-- Zero outside the topological support of `B`. -/
lemma eq_zero_of_notMem_tsupport {B : Cn n → ℂ} {x : Cn n} (hx : x ∉ tsupport B) (j : Fin n) :
    B x = 0 ∧ dbarPartial j B x = 0 ∧ dPartial j B x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hx,
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_dbarPartial_subset j B h),
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_dPartial_subset j B h)⟩

/-- A continuous function vanishing outside the support of a compactly supported one is integrable. -/
lemma integrable_of_vanish {B : Cn n → ℂ} (hB : HasCompactSupport B) {T : Cn n → ℂ}
    (hT : Continuous T) (h0 : ∀ x, x ∉ tsupport B → T x = 0) : Integrable T volume :=
  hT.integrable_of_hasCompactSupport
    (hB.mono' fun x hx => by_contra fun h => hx (h0 x h))

/-- Weighted integration by parts: `δ_j` is the formal adjoint of `-∂̄_j` in `L²(e^{-φ})`. -/
theorem integral_deltaW_mul_star {φ : Cn n → ℝ} (hφ : ContDiff ℝ 1 φ) {A B : Cn n → ℂ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hBc : HasCompactSupport B) (j : Fin n) :
    (∫ x, deltaW φ j A x * star (B x) * wE φ x) =
      -∫ x, A x * star (dbarPartial j B x) * wE φ x := by
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  have hE : ContDiff ℝ 1 (wE φ) := contDiff_wE hφ
  have hsB : ContDiff ℝ 1 (fun x => star (B x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hB
  set F : Cn n → ℂ := fun x => A x * star (B x) * wE φ x with hFdef
  have hF : ContDiff ℝ 1 F := (hA.mul hsB).mul hE
  have hFc : HasCompactSupport F :=
    hBc.mono' fun x hx => by_contra fun h => hx (by
      simp [hFdef, (eq_zero_of_notMem_tsupport h j).1])
  have hzero := integral_dPartial_eq_zero hF hFc j
  have hpt : ∀ x, dPartial j F x =
      deltaW φ j A x * star (B x) * wE φ x + A x * star (dbarPartial j B x) * wE φ x := by
    intro x
    have dA := (hA.differentiable one_ne_zero) x
    have dsB := (hsB.differentiable one_ne_zero) x
    have dE := (hE.differentiable one_ne_zero) x
    have dφ := (hφ.differentiable one_ne_zero) x
    rw [hFdef, dPartial_mul (f := fun y => A y * star (B y)) (g := wE φ) (dA.mul dsB) dE,
      dPartial_mul (f := A) (g := fun y => star (B y)) dA dsB, dPartial_star, dPartial_wE dφ]
    unfold deltaW
    ring
  have hi1 : Integrable (fun x => deltaW φ j A x * star (B x) * wE φ x) volume :=
    integrable_of_vanish hBc
      (((continuous_deltaW hφ hA j).mul hsB.continuous).mul hE.continuous)
      fun x hx => by simp [(eq_zero_of_notMem_tsupport hx j).1]
  have hi2 : Integrable (fun x => A x * star (dbarPartial j B x) * wE φ x) volume :=
    integrable_of_vanish hBc
      ((hA.continuous.mul (continuous_star.comp (contDiff_dbarPartial hB h01 j).continuous)).mul
        hE.continuous)
      fun x hx => by simp [(eq_zero_of_notMem_tsupport hx j).2.1]
  have hsum : (∫ x, deltaW φ j A x * star (B x) * wE φ x) +
      ∫ x, A x * star (dbarPartial j B x) * wE φ x = 0 := by
    rw [← integral_add hi1 hi2, ← hzero]
    exact integral_congr_ae (Eventually.of_forall fun x => (hpt x).symm)
  exact eq_neg_of_add_eq_zero_left hsum

end CConvexGromov.Standard.Mkh
