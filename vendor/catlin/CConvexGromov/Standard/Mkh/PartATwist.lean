-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartAForms

/-!
# The twisted weight `ψ = φ - log(1 + a)` (Part A of the plan `mkh`)

Pointwise formulas for `ϑ_ψ` and `Levi^ψ` used in the twisted identity.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n q : ℕ}

/-- Chain rule for `∂_j` of a real function composed with a real function of one variable. -/
lemma dPartial_ofReal_comp {g : Cn n → ℝ} {h : ℝ → ℝ} {h' : ℝ} {x : Cn n}
    (hg : DifferentiableAt ℝ g x) (hh : HasDerivAt h h' (g x)) (j : Fin n) :
    dPartial j (fun y => ((h (g y) : ℝ) : ℂ)) x = (h' : ℂ) * dPartial j (fun y => (g y : ℂ)) x := by
  have hc : HasFDerivAt (fun y => h (g y)) (h' • fderiv ℝ g x) x :=
    hh.comp_hasFDerivAt x hg.hasFDerivAt
  unfold dPartial
  rw [fderiv_ofReal_comp, fderiv_ofReal_comp, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    _root_.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Chain rule for `∂̄_j` of a real function composed with a real function of one variable. -/
lemma dbarPartial_ofReal_comp {g : Cn n → ℝ} {h : ℝ → ℝ} {h' : ℝ} {x : Cn n}
    (hg : DifferentiableAt ℝ g x) (hh : HasDerivAt h h' (g x)) (j : Fin n) :
    dbarPartial j (fun y => ((h (g y) : ℝ) : ℂ)) x =
      (h' : ℂ) * dbarPartial j (fun y => (g y : ℂ)) x := by
  have hc : HasFDerivAt (fun y => h (g y)) (h' • fderiv ℝ g x) x :=
    hh.comp_hasFDerivAt x hg.hasFDerivAt
  unfold dbarPartial
  rw [fderiv_ofReal_comp, fderiv_ofReal_comp, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    _root_.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The twisted weight `ψ = φ - log(1 + a)`. -/
noncomputable def twistW (φ a : Cn n → ℝ) (x : Cn n) : ℝ := φ x - Real.log (1 + a x)

lemma norm_sq_sub_real_mul (T A : ℂ) (r : ℝ) :
    ‖T - (r : ℂ) * A‖ ^ 2 = ‖T‖ ^ 2 - 2 * r * (A * star T).re + r ^ 2 * ‖A‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

section

variable {φ a : Cn n → ℝ} (hφ : ContDiff ℝ 2 φ) (ha : ContDiff ℝ 2 a) (ha0 : ∀ x, 0 ≤ a x)

include ha0 in
lemma one_add_ne_zero (x : Cn n) : 1 + a x ≠ 0 := by
  have := ha0 x
  positivity

include hφ ha ha0 in
lemma contDiff_twistW : ContDiff ℝ 2 (twistW φ a) :=
  hφ.sub ((contDiff_const.add ha).log fun x => one_add_ne_zero ha0 x)

include ha0 in
lemma exp_neg_twistW (x : Cn n) :
    Real.exp (-twistW φ a x) = (1 + a x) * Real.exp (-φ x) := by
  have hpos : 0 < 1 + a x := by have := ha0 x; positivity
  unfold twistW
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hpos]

include hφ ha ha0 in
lemma dPartial_twistW (j : Fin n) (x : Cn n) :
    dPartial j (fun y => (twistW φ a y : ℂ)) x =
      dPartial j (fun y => (φ y : ℂ)) x -
        (((1 + a x)⁻¹ : ℝ) : ℂ) * dPartial j (fun y => (a y : ℂ)) x := by
  have h1 := one_add_ne_zero ha0 x
  have dφ : DifferentiableAt ℝ φ x := (hφ.differentiable (by norm_num)) x
  have da : DifferentiableAt ℝ a x := (ha.differentiable (by norm_num)) x
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + a x)⁻¹) (a x) := by
    have h := ((hasDerivAt_id (a x)).const_add 1).log h1
    simpa [one_div] using h
  have dφc : DifferentiableAt ℝ (fun y => (φ y : ℂ)) x :=
    ((contDiff_ofReal hφ).differentiable (by norm_num)) x
  have dLc : DifferentiableAt ℝ (fun y => ((Real.log (1 + a y) : ℝ) : ℂ)) x :=
    ((contDiff_ofReal ((contDiff_const.add ha).log fun y => one_add_ne_zero ha0 y)).differentiable
      (by norm_num)) x
  have e : (fun y => (twistW φ a y : ℂ)) =
      fun y => (φ y : ℂ) - ((Real.log (1 + a y) : ℝ) : ℂ) := by
    funext y
    simp [twistW]
  rw [e, dPartial_sub (f := fun y => (φ y : ℂ))
      (g := fun y => ((Real.log (1 + a y) : ℝ) : ℂ)) dφc dLc j,
    dPartial_ofReal_comp (g := a) (h := fun t => Real.log (1 + t)) da hlog j]

include hφ ha ha0 in
lemma dbarPartial_twistW (j : Fin n) (x : Cn n) :
    dbarPartial j (fun y => (twistW φ a y : ℂ)) x =
      dbarPartial j (fun y => (φ y : ℂ)) x -
        (((1 + a x)⁻¹ : ℝ) : ℂ) * dbarPartial j (fun y => (a y : ℂ)) x := by
  have h1 := one_add_ne_zero ha0 x
  have da : DifferentiableAt ℝ a x := (ha.differentiable (by norm_num)) x
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + a x)⁻¹) (a x) := by
    have h := ((hasDerivAt_id (a x)).const_add 1).log h1
    simpa [one_div] using h
  have dφc : DifferentiableAt ℝ (fun y => (φ y : ℂ)) x :=
    ((contDiff_ofReal hφ).differentiable (by norm_num)) x
  have dLc : DifferentiableAt ℝ (fun y => ((Real.log (1 + a y) : ℝ) : ℂ)) x :=
    ((contDiff_ofReal ((contDiff_const.add ha).log fun y => one_add_ne_zero ha0 y)).differentiable
      (by norm_num)) x
  have e : (fun y => (twistW φ a y : ℂ)) =
      fun y => (φ y : ℂ) - ((Real.log (1 + a y) : ℝ) : ℂ) := by
    funext y
    simp [twistW]
  rw [e, dbarPartial_sub (f := fun y => (φ y : ℂ))
      (g := fun y => ((Real.log (1 + a y) : ℝ) : ℂ)) dφc dLc j,
    dbarPartial_ofReal_comp (g := a) (h := fun t => Real.log (1 + t)) da hlog j]

include hφ ha ha0 in
/-- `ψ_{j k̄} = φ_{j k̄} - a_{j k̄}/(1+a) + a_j conj(a_k)/(1+a)²`. -/
lemma ddbarTest_twistW (j k : Fin n) (x : Cn n) :
    ddbarTest (twistW φ a) j k x =
      ddbarTest φ j k x - (((1 + a x)⁻¹ : ℝ) : ℂ) * ddbarTest a j k x +
        ((((1 + a x)⁻¹) ^ 2 : ℝ) : ℂ) *
          (dPartial j (fun y => (a y : ℂ)) x * star (dPartial k (fun y => (a y : ℂ)) x)) := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have h1 := one_add_ne_zero ha0 x
  have da : DifferentiableAt ℝ a x := (ha.differentiable (by norm_num)) x
  have hinv : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-((1 + a x)⁻¹) ^ 2) (a x) := by
    have h := ((hasDerivAt_id (a x)).const_add 1).inv h1
    have e : -(1 : ℝ) / (1 + id (a x)) ^ 2 = -((1 + a x)⁻¹) ^ 2 := by
      simp only [id]
      field_simp
    rw [e] at h
    exact h
  have hr2 : ContDiff ℝ 2 (fun y => (((1 + a y)⁻¹ : ℝ) : ℂ)) :=
    contDiff_ofReal ((contDiff_const.add ha).inv fun y => one_add_ne_zero ha0 y)
  have hbφ : ContDiff ℝ 1 (dbarPartial k (fun y => (φ y : ℂ))) :=
    contDiff_dbarPartial (contDiff_ofReal hφ) h12 k
  have hba : ContDiff ℝ 1 (dbarPartial k (fun y => (a y : ℂ))) :=
    contDiff_dbarPartial (contDiff_ofReal ha) h12 k
  have d1 : DifferentiableAt ℝ (dbarPartial k (fun y => (φ y : ℂ))) x :=
    (hbφ.differentiable one_ne_zero) x
  have d2 : DifferentiableAt ℝ (fun y => (((1 + a y)⁻¹ : ℝ) : ℂ)) x :=
    (hr2.differentiable (by norm_num)) x
  have d3 : DifferentiableAt ℝ (dbarPartial k (fun y => (a y : ℂ))) x :=
    (hba.differentiable one_ne_zero) x
  have e : dbarPartial k (fun y => (twistW φ a y : ℂ)) =
      fun y => dbarPartial k (fun y => (φ y : ℂ)) y -
        (((1 + a y)⁻¹ : ℝ) : ℂ) * dbarPartial k (fun y => (a y : ℂ)) y :=
    funext fun y => dbarPartial_twistW hφ ha ha0 k y
  unfold ddbarTest
  rw [e, dPartial_sub (f := dbarPartial k (fun y => (φ y : ℂ)))
      (g := fun y => (((1 + a y)⁻¹ : ℝ) : ℂ) * dbarPartial k (fun y => (a y : ℂ)) y) d1
      (d2.mul d3) j,
    dPartial_mul (f := fun y => (((1 + a y)⁻¹ : ℝ) : ℂ))
      (g := dbarPartial k (fun y => (a y : ℂ))) d2 d3 j,
    dPartial_ofReal_comp (g := a) (h := fun t => (1 + t)⁻¹) da hinv j,
    ← star_dPartial_ofReal a k x]
  push_cast
  ring

include hφ ha ha0 in
lemma thetaW_twistW (v : CForm n (q + 1)) (K : MultiIdx n q) (x : Cn n) :
    thetaW (twistW φ a) v K x =
      thetaW φ v K x - (((1 + a x)⁻¹ : ℝ) : ℂ) * contrC a v K x := by
  unfold thetaW contrC
  simp only [dPartial_twistW hφ ha ha0, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

include hφ ha ha0 in
lemma leviC_twistW (v : CForm n (q + 1)) (x : Cn n) :
    leviC (twistW φ a) v x =
      leviC φ v x - (1 + a x)⁻¹ * leviC a v x +
        ((1 + a x)⁻¹) ^ 2 * ∑ K : MultiIdx n q, ‖contrC a v K x‖ ^ 2 := by
  have hns : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hK : ∀ K : MultiIdx n q,
      (∑ j : Fin n, ∑ k : Fin n,
        (ddbarTest (twistW φ a) j k x * cext v j K x * star (cext v k K x)).re) =
      (∑ j : Fin n, ∑ k : Fin n, (ddbarTest φ j k x * cext v j K x * star (cext v k K x)).re) -
        (1 + a x)⁻¹ * (∑ j : Fin n, ∑ k : Fin n,
          (ddbarTest a j k x * cext v j K x * star (cext v k K x)).re) +
        ((1 + a x)⁻¹) ^ 2 * ‖contrC a v K x‖ ^ 2 := by
    intro K
    have hc : (∑ j : Fin n, ∑ k : Fin n,
        ddbarTest (twistW φ a) j k x * cext v j K x * star (cext v k K x)) =
        (∑ j : Fin n, ∑ k : Fin n, ddbarTest φ j k x * cext v j K x * star (cext v k K x)) -
          (((1 + a x)⁻¹ : ℝ) : ℂ) * (∑ j : Fin n, ∑ k : Fin n,
            ddbarTest a j k x * cext v j K x * star (cext v k K x)) +
          ((((1 + a x)⁻¹) ^ 2 : ℝ) : ℂ) * (contrC a v K x * star (contrC a v K x)) := by
      have hcomb : (∑ j : Fin n, ∑ k : Fin n,
          (ddbarTest φ j k x * cext v j K x * star (cext v k K x) -
            (((1 + a x)⁻¹ : ℝ) : ℂ) * (ddbarTest a j k x * cext v j K x * star (cext v k K x)) +
            ((((1 + a x)⁻¹) ^ 2 : ℝ) : ℂ) *
              (dPartial j (fun y => (a y : ℂ)) x * cext v j K x *
                star (dPartial k (fun y => (a y : ℂ)) x * cext v k K x)))) =
          (∑ j : Fin n, ∑ k : Fin n, ddbarTest φ j k x * cext v j K x * star (cext v k K x)) -
          (((1 + a x)⁻¹ : ℝ) : ℂ) * (∑ j : Fin n, ∑ k : Fin n,
            ddbarTest a j k x * cext v j K x * star (cext v k K x)) +
          ((((1 + a x)⁻¹) ^ 2 : ℝ) : ℂ) * (contrC a v K x * star (contrC a v K x)) := by
        unfold contrC
        rw [star_sum, Finset.sum_mul_sum]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [← hcomb]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [ddbarTest_twistW hφ ha ha0 j k x, star_mul']
      ring
    have h := congrArg Complex.re hc
    simp only [Complex.re_sum, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, hns] at h
    exact h
  unfold leviC
  simp only [hK, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end

end CConvexGromov.Standard.Mkh
