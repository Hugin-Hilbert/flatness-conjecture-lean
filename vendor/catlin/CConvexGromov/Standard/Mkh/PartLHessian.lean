-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Foundations.API.Psh
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Part L of the `mkh` project: the `(1,1)` part of the real Hessian

* `hessian11`: for `g : ℂⁿ → ℂ` which is `C²` at `x`, with `B = D²g(x)`,
 `∑_{j,k} g_{j k̄}(x) t_j conj t_k = ¼ (B(t,t) + B(it,it))`.
* `leviFormVec_eq_hessian`: the same for `leviFormVec ρ x t` of a real `ρ`.
* `dFormReal_eq_fderiv`: `∑_j ρ_j(p) t_j = ½ (dρ(p)t - i dρ(p)(it))`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- A vector of `ℂⁿ` as a real combination of the vectors `e_j`, `i e_j`. -/
theorem cn_eq_sum_single (t : Cn n) :
    t = ∑ j : Fin n, ((t.ofLp j).re • EuclideanSpace.single j (1 : ℂ) +
      (t.ofLp j).im • EuclideanSpace.single j Complex.I) := by
  ext i
  simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, PiLp.single_apply, Complex.real_smul]
  rw [Finset.sum_eq_single i]
  · simp [Complex.re_add_im]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- A double sum is determined by the symmetric part of its summand. -/
theorem sum_sum_eq_of_symm {ι : Type*} [Fintype ι] (F G : ι → ι → ℂ)
    (h : ∀ j k, F j k + F k j = G j k + G k j) :
    (∑ j, ∑ k, F j k) = ∑ j, ∑ k, G j k := by
  have h2 : ∀ H : ι → ι → ℂ, (2 : ℂ) * (∑ j, ∑ k, H j k) = ∑ j, ∑ k, (H j k + H k j) := by
    intro H
    have hc : (∑ j, ∑ k, H k j) = ∑ j, ∑ k, H j k := Finset.sum_comm
    simp only [Finset.sum_add_distrib]
    rw [hc]; ring
  have := h2 F
  have hG := h2 G
  have he : (∑ j, ∑ k, (F j k + F k j)) = ∑ j, ∑ k, (G j k + G k j) := by
    simp only [h]
  have h3 : (2 : ℂ) * (∑ j, ∑ k, F j k) = 2 * ∑ j, ∑ k, G j k := by
    rw [this, hG, he]
  exact mul_left_cancel₀ two_ne_zero h3

/-- Facts on the second derivative `B = D²g(x)` of a function which is `C²` at `x`: it is
symmetric, it computes the iterated directional derivatives, and the mixed Wirtinger derivatives. -/
theorem hessian_facts (g : Cn n → ℂ) (x : Cn n) (hg : ContDiffAt ℝ 2 g x) :
    (∀ v w : Cn n, fderiv ℝ (fderiv ℝ g) x v w = fderiv ℝ (fderiv ℝ g) x w v) ∧
    (∀ v w : Cn n, fderiv ℝ (fun y => fderiv ℝ g y v) x w = fderiv ℝ (fderiv ℝ g) x w v) ∧
    (∀ j k : Fin n, dPartial j (dbarPartial k g) x =
      (1 / 4 : ℂ) * (fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
        + Complex.I * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single k Complex.I)
        - Complex.I * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j Complex.I)
            (EuclideanSpace.single k 1)
        + fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j Complex.I)
            (EuclideanSpace.single k Complex.I))) := by
  have hsymm : IsSymmSndFDerivAt ℝ g x := hg.isSymmSndFDerivAt (by simp)
  have hd2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hv : ∀ v : Cn n, HasFDerivAt (fun y => fderiv ℝ g y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ g) x)) x := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hd2
  refine ⟨fun v w => hsymm v w, fun v w => ?_, fun j k => ?_⟩
  · rw [(hv v).fderiv]; rfl
  · have hfun : dbarPartial k g = fun y => (1 / 2 : ℂ) *
        (fderiv ℝ g y (EuclideanSpace.single k 1) +
          Complex.I * fderiv ℝ g y (EuclideanSpace.single k Complex.I)) := by
      funext y; rfl
    have hD : HasFDerivAt (fun y => (1 / 2 : ℂ) *
        (fderiv ℝ g y (EuclideanSpace.single k 1) +
          Complex.I * fderiv ℝ g y (EuclideanSpace.single k Complex.I)))
        ((1 / 2 : ℂ) • ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single k 1)).comp
            (fderiv ℝ (fderiv ℝ g) x) +
          Complex.I • (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single k Complex.I)).comp
            (fderiv ℝ (fderiv ℝ g) x))) x :=
      (((hv (EuclideanSpace.single k 1)).add
        ((hv (EuclideanSpace.single k Complex.I)).const_mul Complex.I)).const_mul (1 / 2 : ℂ))
    unfold dPartial
    rw [hfun, hD.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    linear_combination (-(1 / 4 : ℂ) * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j Complex.I)
      (EuclideanSpace.single k Complex.I)) * Complex.I_sq

/-- `[lem:R-hessian-11]`, in terms of the second derivative `B = D²g(x)`:
`∑_{j,k} g_{j k̄}(x) t_j conj t_k = ¼ (B(t,t) + B(it,it))`. -/
theorem hessian11 (g : Cn n → ℂ) (x : Cn n) (hg : ContDiffAt ℝ 2 g x) (t : Cn n) :
    (∑ j : Fin n, ∑ k : Fin n, dPartial j (dbarPartial k g) x * t.ofLp j * star (t.ofLp k)) =
      (1 / 4 : ℂ) * (fderiv ℝ (fderiv ℝ g) x t t +
        fderiv ℝ (fderiv ℝ g) x (Complex.I • t) (Complex.I • t)) := by
  obtain ⟨hsymm, -, hD⟩ := hessian_facts g x hg
  set B := fderiv ℝ (fderiv ℝ g) x with hB
  have ht := cn_eq_sum_single t
  have hit := cn_eq_sum_single (Complex.I • t)
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]
    at hit
  have hBtt : B t t = ∑ j : Fin n, ∑ k : Fin n,
      (((t.ofLp j).re : ℂ) * (t.ofLp k).re * B (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
      + ((t.ofLp j).re : ℂ) * (t.ofLp k).im *
          B (EuclideanSpace.single j 1) (EuclideanSpace.single k Complex.I)
      + ((t.ofLp j).im : ℂ) * (t.ofLp k).re *
          B (EuclideanSpace.single j Complex.I) (EuclideanSpace.single k 1)
      + ((t.ofLp j).im : ℂ) * (t.ofLp k).im *
          B (EuclideanSpace.single j Complex.I) (EuclideanSpace.single k Complex.I)) := by
    conv_lhs => rw [ht]
    simp only [map_sum, map_add, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      _root_.add_apply, _root_.smul_apply, Complex.real_smul,
      Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hsymm (EuclideanSpace.single k 1) (EuclideanSpace.single j 1),
      hsymm (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j 1),
      hsymm (EuclideanSpace.single k 1) (EuclideanSpace.single j Complex.I),
      hsymm (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j Complex.I)]
    ring
  have hBitit : B (Complex.I • t) (Complex.I • t) = ∑ j : Fin n, ∑ k : Fin n,
      (((t.ofLp j).im : ℂ) * (t.ofLp k).im * B (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
      - ((t.ofLp j).im : ℂ) * (t.ofLp k).re *
          B (EuclideanSpace.single j 1) (EuclideanSpace.single k Complex.I)
      - ((t.ofLp j).re : ℂ) * (t.ofLp k).im *
          B (EuclideanSpace.single j Complex.I) (EuclideanSpace.single k 1)
      + ((t.ofLp j).re : ℂ) * (t.ofLp k).re *
          B (EuclideanSpace.single j Complex.I) (EuclideanSpace.single k Complex.I)) := by
    conv_lhs => rw [hit]
    simp only [map_sum, map_add, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      _root_.add_apply, _root_.smul_apply, Complex.real_smul,
      Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hsymm (EuclideanSpace.single k 1) (EuclideanSpace.single j 1),
      hsymm (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j 1),
      hsymm (EuclideanSpace.single k 1) (EuclideanSpace.single j Complex.I),
      hsymm (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j Complex.I)]
    push_cast
    ring
  rw [hBtt, hBitit, ← Finset.sum_add_distrib, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply sum_sum_eq_of_symm
  intro j k
  rw [hD j k, hD k j, hsymm (EuclideanSpace.single k 1) (EuclideanSpace.single j 1),
    hsymm (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j 1),
    hsymm (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j Complex.I),
    hsymm (EuclideanSpace.single j Complex.I) (EuclideanSpace.single k 1)]
  generalize B (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) = b1
  generalize B (EuclideanSpace.single j 1) (EuclideanSpace.single k Complex.I) = b2
  generalize B (EuclideanSpace.single k 1) (EuclideanSpace.single j Complex.I) = b3
  generalize B (EuclideanSpace.single j Complex.I) (EuclideanSpace.single k Complex.I) = b4
  have hj : t.ofLp j = ((t.ofLp j).re : ℂ) + ((t.ofLp j).im : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  have hk : t.ofLp k = ((t.ofLp k).re : ℂ) + ((t.ofLp k).im : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  have hsj : star (t.ofLp j) = ((t.ofLp j).re : ℂ) - ((t.ofLp j).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hsk : star (t.ofLp k) = ((t.ofLp k).re : ℂ) - ((t.ofLp k).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  generalize ((t.ofLp j).re : ℂ) = aj at *
  generalize ((t.ofLp j).im : ℂ) = bj at *
  generalize ((t.ofLp k).re : ℂ) = ak at *
  generalize ((t.ofLp k).im : ℂ) = bk at *
  rw [hsj, hsk, hj, hk]
  linear_combination (1 / 2 * (-(b1 + b4) * bj * bk + (b2 - b3) * (bj * ak - aj * bk))) *
    Complex.I_sq

/-- `[lem:R-hessian-11]` for a real function: the Levi form is the `(1,1)` part of the real
Hessian. -/
theorem leviFormVec_eq_hessian (ρ : Cn n → ℝ) (x : Cn n) (hρ : ContDiffAt ℝ 2 ρ x) (t : Cn n) :
    leviFormVec ρ x t = (1 / 4 : ℝ) * (fderiv ℝ (fderiv ℝ ρ) x t t +
      fderiv ℝ (fderiv ℝ ρ) x (Complex.I • t) (Complex.I • t)) := by
  have hg : ContDiffAt ℝ 2 (fun y => (ρ y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hρ
  have h := hessian11 (fun y => (ρ y : ℂ)) x hg t
  have hd2 : HasFDerivAt (fderiv ℝ ρ) (fderiv ℝ (fderiv ℝ ρ) x) x :=
    ((hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hfd : fderiv ℝ (fun y => (ρ y : ℂ)) =
      fun y => (ContinuousLinearMap.compL ℝ (Cn n) ℝ ℂ Complex.ofRealCLM) (fderiv ℝ ρ y) := by
    funext y; rw [fderiv_ofReal_comp]; rfl
  have hB : fderiv ℝ (fderiv ℝ (fun y => (ρ y : ℂ))) x =
      (ContinuousLinearMap.compL ℝ (Cn n) ℝ ℂ Complex.ofRealCLM).comp
        (fderiv ℝ (fderiv ℝ ρ) x) := by
    rw [hfd]
    exact ((ContinuousLinearMap.compL ℝ (Cn n) ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp x
      hd2).fderiv
  rw [hB] at h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    Complex.ofRealCLM_apply] at h
  unfold leviFormVec
  have h2 : (∑ j : Fin n, ∑ k : Fin n,
      (ddbarTest ρ j k x * t.ofLp j * star (t.ofLp k)).re) =
      (∑ j : Fin n, ∑ k : Fin n,
        dPartial j (dbarPartial k (fun y => (ρ y : ℂ))) x * t.ofLp j * star (t.ofLp k)).re := by
    simp only [Complex.re_sum]; rfl
  rw [h2, h]
  rw [← Complex.ofReal_add, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The `(1,0)`-differential of a real function in terms of its real differential:
`∑_j ρ_j(p) t_j = ½ (dρ(p)t - i dρ(p)(it))`. -/
theorem dFormReal_eq_fderiv (ρ : Cn n → ℝ) (p t : Cn n) :
    dFormReal ρ p t = (1 / 2 : ℂ) * ((fderiv ℝ ρ p t : ℝ) -
      Complex.I * (fderiv ℝ ρ p (Complex.I • t) : ℝ)) := by
  have ht := cn_eq_sum_single t
  have hit := cn_eq_sum_single (Complex.I • t)
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]
    at hit
  have h1 : fderiv ℝ ρ p t = ∑ j : Fin n,
      ((t.ofLp j).re * fderiv ℝ ρ p (EuclideanSpace.single j 1) +
        (t.ofLp j).im * fderiv ℝ ρ p (EuclideanSpace.single j Complex.I)) := by
    conv_lhs => rw [ht]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
  have h2 : fderiv ℝ ρ p (Complex.I • t) = ∑ j : Fin n,
      (-(t.ofLp j).im * fderiv ℝ ρ p (EuclideanSpace.single j 1) +
        (t.ofLp j).re * fderiv ℝ ρ p (EuclideanSpace.single j Complex.I)) := by
    conv_lhs => rw [hit]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
  rw [h1, h2]
  unfold dFormReal dPartial
  simp only [fderiv_ofReal_comp, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : t.ofLp j = ((t.ofLp j).re : ℂ) + ((t.ofLp j).im : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  generalize ((t.ofLp j).re : ℂ) = aj at *
  generalize ((t.ofLp j).im : ℂ) = bj at *
  rw [hj]
  linear_combination (-(1 / 2 : ℂ) * bj *
    (fderiv ℝ ρ p (EuclideanSpace.single j Complex.I) : ℝ)) * Complex.I_sq

end CConvexGromov.Standard.Mkh
