import CConvexGromov.Standard.Mkh.IbpTwice

/-!
# Weighted integration by parts without cut-off (Part A of the plan `mkh`)
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- Hermitian symmetry of the complex Hessian of a real `C²` function. -/
theorem star_ddbarTest (φ : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ) (j k : Fin n) (x : Cn n) :
    star (ddbarTest φ j k x) = ddbarTest φ k j x := by
  rw [← dbarPartial_dPartial_ofReal_eq_star_ddbarTest φ k j x]
  exact (dPartial_dbarPartial_comm (contDiff_ofReal hφ) k j x).symm

lemma star_wE (φ : Cn n → ℝ) (x : Cn n) : star (wE φ x) = wE φ x := Complex.conj_ofReal _

lemma deltaW_eq_zero_of_notMem_tsupport (φ : Cn n → ℝ) {g : Cn n → ℂ} {x : Cn n}
    (hx : x ∉ tsupport g) (k : Fin n) : deltaW φ k g x = 0 := by
  unfold deltaW
  rw [(eq_zero_of_notMem_tsupport hx k).1, (eq_zero_of_notMem_tsupport hx k).2.2]
  simp

lemma hasCompactSupport_deltaW (φ : Cn n → ℝ) {g : Cn n → ℂ} (hg : HasCompactSupport g)
    (k : Fin n) : HasCompactSupport (deltaW φ k g) :=
  hg.mono' fun x hx => by_contra fun h => hx (deltaW_eq_zero_of_notMem_tsupport φ h k)

lemma hasCompactSupport_dbarPartial {g : Cn n → ℂ} (hg : HasCompactSupport g) (k : Fin n) :
    HasCompactSupport (dbarPartial k g) :=
  hg.mono' ((subset_tsupport _).trans (tsupport_dbarPartial_subset k g))

lemma hasCompactSupport_dPartial {g : Cn n → ℂ} (hg : HasCompactSupport g) (k : Fin n) :
    HasCompactSupport (dPartial k g) :=
  hg.mono' ((subset_tsupport _).trans (tsupport_dPartial_subset k g))

/-- Weighted integration by parts, second form: `-δ_j` is the formal adjoint of `∂̄_j` in
`L²(e^{-φ})`. -/
theorem integral_dbarPartial_mul_star {φ : Cn n → ℝ} (hφ : ContDiff ℝ 1 φ) {A B : Cn n → ℂ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hAc : HasCompactSupport A) (j : Fin n) :
    (∫ x, dbarPartial j A x * star (B x) * wE φ x) =
      -∫ x, A x * star (deltaW φ j B x) * wE φ x := by
  have h := integral_deltaW_mul_star hφ hB hA hAc j
  have h1 : ∀ F : Cn n → ℂ, (∫ x, star (F x)) = star (∫ x, F x) := fun F => integral_conj
  have e1 : (∫ x, dbarPartial j A x * star (B x) * wE φ x) =
      ∫ x, star (B x * star (dbarPartial j A x) * wE φ x) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      show _ = star (B x * star (dbarPartial j A x) * wE φ x)
      rw [star_mul', star_mul', star_star, star_wE]; ring)
  have e2 : (∫ x, A x * star (deltaW φ j B x) * wE φ x) =
      ∫ x, star (deltaW φ j B x * star (A x) * wE φ x) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      show _ = star (deltaW φ j B x * star (A x) * wE φ x)
      rw [star_mul', star_mul', star_star, star_wE]; ring)
  have h' : (∫ x, B x * star (dbarPartial j A x) * wE φ x) =
      -∫ x, deltaW φ j B x * star (A x) * wE φ x := by rw [h, neg_neg]
  rw [e1, e2, h1, h1, h', star_neg]

/-- The commutator `δ_k ∂̄_j - ∂̄_j δ_k = φ_{k j̄}`. -/
theorem deltaW_dbarPartial_sub (φ : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ) (B : Cn n → ℂ)
    (hB : ContDiff ℝ 2 B) (j k : Fin n) (x : Cn n) :
    deltaW φ k (dbarPartial j B) x - dbarPartial j (deltaW φ k B) x = ddbarTest φ k j x * B x := by
  rw [dbarPartial_deltaW φ hφ B hB j k x, star_ddbarTest φ hφ j k x]
  ring

/-- Two weighted integrations by parts for compactly supported `C²` functions:
`∫ δ_j f conj(δ_k g) e^{-φ} = ∫ ∂̄_k f conj(∂̄_j g) e^{-φ} + ∫ φ_{j k̄} f conj g e^{-φ}`. -/
theorem ibp_twice (φ : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ) (f g : Cn n → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f)
    (hgc : HasCompactSupport g) (j k : Fin n) :
    (∫ x, deltaW φ j f x * star (deltaW φ k g x) * wE φ x) =
      (∫ x, dbarPartial k f x * star (dbarPartial j g x) * wE φ x) +
        ∫ x, ddbarTest φ j k x * f x * star (g x) * wE φ x := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 (dbarPartial j g) := contDiff_dbarPartial hg h12 j
  have W1 := integral_deltaW_mul_star hφ1 hf1 (contDiff_deltaW hφ hg k)
    (hasCompactSupport_deltaW φ hgc k) j
  have W2 := integral_dbarPartial_mul_star hφ1 hf1 hh1 hfc k
  have cf : Continuous f := hf1.continuous
  have cg : Continuous g := hg1.continuous
  have cE : Continuous (wE φ) := (contDiff_wE hφ1).continuous
  have cδh : Continuous (deltaW φ k (dbarPartial j g)) := continuous_deltaW hφ1 hh1 k
  have cL : Continuous (ddbarTest φ j k) :=
    (contDiff_dPartial (contDiff_dbarPartial (contDiff_ofReal hφ) h12 k) h01 j).continuous
  have cs : ∀ {u : Cn n → ℂ}, Continuous u → Continuous fun x => star (u x) :=
    fun hu => continuous_star.comp hu
  have i1 : Integrable (fun x => f x * star (deltaW φ k (dbarPartial j g) x) * wE φ x) volume :=
    integrable_of_vanish hfc ((cf.mul (cs cδh)).mul cE)
      fun x hx => by simp [(eq_zero_of_notMem_tsupport hx j).1]
  have i2 : Integrable (fun x => ddbarTest φ j k x * f x * star (g x) * wE φ x) volume :=
    integrable_of_vanish hfc (((cL.mul cf).mul (cs cg)).mul cE)
      fun x hx => by simp [(eq_zero_of_notMem_tsupport hx j).1]
  have e : (∫ x, f x * star (dbarPartial j (deltaW φ k g) x) * wE φ x) =
      (∫ x, f x * star (deltaW φ k (dbarPartial j g) x) * wE φ x) -
        ∫ x, ddbarTest φ j k x * f x * star (g x) * wE φ x := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show f x * star (dbarPartial j (deltaW φ k g) x) * wE φ x =
      f x * star (deltaW φ k (dbarPartial j g) x) * wE φ x -
        ddbarTest φ j k x * f x * star (g x) * wE φ x
    rw [dbarPartial_deltaW φ hφ g hg j k x, star_sub, star_mul', star_star]
    ring
  rw [W1, e, W2]
  ring

end CConvexGromov.Standard.Mkh
