-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.Wirtinger
import CConvexGromov.Foundations.API.Psh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Part B helpers: chain rules for `α ∘ ρ` and the profiles `alpha1`, `cutTheta`

* `dPartial_comp_real`, `dbarPartial_comp_real`, `ddbarTest_comp_real`: Wirtinger chain rules for
 `α ∘ ρ` with `α : ℝ → ℝ`, `ρ : ℂⁿ → ℝ`;
* `dPhiContract_comp_real`, `wedgeC_comp_real`, `leviFormForm_comp_real`;
* `exists_bound_deriv_of_const_outside`: a `C¹` function on `ℝ` that is constant on `(-∞, a)` and on
 `(b, ∞)` has bounded derivative;
* properties of `alpha1` and `cutTheta`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n q : ℕ}

/-! ### Chain rules -/

lemma fderiv_comp_real {α : ℝ → ℝ} {ρ : Cn n → ℝ} {x : Cn n}
    (hα : DifferentiableAt ℝ α (ρ x)) (hρ : DifferentiableAt ℝ ρ x) :
    fderiv ℝ (fun y => α (ρ y)) x = deriv α (ρ x) • fderiv ℝ ρ x :=
  (hα.hasDerivAt.comp_hasFDerivAt x hρ.hasFDerivAt).fderiv

lemma dPartial_comp_real {α : ℝ → ℝ} {ρ : Cn n → ℝ} {x : Cn n}
    (hα : DifferentiableAt ℝ α (ρ x)) (hρ : DifferentiableAt ℝ ρ x) (j : Fin n) :
    dPartial j (fun y => ((α (ρ y) : ℝ) : ℂ)) x =
      ((deriv α (ρ x) : ℝ) : ℂ) * dPartial j (fun y => (ρ y : ℂ)) x := by
  unfold dPartial
  rw [fderiv_ofReal_comp (fun y => α (ρ y)), fderiv_ofReal_comp ρ, fderiv_comp_real hα hρ]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

lemma dbarPartial_comp_real {α : ℝ → ℝ} {ρ : Cn n → ℝ} {x : Cn n}
    (hα : DifferentiableAt ℝ α (ρ x)) (hρ : DifferentiableAt ℝ ρ x) (j : Fin n) :
    dbarPartial j (fun y => ((α (ρ y) : ℝ) : ℂ)) x =
      ((deriv α (ρ x) : ℝ) : ℂ) * dbarPartial j (fun y => (ρ y : ℂ)) x := by
  unfold dbarPartial
  rw [fderiv_ofReal_comp (fun y => α (ρ y)), fderiv_ofReal_comp ρ, fderiv_comp_real hα hρ]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

lemma ddbarTest_comp_real {α : ℝ → ℝ} {ρ : Cn n → ℝ} (hα : ContDiff ℝ 2 α)
    (hρ : ContDiff ℝ 2 ρ) (j k : Fin n) (x : Cn n) :
    ddbarTest (fun y => α (ρ y)) j k x =
      ((deriv α (ρ x) : ℝ) : ℂ) * ddbarTest ρ j k x +
        ((deriv (deriv α) (ρ x) : ℝ) : ℂ) *
          (dPartial j (fun y => (ρ y : ℂ)) x * dbarPartial k (fun y => (ρ y : ℂ)) x) := by
  have hα1 : Differentiable ℝ α := hα.differentiable (by norm_num)
  have hρ1 : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hdα : ContDiff ℝ 1 (deriv α) := by
    have h2 : ContDiff ℝ (1 + 1) α := by rw [one_add_one_eq_two]; exact hα
    exact (contDiff_succ_iff_deriv.1 h2).2.2
  have hdα1 : Differentiable ℝ (deriv α) := hdα.differentiable (by norm_num)
  have hfun : dbarPartial k (fun y => ((α (ρ y) : ℝ) : ℂ)) =
      fun y => ((deriv α (ρ y) : ℝ) : ℂ) * dbarPartial k (fun y => (ρ y : ℂ)) y := by
    funext y
    exact dbarPartial_comp_real (hα1 _) (hρ1 _) k
  unfold ddbarTest
  rw [hfun]
  have hf : DifferentiableAt ℝ (fun y => ((deriv α (ρ y) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x ((hdα1 _).comp x (hρ1 x))
  have hg : DifferentiableAt ℝ (dbarPartial k (fun y => (ρ y : ℂ))) x :=
    ((contDiff_dbarPartial (contDiff_ofReal hρ) (m := 1) (by norm_num) k).differentiable
      (by norm_num)) x
  rw [dPartial_mul hf hg j, dPartial_comp_real (hdα1 _) (hρ1 x) j]
  ring

/-- `∂(α∘ρ) ⌟ u = α'(ρ) ∂ρ ⌟ u`. -/
lemma dPhiContract_comp_real {α : ℝ → ℝ} {ρ : Cn n → ℝ} {x : Cn n}
    (hα : DifferentiableAt ℝ α (ρ x)) (hρ : DifferentiableAt ℝ ρ x) (u : L2Form n (q + 1))
    (K : MultiIdx n q) :
    dPhiContract (fun y => α (ρ y)) u K x =
      ((deriv α (ρ x) : ℝ) : ℂ) * dPhiContract ρ u K x := by
  unfold dPhiContract
  simp only []
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dPartial_comp_real hα hρ j]
  ring

/-- `∂̄(α∘ρ) ∧ v = α'(ρ) ∂̄ρ ∧ v`. -/
lemma wedgeC_comp_real {α : ℝ → ℝ} {ρ : Cn n → ℝ} {x : Cn n}
    (hα : DifferentiableAt ℝ α (ρ x)) (hρ : DifferentiableAt ℝ ρ x) (v : CForm n q)
    (J : MultiIdx n (q + 1)) :
    wedgeC (fun y => α (ρ y)) v J x = ((deriv α (ρ x) : ℝ) : ℂ) * wedgeC ρ v J x := by
  unfold wedgeC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dbarPartial_comp_real hα hρ j]
  ring

/-- `ℒ^{α∘ρ}(u) = α'(ρ) ℒ^ρ(u) + α''(ρ) |∂ρ ⌟ u|²`. -/
lemma leviFormForm_comp_real {α : ℝ → ℝ} {ρ : Cn n → ℝ} (hα : ContDiff ℝ 2 α)
    (hρ : ContDiff ℝ 2 ρ) (u : L2Form n (q + 1)) (x : Cn n) :
    leviFormForm (fun y => α (ρ y)) u x =
      deriv α (ρ x) * leviFormForm ρ u x +
        deriv (deriv α) (ρ x) * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2 := by
  unfold leviFormForm dPhiContract
  simp only []
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  set e : Fin n → ℂ := fun j =>
    formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K with he
  set r : Fin n → ℂ := fun j => dPartial j (fun y => (ρ y : ℂ)) x with hr
  have hnorm : (‖∑ j : Fin n, r j * e j‖ ^ 2 : ℝ) =
      ∑ j : Fin n, ∑ k : Fin n, (r j * e j * star (r k * e k)).re := by
    have h1 : ((‖∑ j : Fin n, r j * e j‖ ^ 2 : ℝ) : ℂ) =
        (∑ j : Fin n, r j * e j) * star (∑ k : Fin n, r k * e k) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (‖∑ j : Fin n, r j * e j‖ ^ 2 : ℝ) =
        ((∑ j : Fin n, r j * e j) * star (∑ k : Fin n, r k * e k)).re := by
      rw [← h1, Complex.ofReal_re]
    rw [h2, star_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum]
  rw [hnorm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ddbarTest_comp_real hα hρ j k x, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul,
    ← Complex.add_re]
  congr 1
  have hstar : star (r k) = dbarPartial k (fun y => (ρ y : ℂ)) x := star_dPartial_ofReal ρ k x
  rw [star_mul', hstar]
  ring

/-! ### Profiles -/

/-- A `C¹` function on `ℝ` that is constant on `(-∞, a)` and on `(b, ∞)` has bounded derivative. -/
lemma exists_bound_deriv_of_const_outside {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b c₁ c₂ : ℝ)
    (h₁ : ∀ s, s < a → f s = c₁) (h₂ : ∀ s, b < s → f s = c₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |deriv f s| ≤ M := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Set.Icc a b
  · exact (hM s hs).trans (le_max_left _ _)
  · have h0 : deriv f s = 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · have : f =ᶠ[𝓝 s] fun _ => c₁ := by
          filter_upwards [Iio_mem_nhds hs] with t ht using h₁ t ht
        rw [this.deriv_eq, deriv_const]
      · have : f =ᶠ[𝓝 s] fun _ => c₂ := by
          filter_upwards [Ioi_mem_nhds hs] with t ht using h₂ t ht
        rw [this.deriv_eq, deriv_const]
    rw [h0, abs_zero]; exact le_max_right _ _

/-- The derivative of a `C¹` function vanishes on the closure of an open half-line on which the
function is constant. -/
lemma deriv_eq_zero_of_const_Iic {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a c : ℝ)
    (h : ∀ s, s < a → f s = c) : ∀ s, s ≤ a → deriv f s = 0 := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcl : IsClosed {s : ℝ | deriv f s = 0} := isClosed_eq hcont continuous_const
  have hsub : Set.Iio a ⊆ {s : ℝ | deriv f s = 0} := by
    intro s hs
    have : f =ᶠ[𝓝 s] fun _ => c := by
      filter_upwards [Iio_mem_nhds hs] with t ht using h t ht
    show deriv f s = 0
    rw [this.deriv_eq, deriv_const]
  intro s hs
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Iio] at this
  exact this hs

lemma deriv_eq_zero_of_const_Ici {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (b c : ℝ)
    (h : ∀ s, b < s → f s = c) : ∀ s, b ≤ s → deriv f s = 0 := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcl : IsClosed {s : ℝ | deriv f s = 0} := isClosed_eq hcont continuous_const
  have hsub : Set.Ioi b ⊆ {s : ℝ | deriv f s = 0} := by
    intro s hs
    have : f =ᶠ[𝓝 s] fun _ => c := by
      filter_upwards [Ioi_mem_nhds hs] with t ht using h t ht
    show deriv f s = 0
    rw [this.deriv_eq, deriv_const]
  intro s hs
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioi] at this
  exact this hs

lemma contDiff_alpha1 : ContDiff ℝ ∞ alpha1 :=
  Real.smoothTransition.contDiff.comp contDiff_neg

lemma alpha1_nonneg (s : ℝ) : 0 ≤ alpha1 s := Real.smoothTransition.nonneg _

lemma alpha1_le_one (s : ℝ) : alpha1 s ≤ 1 := Real.smoothTransition.le_one _

lemma alpha1_eq_one {s : ℝ} (hs : s ≤ -1) : alpha1 s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma alpha1_eq_zero {s : ℝ} (hs : 0 ≤ s) : alpha1 s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma antitone_alpha1 : Antitone alpha1 := fun _ _ h =>
  Real.smoothTransition.monotone (neg_le_neg h)

lemma deriv_alpha1_nonpos (s : ℝ) : deriv alpha1 s ≤ 0 := antitone_alpha1.deriv_nonpos

lemma contDiff_deriv_alpha1 : ContDiff ℝ ∞ (deriv alpha1) :=
  (contDiff_infty_iff_deriv.1 contDiff_alpha1).2

/-- `α₁' = 0` on `(-∞, -1]` and on `[0, ∞)`. -/
lemma deriv_alpha1_eq_zero {s : ℝ} (hs : s ≤ -1 ∨ 0 ≤ s) : deriv alpha1 s = 0 := by
  have h1 : ContDiff ℝ 1 alpha1 := contDiff_alpha1.of_le (by exact_mod_cast le_top)
  rcases hs with hs | hs
  · exact deriv_eq_zero_of_const_Iic h1 (-1) 1 (fun t ht => alpha1_eq_one ht.le) s hs
  · exact deriv_eq_zero_of_const_Ici h1 0 0 (fun t ht => alpha1_eq_zero ht.le) s hs

/-- `α₁'' = 0` on `(-∞, -1]` and on `[0, ∞)`. -/
lemma deriv_deriv_alpha1_eq_zero {s : ℝ} (hs : s ≤ -1 ∨ 0 ≤ s) :
    deriv (deriv alpha1) s = 0 := by
  have h1 : ContDiff ℝ 1 (deriv alpha1) := contDiff_deriv_alpha1.of_le (by exact_mod_cast le_top)
  rcases hs with hs | hs
  · exact deriv_eq_zero_of_const_Iic h1 (-1) 0
      (fun t ht => deriv_alpha1_eq_zero (Or.inl ht.le)) s hs
  · exact deriv_eq_zero_of_const_Ici h1 0 0
      (fun t ht => deriv_alpha1_eq_zero (Or.inr ht.le)) s hs

/-- The quantitative bounds for the twist profile. -/
lemma exists_bound_alpha1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |alpha1 s| ≤ C * s ^ 2 ∧
    |deriv alpha1 s| ≤ C * |s| ∧ |deriv (deriv alpha1) s| ≤ C := by
  have h1 : ContDiff ℝ 1 (deriv alpha1) := contDiff_deriv_alpha1.of_le (by exact_mod_cast le_top)
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_of_const_outside h1 (-1) 0 0 0
    (fun t ht => deriv_alpha1_eq_zero (Or.inl ht.le))
    (fun t ht => deriv_alpha1_eq_zero (Or.inr ht.le))
  have hd1 : ∀ s, |deriv alpha1 s| ≤ M * |s| := by
    intro s
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv alpha1) (s := Set.univ)
      (C := M) (fun x _ => (h1.differentiable one_ne_zero) x)
      (fun x _ => by simpa using hM x) convex_univ (Set.mem_univ 0) (Set.mem_univ s)
    rw [deriv_alpha1_eq_zero (Or.inr le_rfl)] at h
    simpa using h
  refine ⟨M, hM0, fun s => ⟨?_, hd1 s, hM s⟩⟩
  have h0 : ContDiff ℝ 1 alpha1 := contDiff_alpha1.of_le (by exact_mod_cast le_top)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := alpha1) (s := Set.uIcc 0 s)
    (C := M * |s|) (fun x _ => (h0.differentiable one_ne_zero) x)
    (fun x hx => by
      have hx' : |x| ≤ |s| := by
        rcases Set.mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      exact (by simpa using hd1 x : ‖deriv alpha1 x‖ ≤ M * |x|).trans
        (mul_le_mul_of_nonneg_left hx' hM0))
    (convex_uIcc 0 s) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [alpha1_eq_zero le_rfl] at h
  have h' : |alpha1 s| ≤ M * |s| * |s| := by simpa using h
  calc |alpha1 s| ≤ M * |s| * |s| := h'
    _ = M * s ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

lemma contDiff_cutTheta : ContDiff ℝ ∞ cutTheta :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma cutTheta_nonneg (s : ℝ) : 0 ≤ cutTheta s := Real.smoothTransition.nonneg _

lemma cutTheta_le_one (s : ℝ) : cutTheta s ≤ 1 := Real.smoothTransition.le_one _

lemma cutTheta_eq_one {s : ℝ} (hs : s ≤ -1) : cutTheta s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cutTheta_eq_zero {s : ℝ} (hs : -(1 / 2 : ℝ) ≤ s) : cutTheta s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `λ' = 0` on `(-∞, -1]` and on `[-1/2, ∞)`. -/
lemma deriv_cutTheta_eq_zero {s : ℝ} (hs : s ≤ -1 ∨ -(1 / 2 : ℝ) ≤ s) : deriv cutTheta s = 0 := by
  have h1 : ContDiff ℝ 1 cutTheta := contDiff_cutTheta.of_le (by exact_mod_cast le_top)
  rcases hs with hs | hs
  · exact deriv_eq_zero_of_const_Iic h1 (-1) 1 (fun t ht => cutTheta_eq_one ht.le) s hs
  · exact deriv_eq_zero_of_const_Ici h1 (-(1 / 2)) 0 (fun t ht => cutTheta_eq_zero ht.le) s hs

lemma exists_bound_deriv_cutTheta : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv cutTheta s| ≤ C :=
  exists_bound_deriv_of_const_outside (contDiff_cutTheta.of_le (by exact_mod_cast le_top))
    (-1) (-(1 / 2)) 1 0 (fun _ ht => cutTheta_eq_one ht.le) (fun _ ht => cutTheta_eq_zero ht.le)

end CConvexGromov.Standard.Mkh
