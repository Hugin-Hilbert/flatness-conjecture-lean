-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.KohnNirenberg.K1Defs
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The shear chart (helpers for node 18.27.11)

For `S : ShearData n` with `Φ = S.shear`, `Φ x = x - h x • e`:
smoothness, Lipschitz bounds, measure preservation (change of variables with Jacobian `1`),
the composition operators on `L²`, the chain rule for the fields `X_v`, integration by parts,
the decomposition `∂̄_k = P⁰_k + c_k ∂_e` and the properties of `c_k`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-! ### General facts -/

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative of an `e`-invariant function is `e`-invariant. -/
theorem k11_fderiv_add_of_invariant {g : E → F} {e : E}
    (hinv : ∀ (x : E) (t : ℝ), g (x + t • e) = g x) (x : E) (t : ℝ) :
    fderiv ℝ g (x + t • e) = fderiv ℝ g x := by
  have hfun : (fun y => g (y + t • e)) = g := funext fun y => hinv y t
  rw [← fderiv_comp_add_right, hfun]

/-- The derivative of an `e`-invariant function vanishes in the direction `e`. -/
theorem k11_fderiv_apply_eq_zero_of_invariant {g : E → F} {e : E}
    (hinv : ∀ (x : E) (t : ℝ), g (x + t • e) = g x) {x : E} (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ g x e = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e) := by
    simpa using hg.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => g (x + t • e)) (fderiv ℝ g x e) 0 :=
    h0.comp_hasDerivAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => g (x + t • e)) 0 0 := by
    have hfun : (fun t : ℝ => g (x + t • e)) = fun _ => g x := funext fun t => hinv x t
    rw [hfun]
    exact hasDerivAt_const _ _
  exact h2.unique h3

/-- The determinant of a rank-one perturbation of the identity (copy of `lem_18_23_33_det`). -/
theorem k11_det_id_add_smulRight [FiniteDimensional ℝ E] (φ : E →L[ℝ] ℝ) (e : E) :
    (ContinuousLinearMap.id ℝ E + φ.smulRight e).det = 1 + φ e := by
  classical
  let b := Module.finBasis ℝ E
  have hM : LinearMap.toMatrix b b
      ((ContinuousLinearMap.id ℝ E + φ.smulRight e : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      1 + Matrix.replicateCol Unit (fun i => b.repr e i) *
        Matrix.replicateRow Unit (fun j => φ (b j)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [Matrix.mul_apply, Matrix.one_apply, Finsupp.single_apply, mul_comm, eq_comm]
  have h1 : (ContinuousLinearMap.id ℝ E + φ.smulRight e).det =
      (LinearMap.toMatrix b b
        ((ContinuousLinearMap.id ℝ E + φ.smulRight e : E →L[ℝ] E) : E →ₗ[ℝ] E)).det :=
    (LinearMap.det_toMatrix b _).symm
  rw [h1, hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  have h2 : φ e = φ (∑ j, b.repr e j • b j) := by rw [b.sum_repr]
  rw [h2, map_sum]
  simp [dotProduct, mul_comm]

end General

variable {n : ℕ}

/-- A directional derivative of a `C¹` function is continuous. -/
theorem k11_cont_fderiv_apply {f : Cn n → ℂ} (hf : ContDiff ℝ 1 f) (v : Cn n) :
    Continuous (fun x => fderiv ℝ f x v) :=
  ((ContinuousLinearMap.apply ℝ ℂ v).continuous).comp (hf.continuous_fderiv one_ne_zero)

/-- Integration by parts in one direction, for `C¹` functions, one of them compactly
supported. -/
theorem k11_ibp_dir (v : Cn n) {f g : Cn n → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    ∫ x, fderiv ℝ f x v * g x = -∫ x, f x * fderiv ℝ g x v := by
  have hdf := k11_cont_fderiv_apply hf v
  have hdg := k11_cont_fderiv_apply hg v
  have hdgc : HasCompactSupport (fun x => fderiv ℝ g x v) := hgc.fderiv_apply (𝕜 := ℝ) v
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) ?_ ?_ ?_
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x),
    neg_neg]
  · exact (hdf.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  · exact (hf.continuous.mul hdg).integrable_of_hasCompactSupport hdgc.mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left

/-- Change of variables for `x ↦ x + g(x) e` with `∂_e g = 0`: the Jacobian is `1`. -/
theorem k11_volume_image {F : Cn n → Cn n} {g : Cn n → ℝ} {e : Cn n}
    (hF : ∀ x, F x = x + g x • e) (hFi : Function.Injective F) (hg : Differentiable ℝ g)
    (hge : ∀ x, fderiv ℝ g x e = 0) {s : Set (Cn n)} (hs : MeasurableSet s) :
    volume (F '' s) = volume s := by
  have hd : ∀ x, HasFDerivAt F
      (ContinuousLinearMap.id ℝ (Cn n) + (fderiv ℝ g x).smulRight e) x := by
    intro x
    have hF' : F = fun y => y + g y • e := funext hF
    rw [hF']
    exact (hasFDerivAt_id x).add ((hg x).hasFDerivAt.smul_const e)
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun x _ => (hd x).hasFDerivWithinAt) hFi.injOn]
  simp [k11_det_id_add_smulRight, hge]

/-- The real coordinates of a vector of `ℂⁿ`. -/
theorem k11_real_decomp (v : Cn n) :
    v = ∑ k, ((v k).re • EuclideanSpace.single k (1 : ℂ) +
      (v k).im • EuclideanSpace.single k Complex.I) := by
  ext j
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, PiLp.ofLp_single, WithLp.ofLp_sum,
    WithLp.ofLp_add, WithLp.ofLp_smul]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [Pi.single_eq_same, Complex.real_smul, mul_one]
  exact (Complex.re_add_im _).symm

namespace ShearData

variable (S : ShearData n)

theorem k11_differentiable_h : Differentiable ℝ S.h := S.smooth.differentiable (by simp)

theorem k11_contDiff_shear : ContDiff ℝ ∞ (S.shear : Cn n → Cn n) := by
  show ContDiff ℝ ∞ (fun x => x - S.h x • S.e)
  exact contDiff_id.sub (S.smooth.smul contDiff_const)

theorem k11_contDiff_shear_symm : ContDiff ℝ ∞ (S.shear.symm : Cn n → Cn n) := by
  show ContDiff ℝ ∞ (fun x => x + S.h x • S.e)
  exact contDiff_id.add (S.smooth.smul contDiff_const)

theorem k11_fderiv_h_add (x : Cn n) (t : ℝ) : fderiv ℝ S.h (x + t • S.e) = fderiv ℝ S.h x :=
  k11_fderiv_add_of_invariant S.invariant x t

theorem k11_fderiv_h_e (x : Cn n) : fderiv ℝ S.h x S.e = 0 :=
  k11_fderiv_apply_eq_zero_of_invariant S.invariant (S.k11_differentiable_h x)

/-- `Dh` vanishes for large `|x'|`. -/
theorem k11_fderiv_h_far : ∃ R : ℝ, ∀ x, R ≤ ‖tanPart S.e x‖ → fderiv ℝ S.h x = 0 := by
  obtain ⟨R, hR⟩ := S.tanSupport
  refine ⟨R + 1, fun x hx => ?_⟩
  have hopen : IsOpen {y : Cn n | R < ‖tanPart S.e y‖} :=
    isOpen_lt continuous_const (continuous_tanPart S.e).norm
  have hmem : x ∈ {y : Cn n | R < ‖tanPart S.e y‖} := by
    show R < ‖tanPart S.e x‖; linarith
  have hev : S.h =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hmem) fun y hy => hR y (le_of_lt hy)
  rw [hev.fderiv_eq]
  exact fderiv_const_apply _

/-- `Dh` is bounded: it is continuous, `e`-invariant and vanishes for large `|x'|`. -/
theorem k11_fderiv_h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ S.h x‖ ≤ C := by
  obtain ⟨R, hR⟩ := S.k11_fderiv_h_far
  have hc : Continuous (fderiv ℝ S.h) := S.smooth.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases h : R ≤ ‖tanPart S.e x‖
  · rw [hR x h]; simp
  · have hx : fderiv ℝ S.h x = fderiv ℝ S.h (tanPart S.e x) := by
      rw [tanPart, sub_eq_add_neg, ← neg_smul, S.k11_fderiv_h_add]
    rw [hx]
    refine (hC _ ?_).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff]
    exact (not_le.mp h).le

theorem k11_lipschitz_h : ∃ K : ℝ≥0, LipschitzWith K S.h := by
  obtain ⟨C, hC0, hC⟩ := S.k11_fderiv_h_bound
  refine ⟨C.toNNReal, lipschitzWith_of_nnnorm_fderiv_le S.k11_differentiable_h fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC0]
  exact hC x

theorem k11_lipschitz_aux {g : Cn n → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (e : Cn n)
    (he : ‖e‖ = 1) (c : ℝ) (hc : |c| = 1) :
    LipschitzWith (1 + K) (fun x => x + (c * g x) • e) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : x + (c * g x) • e - (y + (c * g y) • e) = (x - y) + (c * (g x - g y)) • e := by
    rw [mul_sub, sub_smul]; abel
  have h2 : |g x - g y| ≤ K * ‖x - y‖ := by
    have := hg.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm] at this
  rw [h1]
  calc ‖(x - y) + (c * (g x - g y)) • e‖ ≤ ‖x - y‖ + ‖(c * (g x - g y)) • e‖ := norm_add_le _ _
    _ = ‖x - y‖ + |g x - g y| := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, hc, one_mul]
    _ ≤ ‖x - y‖ + K * ‖x - y‖ := by linarith
    _ = (↑(1 + K) : ℝ) * ‖x - y‖ := by push_cast; ring

theorem k11_lipschitz : ∃ K : ℝ≥0, LipschitzWith K S.shear ∧ LipschitzWith K S.shear.symm := by
  obtain ⟨K, hK⟩ := S.k11_lipschitz_h
  refine ⟨1 + K, ?_, ?_⟩
  · have hfun : (S.shear : Cn n → Cn n) = fun x => x + ((-1) * S.h x) • S.e := by
      funext x; simp [sub_eq_add_neg, neg_smul]
    rw [hfun]
    exact k11_lipschitz_aux hK S.e S.norm_e (-1) (by simp)
  · have hfun : (S.shear.symm : Cn n → Cn n) = fun x => x + (1 * S.h x) • S.e := by
      funext x; simp
    rw [hfun]
    exact k11_lipschitz_aux hK S.e S.norm_e 1 (by simp)

theorem k11_measurePreserving_shear : MeasurePreserving S.shear volume volume := by
  refine ⟨S.shear.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply S.shear.continuous.measurable hs, ← Homeomorph.image_symm]
  exact k11_volume_image (F := S.shear.symm) (g := S.h) (e := S.e) (fun x => rfl)
    S.shear.symm.injective S.k11_differentiable_h S.k11_fderiv_h_e hs

theorem k11_measurePreserving_shear_symm : MeasurePreserving S.shear.symm volume volume := by
  refine ⟨S.shear.symm.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply S.shear.symm.continuous.measurable hs]
  have himg : S.shear.symm ⁻¹' s = S.shear '' s := by
    rw [← Homeomorph.image_symm, Homeomorph.symm_symm]
  rw [himg]
  refine k11_volume_image (F := S.shear) (g := fun x => -S.h x) (e := S.e)
    (fun x => by simp [sub_eq_add_neg, neg_smul]) S.shear.injective
    S.k11_differentiable_h.neg (fun x => ?_) hs
  rw [show (fun x => -S.h x) = -S.h from rfl,
    (S.k11_differentiable_h x).hasFDerivAt.neg.fderiv, neg_apply,
    S.k11_fderiv_h_e, neg_zero]

theorem k11_push_apply (w : L2Fn n) :
    S.push w = Lp.compMeasurePreserving S.shear.symm S.k11_measurePreserving_shear_symm w := by
  simp only [ShearData.push, compL2, dif_pos S.k11_measurePreserving_shear_symm]
  rfl

theorem k11_pull_apply (w : L2Fn n) :
    S.pull w = Lp.compMeasurePreserving S.shear S.k11_measurePreserving_shear w := by
  simp only [ShearData.pull, compL2, dif_pos S.k11_measurePreserving_shear]
  rfl

theorem k11_inner_push (v w : L2Fn n) : ⟪S.push v, S.push w⟫_ℂ = ⟪v, w⟫_ℂ := by
  simp only [ShearData.push, compL2, dif_pos S.k11_measurePreserving_shear_symm,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.inner_map_map]

theorem k11_pull_push (w : L2Fn n) : S.pull (S.push w) = w := by
  rw [S.k11_push_apply, S.k11_pull_apply, ← Lp.compMeasurePreserving_comp_apply]
  simp

theorem k11_push_pull (w : L2Fn n) : S.push (S.pull w) = w := by
  rw [S.k11_push_apply, S.k11_pull_apply, ← Lp.compMeasurePreserving_comp_apply]
  simp

theorem k11_hasFDerivAt_shear (x : Cn n) :
    HasFDerivAt (S.shear : Cn n → Cn n)
      (ContinuousLinearMap.id ℝ (Cn n) - (fderiv ℝ S.h x).smulRight S.e) x := by
  show HasFDerivAt (fun y => y - S.h y • S.e) _ x
  exact (hasFDerivAt_id x).sub ((S.k11_differentiable_h x).hasFDerivAt.smul_const S.e)

theorem k11_fderiv_comp_shear (U : Cn n → ℂ) (hU : Differentiable ℝ U) (x w : Cn n) :
    fderiv ℝ (U ∘ S.shear) x w =
      fderiv ℝ U (S.shear x) w - (fderiv ℝ S.h x w : ℂ) * fderiv ℝ U (S.shear x) S.e := by
  rw [((hU (S.shear x)).hasFDerivAt.comp x (S.k11_hasFDerivAt_shear x)).fderiv]
  simp [Complex.real_smul]

theorem k11_field_comp (U : Cn n → ℂ) (hU : Differentiable ℝ U) (v x : Cn n) :
    S.field v (U ∘ S.shear) x = fderiv ℝ U (S.shear x) v := by
  simp only [ShearData.field, S.k11_fderiv_comp_shear U hU, S.k11_fderiv_h_e,
    Complex.ofReal_zero, zero_mul, sub_zero]
  ring

/-- The directional derivatives of `h`, as complex functions, are smooth. -/
theorem k11_contDiff_dh (w : Cn n) : ContDiff ℝ ∞ (fun x => (fderiv ℝ S.h x w : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp ((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp
    (S.smooth.fderiv_right (m := ∞) (by simp)))

theorem k11_fderiv_ofReal_h (x w : Cn n) :
    fderiv ℝ (fun y => (S.h y : ℂ)) x w = (fderiv ℝ S.h x w : ℂ) := by
  have h1 : HasFDerivAt (fun y => (S.h y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ S.h x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (S.k11_differentiable_h x).hasFDerivAt
  rw [h1.fderiv]
  simp

theorem k11_dbarPartial_h (k : Fin n) (x : Cn n) :
    dbarPartial k (fun y => (S.h y : ℂ)) x =
      (1 / 2 : ℂ) * ((fderiv ℝ S.h x (EuclideanSpace.single k 1) : ℂ) +
        Complex.I * (fderiv ℝ S.h x (EuclideanSpace.single k Complex.I) : ℂ)) := by
  simp only [dbarPartial, S.k11_fderiv_ofReal_h]

theorem k11_coeffC_eq (k : Fin n) :
    S.coeffC k = fun x => dbarNormalCoeff S.e k -
      (1 / 2 : ℂ) * ((fderiv ℝ S.h x (EuclideanSpace.single k 1) : ℂ) +
        Complex.I * (fderiv ℝ S.h x (EuclideanSpace.single k Complex.I) : ℂ)) := by
  funext x
  rw [ShearData.coeffC, S.k11_dbarPartial_h]

theorem k11_dbar_comp (U : Cn n → ℂ) (hU : Differentiable ℝ U) (k : Fin n) (x : Cn n) :
    dbarPartial k (U ∘ S.shear) x =
      tanDbar S.e k U (S.shear x) + S.coeffC k x * fderiv ℝ U (S.shear x) S.e := by
  have htan : ∀ w, fderiv ℝ U (S.shear x) (tanPart S.e w) =
      fderiv ℝ U (S.shear x) w - (inner ℝ w S.e : ℂ) * fderiv ℝ U (S.shear x) S.e := by
    intro w
    simp [tanPart, map_sub, Complex.real_smul]
  rw [S.k11_coeffC_eq]
  simp only [dbarPartial, tanDbar, dbarNormalCoeff, S.k11_fderiv_comp_shear U hU, htan]
  ring

theorem k11_contDiff_coeffC (k : Fin n) : ContDiff ℝ ∞ (S.coeffC k) := by
  rw [S.k11_coeffC_eq]
  exact contDiff_const.sub (contDiff_const.mul
    ((S.k11_contDiff_dh _).add (contDiff_const.mul (S.k11_contDiff_dh _))))

theorem k11_coeffC_add (k : Fin n) (x : Cn n) (t : ℝ) :
    S.coeffC k (x + t • S.e) = S.coeffC k x := by
  simp only [S.k11_coeffC_eq, S.k11_fderiv_h_add]

theorem k11_coeffC_far : ∃ R : ℝ, ∀ (k : Fin n) (x : Cn n), R ≤ ‖tanPart S.e x‖ →
    S.coeffC k x = dbarNormalCoeff S.e k := by
  obtain ⟨R, hR⟩ := S.k11_fderiv_h_far
  refine ⟨R, fun k x hx => ?_⟩
  simp [S.k11_coeffC_eq, hR x hx]

theorem k11_coeffC_sq_sum (x : Cn n) : (1 / 4 : ℝ) ≤ ∑ k, ‖S.coeffC k x‖ ^ 2 := by
  set L : Cn n →L[ℝ] ℝ := innerSL ℝ S.e - fderiv ℝ S.h x with hL
  have hLapp : ∀ w, L w = inner ℝ w S.e - fderiv ℝ S.h x w := by
    intro w
    rw [hL, _root_.sub_apply, innerSL_apply_apply, real_inner_comm]
  set a : Fin n → ℝ := fun k => L (EuclideanSpace.single k 1) with ha
  set b : Fin n → ℝ := fun k => L (EuclideanSpace.single k Complex.I) with hb
  set α : Fin n → ℝ := fun k => (S.e k).re with hα
  set β : Fin n → ℝ := fun k => (S.e k).im with hβ
  have hc : ∀ k, S.coeffC k x = (1 / 2 : ℂ) * ((a k : ℂ) + Complex.I * (b k : ℂ)) := by
    intro k
    simp only [S.k11_coeffC_eq, dbarNormalCoeff, ha, hb, hLapp]
    push_cast
    ring
  have hnorm : ∀ a b : ℝ,
      ‖(1 / 2 : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))‖ ^ 2 = (a ^ 2 + b ^ 2) / 4 := by
    intro a b
    have h : (1 / 2 : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)) =
        ((a / 2 : ℝ) : ℂ) + ((b / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.sq_norm, Complex.normSq_add_mul_I]
    ring
  have hsum : ∑ k, ‖S.coeffC k x‖ ^ 2 = (∑ k, (a k ^ 2 + b k ^ 2)) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [hc k, hnorm]
  have h1 : ∑ k, (α k * a k + β k * b k) = 1 := by
    have hLe : L S.e = 1 := by
      rw [hLapp, S.k11_fderiv_h_e, real_inner_self_eq_norm_sq, S.norm_e]
      norm_num
    rw [← hLe]
    conv_rhs => rw [k11_real_decomp S.e]
    simp only [map_sum, map_add, map_smul, smul_eq_mul, ha, hb, hα, hβ]
  have h2 : ∑ k, (α k ^ 2 + β k ^ 2) = 1 := by
    have h := EuclideanSpace.norm_sq_eq S.e
    rw [S.norm_e, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hα, hβ]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h3 : 0 ≤ ∑ k, ((a k - α k) ^ 2 + (b k - β k) ^ 2) :=
    Finset.sum_nonneg fun k _ => by positivity
  have h4 : ∑ k, ((a k - α k) ^ 2 + (b k - β k) ^ 2) =
      ∑ k, (a k ^ 2 + b k ^ 2) - 2 * ∑ k, (α k * a k + β k * b k) +
        ∑ k, (α k ^ 2 + β k ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  linarith

theorem k11_field_ibp (v : Cn n) (φ ψ : Cn n → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, S.field v φ x * ψ x = -∫ x, φ x * S.field v ψ x := by
  have hg : ContDiff ℝ 1 (fun x => (fderiv ℝ S.h x v : ℂ)) :=
    (S.k11_contDiff_dh v).of_le (by simp)
  have hge : ∀ x, fderiv ℝ (fun y => (fderiv ℝ S.h y v : ℂ)) x S.e = 0 := fun x =>
    k11_fderiv_apply_eq_zero_of_invariant (fun y t => by simp only [S.k11_fderiv_h_add])
      (hg.differentiable one_ne_zero x)
  have hgψ : ContDiff ℝ 1 (fun x => (fderiv ℝ S.h x v : ℂ) * ψ x) := hg.mul hψ
  have hgψc : HasCompactSupport (fun x => (fderiv ℝ S.h x v : ℂ) * ψ x) := hψc.mul_left
  have hD : ∀ x, fderiv ℝ (fun y => (fderiv ℝ S.h y v : ℂ) * ψ y) x S.e =
      (fderiv ℝ S.h x v : ℂ) * fderiv ℝ ψ x S.e := by
    intro x
    have hm : HasFDerivAt (fun y => (fderiv ℝ S.h y v : ℂ) * ψ y)
        ((fderiv ℝ S.h x v : ℂ) • fderiv ℝ ψ x +
          ψ x • fderiv ℝ (fun y => (fderiv ℝ S.h y v : ℂ)) x) x :=
      (hg.differentiable one_ne_zero x).hasFDerivAt.mul
        (hψ.differentiable one_ne_zero x).hasFDerivAt
    rw [hm.fderiv]
    rw [_root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, hge x, smul_eq_mul, smul_zero, add_zero]
  have e1 : (fun x => S.field v φ x * ψ x) = fun x => fderiv ℝ φ x v * ψ x +
      fderiv ℝ φ x S.e * ((fderiv ℝ S.h x v : ℂ) * ψ x) := by
    funext x
    simp only [ShearData.field]
    ring
  have e2 : (fun x => φ x * S.field v ψ x) = fun x => φ x * fderiv ℝ ψ x v +
      φ x * fderiv ℝ (fun y => (fderiv ℝ S.h y v : ℂ) * ψ y) x S.e := by
    funext x
    rw [hD]
    simp only [ShearData.field]
    ring
  have hcφv := k11_cont_fderiv_apply hφ v
  have hcφe := k11_cont_fderiv_apply hφ S.e
  have hcψv := k11_cont_fderiv_apply hψ v
  have hcgψe := k11_cont_fderiv_apply hgψ S.e
  have i1 : Integrable (fun x => fderiv ℝ φ x v * ψ x) :=
    (hcφv.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have i2 : Integrable (fun x => fderiv ℝ φ x S.e * ((fderiv ℝ S.h x v : ℂ) * ψ x)) :=
    (hcφe.mul hgψ.continuous).integrable_of_hasCompactSupport hgψc.mul_left
  have i3 : Integrable (fun x => φ x * fderiv ℝ ψ x v) :=
    (hφ.continuous.mul hcψv).integrable_of_hasCompactSupport hφc.mul_right
  have i4 : Integrable
      (fun x => φ x * fderiv ℝ (fun y => (fderiv ℝ S.h y v : ℂ) * ψ y) x S.e) :=
    (hφ.continuous.mul hcgψe).integrable_of_hasCompactSupport hφc.mul_right
  rw [e1, e2, integral_add i1 i2, integral_add i3 i4,
    k11_ibp_dir v hφ hψ hψc, k11_ibp_dir S.e hφ hgψ hgψc, neg_add]

end ShearData

theorem k11_graphChart_mem_iff (S : ShearData n) (D : Set (Cn n)) (p : Cn n)
    (χ : GraphChart D p) (hχ : χ.toShearData = S) (x : Cn n) (hx : x ∈ Metric.ball p χ.r) :
    x ∈ D ↔ inner ℝ (S.shear x - p) S.e < 0 := by
  subst hχ
  rw [χ.mem_iff x hx]
  have h1 : inner ℝ (χ.toShearData.shear x - p) χ.toShearData.e =
      inner ℝ (x - p) χ.e - χ.h x := by
    rw [ShearData.shear_apply, sub_right_comm, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, χ.norm_e]
    simp
  rw [h1, sub_neg]

end CConvexGromov.Standard.KohnNirenberg
