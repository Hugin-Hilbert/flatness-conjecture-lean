import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.WeakLeibniz
import CConvexGromov.Standard.Mkh.PartBProfiles
import CConvexGromov.Foundations.API.Psh
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Part G helpers: integrability on a bounded set of the integrands built from `L²` forms

All integrands of the twisted inequality are finite sums of terms
`(continuous coefficient) × F × conj G` with `F, G ∈ L²(U)`. This file provides

* `memLp_cont_mul`, `memLp_dPhiContract`, `memLp_wedgeC`, `memLp_frm_restrict`: membership in
 `L²(U)`;
* `integrableOn_cont_mul`, `integrableOn_re_sum_mul_star_mul`, `integrableOn_weight_sum_norm_sq`,
 `integrableOn_sum_norm_sq_mul`, `integrableOn_leviFormForm`: integrability on `U`;
* `tendsto_setIntegral_of_eventually_eq`: dominated convergence along `δ → 0+` for integrands
 that are eventually constant in `δ` at every point of `U`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n q : ℕ}

/-! ### Continuity of the derivatives of a real weight -/

lemma continuous_dPartial_ofReal {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 1 ψ) (j : Fin n) :
    Continuous (dPartial j (fun y => (ψ y : ℂ))) :=
  (contDiff_dPartial (contDiff_ofReal hψ) (m := 0) (by norm_num) j).continuous

lemma continuous_dbarPartial_ofReal {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 1 ψ) (j : Fin n) :
    Continuous (dbarPartial j (fun y => (ψ y : ℂ))) :=
  (contDiff_dbarPartial (contDiff_ofReal hψ) (m := 0) (by norm_num) j).continuous

lemma continuous_ddbarTest {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ) (j k : Fin n) :
    Continuous (ddbarTest ψ j k) := by
  unfold ddbarTest
  exact (contDiff_dPartial
    (contDiff_dbarPartial (contDiff_ofReal hψ) (m := 1) (by norm_num) k)
    (m := 0) (by norm_num) j).continuous

/-! ### Continuous coefficients on a bounded set -/

/-- A continuous function times a function integrable on a bounded set. -/
lemma integrableOn_cont_mul {𝕜 : Type*} [RCLike 𝕜] {U : Set (Cn n)} (hb : Bornology.IsBounded U)
    (hU : MeasurableSet U) {w X : Cn n → 𝕜} (hw : Continuous w) (hX : IntegrableOn X U volume) :
    IntegrableOn (fun x => w x * X x) U volume := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hw.continuousOn
  exact Integrable.bdd_mul (c := M) hX hw.aestronglyMeasurable
    ((ae_restrict_mem hU).mono fun x hx => hM x (subset_closure hx))

lemma integrableOn_mul_cont {𝕜 : Type*} [RCLike 𝕜] {U : Set (Cn n)} (hb : Bornology.IsBounded U)
    (hU : MeasurableSet U) {w X : Cn n → 𝕜} (hw : Continuous w) (hX : IntegrableOn X U volume) :
    IntegrableOn (fun x => X x * w x) U volume := by
  have h := integrableOn_cont_mul hb hU hw hX
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact mul_comm _ _

/-- A continuous function times a function in `L²(U)`, `U` bounded. -/
lemma memLp_cont_mul {U : Set (Cn n)} (hb : Bornology.IsBounded U) (hU : MeasurableSet U)
    {w F : Cn n → ℂ} (hw : Continuous w) (hF : MemLp F 2 (volume.restrict U)) :
    MemLp (fun x => w x * F x) 2 (volume.restrict U) := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hw.continuousOn
  refine MemLp.of_le_mul (c := M) hF (hw.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hU] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM x (subset_closure hx)) (norm_nonneg _)

/-- A real continuous function times a function in `L²(U)`. -/
lemma memLp_ofReal_mul {U : Set (Cn n)} (hb : Bornology.IsBounded U) (hU : MeasurableSet U)
    {w : Cn n → ℝ} {F : Cn n → ℂ} (hw : Continuous w) (hF : MemLp F 2 (volume.restrict U)) :
    MemLp (fun x => (w x : ℂ) * F x) 2 (volume.restrict U) :=
  memLp_cont_mul hb hU (Complex.continuous_ofReal.comp hw) hF

/-! ### Forms with `L²` coefficients -/

lemma l2C_frm (u : L2Form n q) : L2C (frm u) := fun I => Lp.memLp (u.ofLp I)

lemma memLp_frm_restrict (U : Set (Cn n)) (u : L2Form n q) (I : MultiIdx n q) :
    MemLp (frm u I) 2 (volume.restrict U) := (l2C_frm u I).restrict U

lemma memLp_formCoeffExt_restrict (U : Set (Cn n)) (u : L2Form n (q + 1)) (j : Fin n)
    (K : MultiIdx n q) :
    MemLp (fun x => formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) 2
      (volume.restrict U) :=
  (memLp_cext (l2C_frm u) j K).restrict U

lemma memLp_dPhiContract {U : Set (Cn n)} (hb : Bornology.IsBounded U) (hU : MeasurableSet U)
    {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 1 ψ) (u : L2Form n (q + 1)) (K : MultiIdx n q) :
    MemLp (dPhiContract ψ u K) 2 (volume.restrict U) := by
  have h : dPhiContract ψ u K = fun x => ∑ j : Fin n, dPartial j (fun y => (ψ y : ℂ)) x *
      formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K := rfl
  rw [h]
  exact memLp_finsetSum _ fun j _ =>
    memLp_cont_mul hb hU (continuous_dPartial_ofReal hψ j) (memLp_formCoeffExt_restrict U u j K)

lemma memLp_extMul_restrict (U : Set (Cn n)) (u : L2Form n q) (k : Fin n)
    (J : MultiIdx n (q + 1)) :
    MemLp (fun x => extMul k (fun I => frm u I x) J) 2 (volume.restrict U) := by
  by_cases hk : k ∈ J.1
  · have : (fun x => extMul k (fun I => frm u I x) J) =
        fun x => wedgeSign J.1 k * frm u (J.erase k hk) x := by
      funext x; simp [extMul, hk]
    rw [this]
    exact (memLp_frm_restrict U u _).const_mul _
  · have : (fun x => extMul k (fun I => frm u I x) J) = fun _ => (0 : ℂ) := by
      funext x; simp [extMul, hk]
    rw [this]
    exact MemLp.zero

lemma memLp_wedgeC {U : Set (Cn n)} (hb : Bornology.IsBounded U) (hU : MeasurableSet U)
    {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 1 ψ) (u : L2Form n q) (J : MultiIdx n (q + 1)) :
    MemLp (wedgeC ψ (frm u) J) 2 (volume.restrict U) := by
  have h : wedgeC ψ (frm u) J = fun x => ∑ k : Fin n, dbarPartial k (fun y => (ψ y : ℂ)) x *
      extMul k (fun I => frm u I x) J := rfl
  rw [h]
  exact memLp_finsetSum _ fun k _ =>
    memLp_cont_mul hb hU (continuous_dbarPartial_ofReal hψ k) (memLp_extMul_restrict U u k J)

/-! ### Integrability -/

lemma integrableOn_mul_star {U : Set (Cn n)} {F G : Cn n → ℂ}
    (hF : MemLp F 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U)) :
    IntegrableOn (fun x => F x * star (G x)) U volume :=
  MemLp.integrable_mul hF hG.star

lemma integrableOn_norm_sq {U : Set (Cn n)} {F : Cn n → ℂ}
    (hF : MemLp F 2 (volume.restrict U)) : IntegrableOn (fun x => ‖F x‖ ^ 2) U volume :=
  hF.norm.integrable_sq

lemma integrableOn_sum_norm_sq {ι : Type*} [Fintype ι] {U : Set (Cn n)} {F : ι → Cn n → ℂ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U)) :
    IntegrableOn (fun x => ∑ i, ‖F i x‖ ^ 2) U volume :=
  integrable_finsetSum _ fun i _ => integrableOn_norm_sq (hF i)

/-- `Re (∑_i A_i conj B_i) · w` is integrable on `U`. -/
lemma integrableOn_re_sum_mul_star_mul {ι : Type*} [Fintype ι] {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hU : MeasurableSet U) {A B : ι → Cn n → ℂ}
    (hA : ∀ i, MemLp (A i) 2 (volume.restrict U)) (hB : ∀ i, MemLp (B i) 2 (volume.restrict U))
    {w : Cn n → ℝ} (hw : Continuous w) :
    IntegrableOn (fun x => (∑ i, A i x * star (B i x)).re * w x) U volume := by
  have h1 : IntegrableOn (fun x => ∑ i, A i x * star (B i x)) U volume :=
    integrable_finsetSum _ fun i _ => integrableOn_mul_star (hA i) (hB i)
  have h2 : IntegrableOn (fun x => (∑ i, A i x * star (B i x)).re) U volume := h1.re
  exact integrableOn_mul_cont hb hU hw h2

/-- `w₁ · (∑_i |F_i|²) · w₂` is integrable on `U`. -/
lemma integrableOn_weight_sum_norm_sq {ι : Type*} [Fintype ι] {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hU : MeasurableSet U) {F : ι → Cn n → ℂ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U)) {w₁ w₂ : Cn n → ℝ} (hw₁ : Continuous w₁)
    (hw₂ : Continuous w₂) :
    IntegrableOn (fun x => w₁ x * (∑ i, ‖F i x‖ ^ 2) * w₂ x) U volume :=
  integrableOn_mul_cont hb hU hw₂ (integrableOn_cont_mul hb hU hw₁ (integrableOn_sum_norm_sq hF))

/-- `(∑_i |F_i|²) · w` is integrable on `U`. -/
lemma integrableOn_sum_norm_sq_mul {ι : Type*} [Fintype ι] {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hU : MeasurableSet U) {F : ι → Cn n → ℂ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U)) {w : Cn n → ℝ} (hw : Continuous w) :
    IntegrableOn (fun x => (∑ i, ‖F i x‖ ^ 2) * w x) U volume :=
  integrableOn_mul_cont hb hU hw (integrableOn_sum_norm_sq hF)

/-- The induced Hessian of a `C²` weight on a form with `L²` coefficients is integrable on a
bounded set. -/
lemma integrableOn_leviFormForm {U : Set (Cn n)} (hb : Bornology.IsBounded U)
    (hU : MeasurableSet U) {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ) (u : L2Form n (q + 1)) :
    IntegrableOn (leviFormForm ψ u) U volume := by
  have h : leviFormForm ψ u = fun x => ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      (ddbarTest ψ j k x * formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K *
        star (formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) k K)).re := rfl
  rw [h]
  refine integrable_finsetSum _ fun K _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => ?_
  have h1 := integrableOn_cont_mul hb hU (continuous_ddbarTest hψ j k)
    (integrableOn_mul_star (memLp_formCoeffExt_restrict U u j K)
      (memLp_formCoeffExt_restrict U u k K))
  refine h1.re.congr (Eventually.of_forall fun x => ?_)
  show RCLike.re _ = Complex.re _
  rw [mul_assoc]
  rfl

/-! ### Dominated convergence along `δ → 0+` -/

/-- Dominated convergence on `U` for a family that is eventually constant in `δ` at each point. -/
lemma tendsto_setIntegral_of_eventually_eq {U : Set (Cn n)} (hU : MeasurableSet U)
    {F : ℝ → Cn n → ℝ} {Flim G : Cn n → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hm : ∀ δ, 0 < δ → δ < δ₀ → AEStronglyMeasurable (F δ) (volume.restrict U))
    (hG : IntegrableOn G U volume)
    (hbd : ∀ δ, 0 < δ → δ < δ₀ → ∀ x ∈ U, |F δ x| ≤ G x)
    (hlim : ∀ x ∈ U, ∀ᶠ δ in 𝓝[>] (0 : ℝ), F δ x = Flim x) :
    Tendsto (fun δ => ∫ x in U, F δ x) (𝓝[>] 0) (𝓝 (∫ x in U, Flim x)) := by
  have hmem : Set.Ioo (0 : ℝ) δ₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ₀
  refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG ?_
  · filter_upwards [hmem] with δ hδ using hm δ hδ.1 hδ.2
  · filter_upwards [hmem] with δ hδ
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_eq_abs]
    exact hbd δ hδ.1 hδ.2 x hx
  · filter_upwards [ae_restrict_mem hU] with x hx
    exact tendsto_const_nhds.congr' ((hlim x hx).mono fun δ h => h.symm)

end CConvexGromov.Standard.Mkh
