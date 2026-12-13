-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartFDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Part F: the slab inequality for smooth functions, and bumps with a uniform Friedrichs constant

* `slab_hardy_smooth`: for `ψ ∈ C_c^∞({⟨y,e⟩ < 0})` and `δ > 0`,
 `∫_{S_δ} |ψ|² ≤ δ² ∫_{S_δ} |D_e ψ|²` on the slab `S_δ = {-δ < ⟨y,e⟩ < 0}`.
* `exists_bump_friedrichsConst_le`: there is `C` such that for every `ε > 0` there is a bump `φ`
 with `φ.rOut = ε` and `friedrichsConst φ ≤ C` (the bumps with `rIn = ε/2`, `rOut = ε` are
 rescalings of one function).
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem isOpen_slab (e : E) (δ : ℝ) : IsOpen (slab e δ) := by
  show IsOpen ({y : E | -δ < inner ℝ y e} ∩ {y : E | inner ℝ y e < 0})
  exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const)

theorem measurableSet_slab (e : E) (δ : ℝ) : MeasurableSet (slab e δ) :=
  (isOpen_slab e δ).measurableSet

/-- Cauchy–Schwarz on an interval: `(∫_0^δ u)² ≤ δ ∫_0^δ u²`. -/
private theorem sq_intervalIntegral_le {u : ℝ → ℝ} (hu : Continuous u) {δ : ℝ} (hδ : 0 < δ) :
    (∫ s in (0 : ℝ)..δ, u s) ^ 2 ≤ δ * ∫ s in (0 : ℝ)..δ, u s ^ 2 := by
  set A := ∫ s in (0 : ℝ)..δ, u s with hA
  set m := A / δ with hm
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..δ, (u s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hδ.le (fun s _ => sq_nonneg _)
  have h1 : ∫ s in (0 : ℝ)..δ, (u s - m) ^ 2 =
      (∫ s in (0 : ℝ)..δ, u s ^ 2) - 2 * m * A + m ^ 2 * δ := by
    have e1 : ∀ s, (u s - m) ^ 2 = u s ^ 2 - 2 * m * u s + m ^ 2 := fun s => by ring
    simp_rw [e1]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp [hA, mul_comm]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  have hmδ : m * δ = A := by rw [hm]; field_simp
  rw [h1] at h0
  have h2 : m ^ 2 * δ = m * A := by rw [← hmδ]; ring
  have h3 : A ^ 2 = δ * (m * A) := by rw [← hmδ]; ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left (by linarith) hδ.le

/-- The slab inequality for a test function supported in the open half-space `{⟨y,e⟩ < 0}`. -/
theorem slab_hardy_smooth (e : E) (he : ‖e‖ = 1) (ψ : E → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ {y | inner ℝ y e < 0}) (δ : ℝ)
    (hδ : 0 < δ) :
    ∫ y in slab e δ, ‖ψ y‖ ^ 2 ≤ δ ^ 2 * ∫ y in slab e δ, ‖fderiv ℝ ψ y e‖ ^ 2 := by
  have hS : MeasurableSet (slab e δ) := measurableSet_slab e δ
  have hdiff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  set h : E → ℂ := fun y => fderiv ℝ ψ y e with hh
  have hh_cont : Continuous h := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hh_supp : HasCompactSupport h := hψc.fderiv_apply ℝ e
  have hh_zero : ∀ y, 0 ≤ inner ℝ y e → h y = 0 := by
    intro y hy
    have h1 : y ∉ tsupport ψ := fun hmem => absurd (hsupp hmem) (by simpa using hy)
    have h2 : fderiv ℝ ψ y = 0 := by
      by_contra hne
      exact h1 (support_fderiv_subset ℝ hne)
    simp [hh, h2]
  set F : E → ℝ := fun y => ‖h y‖ ^ 2 with hF
  have hF_cont : Continuous F := hh_cont.norm.pow 2
  have hF_supp : HasCompactSupport F :=
    hh_supp.norm.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hF_int : Integrable F := hF_cont.integrable_of_hasCompactSupport hF_supp
  have hψsq_int : Integrable (fun y => ‖ψ y‖ ^ 2) :=
    (show Continuous (fun y => ‖ψ y‖ ^ 2) from hψ.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (show HasCompactSupport (fun y => ‖ψ y‖ ^ 2) from
        hψc.norm.comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  -- (a) the pointwise bound from the fundamental theorem of calculus
  have ha : ∀ y ∈ slab e δ, ‖ψ y‖ ^ 2 ≤ δ * ∫ s in Set.Ioc (0 : ℝ) δ, F (y + s • e) := by
    intro y hy
    have hend : ψ (y + δ • e) = 0 := by
      have h1 : y + δ • e ∉ tsupport ψ := by
        intro hmem
        have h2 := hsupp hmem
        simp only [Set.mem_setOf_eq, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he] at h2
        linarith [hy.1]
      exact image_eq_zero_of_notMem_tsupport h1
    have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ψ (y + s • e)) (h (y + s • e)) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => y + s • e) e s := by
        simpa using ((hasDerivAt_id s).smul_const e).const_add y
      exact (hdiff (y + s • e)).hasFDerivAt.comp_hasDerivAt s h1
    have hcont : Continuous (fun s : ℝ => h (y + s • e)) := hh_cont.comp (by fun_prop)
    have hftc : ∫ s in (0 : ℝ)..δ, h (y + s • e) = ψ (y + δ • e) - ψ (y + (0 : ℝ) • e) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
        (hcont.intervalIntegrable _ _)
    have hψy : ψ y = -∫ s in (0 : ℝ)..δ, h (y + s • e) := by rw [hftc, hend]; simp
    have hn : ‖ψ y‖ ≤ ∫ s in (0 : ℝ)..δ, ‖h (y + s • e)‖ := by
      rw [hψy, norm_neg]; exact intervalIntegral.norm_integral_le_integral_norm hδ.le
    have hcs := sq_intervalIntegral_le (u := fun s => ‖h (y + s • e)‖) hcont.norm hδ
    calc ‖ψ y‖ ^ 2 ≤ (∫ s in (0 : ℝ)..δ, ‖h (y + s • e)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ δ * ∫ s in (0 : ℝ)..δ, ‖h (y + s • e)‖ ^ 2 := hcs
      _ = δ * ∫ s in Set.Ioc (0 : ℝ) δ, F (y + s • e) := by
          rw [intervalIntegral.integral_of_le hδ.le]
  -- (b) integrability on the product
  have hb : Integrable (fun p : E × ℝ => F (p.1 + p.2 • e))
      ((volume.restrict (slab e δ)).prod (volume.restrict (Set.Ioc (0 : ℝ) δ))) := by
    rw [Measure.prod_restrict]
    obtain ⟨R, hR⟩ := hh_supp.isCompact.isBounded.subset_closedBall (0 : E)
    have hK : IsCompact (Metric.closedBall (0 : E) (R + δ) ×ˢ Set.Icc (0 : ℝ) δ) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    have hΦ : Continuous (fun p : E × ℝ => F (p.1 + p.2 • e)) := hF_cont.comp (by fun_prop)
    have h1 : IntegrableOn (fun p : E × ℝ => F (p.1 + p.2 • e))
        (Metric.closedBall (0 : E) (R + δ) ×ˢ Set.Icc (0 : ℝ) δ) (volume.prod volume) :=
      hΦ.continuousOn.integrableOn_compact hK
    have h2 : IntegrableOn (fun p : E × ℝ => F (p.1 + p.2 • e))
        (Set.univ ×ˢ Set.Icc (0 : ℝ) δ) (volume.prod volume) := by
      refine h1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc) ?_
      rintro ⟨y, s⟩ ⟨⟨-, hs⟩, hns⟩
      have hy : y ∉ Metric.closedBall (0 : E) (R + δ) := fun hy => hns ⟨hy, hs⟩
      have h3 : y + s • e ∉ tsupport h := by
        intro hmem
        have h4 := hR hmem
        rw [mem_closedBall_zero_iff] at h4 hy
        apply hy
        calc ‖y‖ = ‖(y + s • e) - s • e‖ := by simp
          _ ≤ ‖y + s • e‖ + ‖s • e‖ := norm_sub_le _ _
          _ ≤ R + δ := by
              rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
              linarith [hs.2]
      simp [hF, image_eq_zero_of_notMem_tsupport h3]
    exact h2.mono_set (Set.prod_mono (Set.subset_univ _) Set.Ioc_subset_Icc_self)
  -- (c) translation along `e`
  have hc : ∀ s ∈ Set.Ioc (0 : ℝ) δ,
      ∫ y in slab e δ, F (y + s • e) ≤ ∫ y in slab e δ, F y := by
    intro s hs
    set G : E → ℝ := (slab e δ).indicator F with hG
    have hGint : Integrable G := hF_int.indicator hS
    have hle : ∀ y, (slab e δ).indicator (fun y => F (y + s • e)) y ≤ G (y + s • e) := by
      intro y
      by_cases hy : y ∈ slab e δ
      · rw [Set.indicator_of_mem hy]
        by_cases hy' : y + s • e ∈ slab e δ
        · rw [hG, Set.indicator_of_mem hy']
        · have h1 : 0 ≤ inner ℝ (y + s • e) e := by
            by_contra hneg
            push Not at hneg
            apply hy'
            refine ⟨?_, hneg⟩
            simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
            nlinarith [hy.1, hs.1]
          rw [hG, Set.indicator_of_notMem hy']
          simp [hF, hh_zero _ h1]
      · rw [Set.indicator_of_notMem hy]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
    calc ∫ y in slab e δ, F (y + s • e)
        = ∫ y, (slab e δ).indicator (fun y => F (y + s • e)) y := (integral_indicator hS).symm
      _ ≤ ∫ y, G (y + s • e) :=
          integral_mono ((hF_int.comp_add_right (s • e)).indicator hS)
            (hGint.comp_add_right (s • e)) hle
      _ = ∫ y, G y := integral_add_right_eq_self G (s • e)
      _ = ∫ y in slab e δ, F y := integral_indicator hS
  calc ∫ y in slab e δ, ‖ψ y‖ ^ 2
      ≤ ∫ y in slab e δ, δ * ∫ s in Set.Ioc (0 : ℝ) δ, F (y + s • e) :=
        setIntegral_mono_on hψsq_int.integrableOn (hb.integral_prod_left.const_mul δ) hS ha
    _ = δ * ∫ y in slab e δ, ∫ s in Set.Ioc (0 : ℝ) δ, F (y + s • e) := integral_const_mul _ _
    _ = δ * ∫ s in Set.Ioc (0 : ℝ) δ, ∫ y in slab e δ, F (y + s • e) := by
        rw [integral_integral_swap (f := fun y s => F (y + s • e)) hb]
    _ ≤ δ * ∫ s in Set.Ioc (0 : ℝ) δ, ∫ y in slab e δ, F y := by
        refine mul_le_mul_of_nonneg_left ?_ hδ.le
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc hc
        · exact hb.integral_prod_right
        · exact integrableOn_const (by simp)
    _ = δ ^ 2 * ∫ y in slab e δ, F y := by
        rw [setIntegral_const]
        simp [hδ.le]
        ring

/-- The bump function with `rIn = ε/2` and `rOut = ε`. -/
private noncomputable def bumpAt (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem bumpAt_apply (ε : ℝ) (hε : 0 < ε) (x : E) :
    (bumpAt ε hε : ContDiffBump (0 : E)) x = (bumpAt 1 one_pos : ContDiffBump (0 : E)) (ε⁻¹ • x) := by
  show (someContDiffBumpBase E).toFun (ε / (ε / 2)) ((ε / 2)⁻¹ • (x - 0)) =
    (someContDiffBumpBase E).toFun (1 / (1 / 2)) ((1 / 2 : ℝ)⁻¹ • (ε⁻¹ • x - 0))
  have h1 : ε / (ε / 2) = 1 / (1 / 2) := by field_simp
  have h2 : (ε / 2)⁻¹ • (x - 0) = (1 / 2 : ℝ)⁻¹ • (ε⁻¹ • x - 0) := by
    simp only [sub_zero, smul_smul]
    congr 1
    field_simp
  rw [h1, h2]

private theorem bumpAt_normed (ε : ℝ) (hε : 0 < ε) (x : E) :
    (bumpAt ε hε : ContDiffBump (0 : E)).normed volume x =
      ε⁻¹ ^ Module.finrank ℝ E *
        (bumpAt 1 one_pos : ContDiffBump (0 : E)).normed volume (ε⁻¹ • x) := by
  have hI : ∫ x : E, (bumpAt ε hε : ContDiffBump (0 : E)) x =
      ε ^ Module.finrank ℝ E * ∫ x : E, (bumpAt 1 one_pos : ContDiffBump (0 : E)) x := by
    simp_rw [bumpAt_apply ε hε]
    rw [Measure.integral_comp_smul, inv_pow, inv_inv, abs_of_pos (pow_pos hε _), smul_eq_mul]
  have hpos : 0 < ∫ x : E, (bumpAt 1 one_pos : ContDiffBump (0 : E)) x :=
    ContDiffBump.integral_pos _
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, hI, bumpAt_apply ε hε, inv_pow]
  field_simp

private theorem friedrichsConst_bumpAt (ε : ℝ) (hε : 0 < ε) :
    friedrichsConst (bumpAt ε hε : ContDiffBump (0 : E)) =
      friedrichsConst (bumpAt 1 one_pos : ContDiffBump (0 : E)) := by
  set η : E → ℝ := (bumpAt 1 one_pos : ContDiffBump (0 : E)).normed volume with hη
  set c : ℝ := ε⁻¹ ^ Module.finrank ℝ E with hc
  have hηd : Differentiable ℝ η :=
    ((bumpAt 1 one_pos : ContDiffBump (0 : E)).contDiff_normed (n := 1)).differentiable
      (by simp)
  have hfun : (bumpAt ε hε : ContDiffBump (0 : E)).normed volume = fun x => c * η (ε⁻¹ • x) :=
    funext (bumpAt_normed ε hε)
  have hfd : ∀ x : E, ‖fderiv ℝ ((bumpAt ε hε : ContDiffBump (0 : E)).normed volume) x‖ =
      c * ε⁻¹ * ‖fderiv ℝ η (ε⁻¹ • x)‖ := by
    intro x
    have h1 : HasFDerivAt (fun x : E => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul ε⁻¹
    have h2 : HasFDerivAt (fun x : E => c * η (ε⁻¹ • x))
        (c • (fderiv ℝ η (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      ((hηd (ε⁻¹ • x)).hasFDerivAt.comp x h1).const_mul c
    rw [hfun, h2.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ c), abs_of_pos (inv_pos.mpr hε)]
    ring
  unfold friedrichsConst
  simp_rw [hfd]
  have hint : ∀ x : E, ‖x‖ * (c * ε⁻¹ * ‖fderiv ℝ η (ε⁻¹ • x)‖) =
      c * (‖ε⁻¹ • x‖ * ‖fderiv ℝ η (ε⁻¹ • x)‖) := by
    intro x
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    ring
  simp_rw [hint]
  have key := Measure.integral_comp_smul (μ := (volume : Measure E))
    (fun z : E => ‖z‖ * ‖fderiv ℝ η z‖) ε⁻¹
  rw [integral_const_mul, key]
  have hεd : 0 < ε ^ Module.finrank ℝ E := pow_pos hε _
  simp only [hc, inv_pow, inv_inv, abs_of_pos hεd, smul_eq_mul]
  field_simp
  rfl

/-- Bumps of every radius with a common bound for the Friedrichs constant. -/
theorem exists_bump_friedrichsConst_le :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ φ : ContDiffBump (0 : E), φ.rOut = ε ∧ friedrichsConst φ ≤ C :=
  ⟨friedrichsConst (bumpAt 1 one_pos : ContDiffBump (0 : E)), fun ε hε =>
    ⟨bumpAt ε hε, rfl, (friedrichsConst_bumpAt ε hε).le⟩⟩

end CConvexGromov.Standard.Mkh
