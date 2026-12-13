import CConvexGromov.Standard.Mkh.PartFAvg
import CConvexGromov.Standard.Mkh.PartFWeak
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Part F: the tangential mollifier `tmoll e φ` (plan of 13 November 2026, Lemmas
`lem:R-tangential-mollifier` and `lem:R-tangential-smoothing`)

Facts on the projection `tproj e` and the API of `J = tmoll e φ = tavg (tproj e) (φ.normed volume)`:
`L²` bound, convergence, symmetry, action on test functions, locality, commutation with weak
derivatives, and the gain of tangential derivatives.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology Function
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Proj

variable {e : E}

theorem inner_tproj (he : ‖e‖ = 1) (τ : E) : inner ℝ (tproj e τ) e = 0 := by
  rw [tproj_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
    real_inner_comm e τ]
  ring

theorem norm_tproj_le (he : ‖e‖ = 1) (τ : E) : ‖tproj e τ‖ ≤ ‖τ‖ := by
  have h : ‖tproj e τ‖ ^ 2 = ‖τ‖ ^ 2 - (inner ℝ e τ) ^ 2 := by
    rw [tproj_apply, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, he,
      Real.norm_eq_abs, sq_abs, real_inner_comm e τ]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [h]; linarith [sq_nonneg (inner ℝ e τ)])

theorem tproj_of_inner_eq_zero {w : E} (hw : inner ℝ w e = 0) : tproj e w = w := by
  rw [tproj_apply, real_inner_comm, hw, zero_smul, sub_zero]

theorem inner_sub_tproj (he : ‖e‖ = 1) (y τ : E) :
    inner ℝ (y - tproj e τ) e = inner ℝ y e := by
  rw [inner_sub_left, inner_tproj he, sub_zero]

theorem tproj_add_smul (u : E) : tproj e u + inner ℝ e u • e = u := by
  rw [tproj_apply, sub_add_cancel]

end Proj

section Tmoll

variable (e : E) (φ : ContDiffBump (0 : E)) {v v' ζ : E → ℂ}

theorem tmoll_memLp (hv : MemLp v 2 volume) : MemLp (tmoll e φ v) 2 volume :=
  tavg_bump_memLp _ φ hv

theorem eLpNorm_tmoll_le (hv : MemLp v 2 volume) :
    eLpNorm (tmoll e φ v) 2 volume ≤ eLpNorm v 2 volume :=
  eLpNorm_tavg_bump_le _ φ hv

theorem tmoll_tendsto (e : E) {v : E → ℂ} (hv : MemLp v 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ContDiffBump (0 : E), φ.rOut < δ →
      eLpNorm (tmoll e φ v - v) 2 volume ≤ ENNReal.ofReal ε :=
  tavg_bump_tendsto _ hv hε

/-- Symmetry: `∫ (J v) ζ = ∫ v (J ζ)`. -/
theorem integral_tmoll_mul (hv : MemLp v 2 volume) (hζ : MemLp ζ 2 volume) :
    ∫ y, tmoll e φ v y * ζ y = ∫ y, v y * tmoll e φ ζ y := by
  have h := integral_tavg_mul (tproj e) (measurable_normed φ) φ.integrable_normed hv hζ
  have hneg : (fun τ => φ.normed (volume : Measure E) (-τ)) = φ.normed volume :=
    funext fun τ => φ.normed_neg τ
  rw [hneg] at h
  exact h

theorem contDiff_tmoll {ψ : E → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (tmoll e φ ψ) :=
  contDiff_tavg_bump _ φ hψ hψc

theorem hasCompactSupport_tmoll {ψ : E → ℂ} (hψc : HasCompactSupport ψ) :
    HasCompactSupport (tmoll e φ ψ) :=
  hasCompactSupport_tavg_bump _ φ hψc

theorem fderiv_tmoll_apply {ψ : E → ℂ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (y w : E) : fderiv ℝ (tmoll e φ ψ) y w = tmoll e φ (fun z => fderiv ℝ ψ z w) y :=
  fderiv_tavg_apply _ φ.integrable_normed hψ hψc y w

theorem tmoll_congr_ae (h : v =ᵐ[volume] v') : tmoll e φ v =ᵐ[volume] tmoll e φ v' :=
  tavg_congr_ae _ _ h

/-- `J` commutes with weak derivatives. -/
theorem HasWeakDeriv.tmoll {w : E} {v g : E → ℂ} (h : HasWeakDeriv w v g) :
    HasWeakDeriv w (tmoll e φ v) (tmoll e φ g) :=
  HasWeakDeriv.tavg_bump (tproj e) φ h

variable {e}

/-- Locality: `J u (y)` only depends on `u` on the points `z` of the hyperplane through `y`
orthogonal to `e` with `dist z y < rOut`. -/
theorem tmoll_eq_zero_of_forall (he : ‖e‖ = 1) (u : E → ℂ) (y : E)
    (h : ∀ z, inner ℝ z e = inner ℝ y e → dist z y < φ.rOut → u z = 0) :
    tmoll e φ u y = 0 :=
  tavg_bump_eq_zero _ φ u y fun τ hτ => h _ (inner_sub_tproj he y τ)
    (by rw [dist_eq_norm]; simpa using (norm_tproj_le he τ).trans_lt hτ)

theorem tsupport_tmoll_subset (he : ‖e‖ = 1) (ψ : E → ℂ) :
    tsupport (tmoll e φ ψ) ⊆ Metric.cthickening φ.rOut (tsupport ψ) := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_cthickening
  by_contra hyn
  apply hy
  refine tmoll_eq_zero_of_forall φ he ψ y fun z _ hz => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact hyn (Metric.mem_cthickening_of_dist_le y z _ _ hmem (by rw [dist_comm]; exact hz.le))

theorem tmoll_indicator (he : ‖e‖ = 1) (u : E → ℂ) (I : Set ℝ) (y : E) :
    tmoll e φ (Set.indicator {z | inner ℝ z e ∈ I} u) y =
      Set.indicator {z | inner ℝ z e ∈ I} (tmoll e φ u) y := by
  by_cases hy : inner ℝ y e ∈ I
  · rw [Set.indicator_of_mem (show y ∈ {z | inner ℝ z e ∈ I} from hy)]
    unfold tmoll tavg
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have : y - tproj e τ ∈ {z | inner ℝ z e ∈ I} := by
      show inner ℝ (y - tproj e τ) e ∈ I
      rw [inner_sub_tproj he]
      exact hy
    simp only [Set.indicator_of_mem this]
  · rw [Set.indicator_of_notMem (show y ∉ {z | inner ℝ z e ∈ I} from hy)]
    refine tavg_eq_zero_of_forall _ _ _ y fun τ _ => ?_
    have : y - tproj e τ ∉ {z | inner ℝ z e ∈ I} := by
      show inner ℝ (y - tproj e τ) e ∉ I
      rw [inner_sub_tproj he]
      exact hy
    exact Set.indicator_of_notMem this _

/-- If `v = 0` a.e. outside `A`, then `J v (y) = 0` for a.e. `y` whose hyperplane slice of radius
`rOut` misses `A`. -/
theorem tmoll_ae_eq_zero (he : ‖e‖ = 1) {A : Set E} (hA : ∀ᵐ y, y ∉ A → v y = 0) :
    ∀ᵐ y, (∀ z ∈ A, inner ℝ z e = inner ℝ y e → φ.rOut ≤ dist z y) → tmoll e φ v y = 0 := by
  have h1 : v =ᵐ[volume] A.indicator v := by
    filter_upwards [hA] with y hy
    by_cases h : y ∈ A
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hy h]
  filter_upwards [tmoll_congr_ae e φ h1] with y hy hz
  rw [hy]
  refine tmoll_eq_zero_of_forall φ he _ y fun z hz1 hz2 => ?_
  by_cases h : z ∈ A
  · exact absurd hz2 (not_lt.mpr (hz z h hz1))
  · exact Set.indicator_of_notMem h _

theorem eLpNorm_tmoll_restrict_le (he : ‖e‖ = 1) {I : Set ℝ} (hI : MeasurableSet I)
    (hv : MemLp v 2 volume) :
    eLpNorm (tmoll e φ v) 2 (volume.restrict {z | inner ℝ z e ∈ I}) ≤
      eLpNorm v 2 (volume.restrict {z | inner ℝ z e ∈ I}) := by
  have hA : MeasurableSet {z : E | inner ℝ z e ∈ I} :=
    (continuous_id.inner continuous_const).measurable hI
  have hAv : MemLp (Set.indicator {z | inner ℝ z e ∈ I} v) 2 volume := hv.indicator hA
  have hi : Set.indicator {z | inner ℝ z e ∈ I} (tmoll e φ v) =
      tmoll e φ (Set.indicator {z | inner ℝ z e ∈ I} v) :=
    funext fun y => (tmoll_indicator φ he v I y).symm
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hA, ← eLpNorm_indicator_eq_eLpNorm_restrict hA, hi]
  exact eLpNorm_tmoll_le e φ hAv

/-! ### The kernel `D_w η` and tangential smoothing -/

theorem continuous_dnormed (w : E) :
    Continuous (fun τ => fderiv ℝ (φ.normed (volume : Measure E)) τ w) :=
  ((φ.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_dnormed (w : E) :
    HasCompactSupport (fun τ => fderiv ℝ (φ.normed (volume : Measure E)) τ w) :=
  φ.hasCompactSupport_normed.fderiv_apply ℝ w

theorem integrable_dnormed (w : E) :
    Integrable (fun τ => fderiv ℝ (φ.normed (volume : Measure E)) τ w) volume :=
  (continuous_dnormed φ w).integrable_of_hasCompactSupport (hasCompactSupport_dnormed φ w)

theorem eLpNorm_tavg_dnormed_le (e : E) (w : E) (hv : MemLp v 2 volume) :
    MemLp (tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) v) 2 volume ∧
    eLpNorm (tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) v) 2 volume ≤
      ENNReal.ofReal (∫ τ, |fderiv ℝ (φ.normed volume) τ w|) * eLpNorm v 2 volume :=
  tavg_bound _ (continuous_dnormed φ w).measurable (integrable_dnormed φ w) hv

/-- **Tangential smoothing.** For `w ⟂ e`, `D_w (J v) = ∫ v(· - Pτ) (D_w η)(τ) dτ` weakly. -/
theorem hasWeakDeriv_tmoll_tangential (he : ‖e‖ = 1) {w : E} (hw : inner ℝ w e = 0)
    (hv : MemLp v 2 volume) :
    HasWeakDeriv w (tmoll e φ v)
      (tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) v) := by
  set k : E → ℝ := fun τ => fderiv ℝ (φ.normed (volume : Measure E)) τ w with hk
  refine ⟨tmoll_memLp e φ hv, (eLpNorm_tavg_dnormed_le φ e w hv).1, fun θ hθ hθc => ?_⟩
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  have hdθ : MemLp (fun y => fderiv ℝ θ y w) 2 volume :=
    ((hθ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hθc.fderiv_apply ℝ w)
  have hθL : MemLp θ 2 volume := hθ.continuous.memLp_of_hasCompactSupport hθc
  have hneg : (fun τ => φ.normed (volume : Measure E) (-τ)) = φ.normed volume :=
    funext fun τ => φ.normed_neg τ
  have hodd : ∀ τ, k (-τ) = -k τ := by
    intro τ
    have h0 := ((φ.contDiff_normed (μ := (volume : Measure E)) (n := 1)).differentiable
      one_ne_zero (-τ)).hasFDerivAt.comp τ (hasFDerivAt_id τ).neg
    have h1 : fderiv ℝ (fun x => φ.normed (volume : Measure E) (-x)) τ =
        (fderiv ℝ (φ.normed (volume : Measure E)) (-τ)).comp (-(ContinuousLinearMap.id ℝ E)) :=
      h0.fderiv
    rw [hneg] at h1
    show fderiv ℝ (φ.normed (volume : Measure E)) (-τ) w = -fderiv ℝ (φ.normed volume) τ w
    rw [h1]
    simp
  have hkc : Continuous k := continuous_dnormed φ w
  have hkm : Measurable (fun τ => k (-τ)) := (hkc.comp continuous_neg).measurable
  have hki : Integrable (fun τ => k (-τ)) volume := (integrable_dnormed φ w).comp_neg
  -- integration by parts in `τ`
  have key : ∀ y, tmoll e φ (fun z => fderiv ℝ θ z w) y = tavg (tproj e) k θ y := by
    intro y
    set Θ : E → ℂ := fun τ => θ (y - tproj e τ) with hΘ
    have hΘ1 : ContDiff ℝ 1 Θ := hθ1.comp (contDiff_const.sub (tproj e).contDiff)
    have hfd : ∀ τ, fderiv ℝ Θ τ w = -fderiv ℝ θ (y - tproj e τ) w := by
      intro τ
      have h := (hθ1.differentiable one_ne_zero (y - tproj e τ)).hasFDerivAt.comp τ
        ((hasFDerivAt_const y τ).sub (tproj e).hasFDerivAt)
      have h' : fderiv ℝ Θ τ = (fderiv ℝ θ (y - tproj e τ)).comp (0 - tproj e) := h.fderiv
      rw [h']
      simp [tproj_of_inner_eq_zero hw]
    have hdΘ : Continuous (fun τ => fderiv ℝ Θ τ w) :=
      (hΘ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := (volume : Measure E)) (f := φ.normed (volume : Measure E)) (g := Θ) (v := w)
      ((hkc.smul hΘ1.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_dnormed φ w).smul_right)
      ((φ.continuous_normed.smul hdΘ).integrable_of_hasCompactSupport
        φ.hasCompactSupport_normed.smul_right)
      ((φ.continuous_normed.smul hΘ1.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport_normed.smul_right)
      (fun τ _ => (φ.contDiff_normed (n := 1)).differentiable one_ne_zero τ)
      (fun τ _ => hΘ1.differentiable one_ne_zero τ)
    simp only [hfd, smul_neg, integral_neg] at hibp
    exact neg_injective hibp
  have hneg' : ∀ y, tavg (tproj e) (fun τ => k (-τ)) v y = -tavg (tproj e) k v y := by
    intro y
    simp only [tavg, hodd, neg_smul, integral_neg]
  calc ∫ y, tmoll e φ v y * fderiv ℝ θ y w
      = ∫ y, v y * tmoll e φ (fun z => fderiv ℝ θ z w) y := integral_tmoll_mul e φ hv hdθ
    _ = ∫ y, v y * tavg (tproj e) k θ y := by simp only [key]
    _ = ∫ y, tavg (tproj e) (fun τ => k (-τ)) v y * θ y := by
        rw [integral_tavg_mul (tproj e) hkm hki hv hθL]
        simp only [neg_neg]
    _ = -∫ y, tavg (tproj e) k v y * θ y := by
        simp only [hneg', neg_mul, integral_neg]

end Tmoll

end CConvexGromov.Standard.Mkh
