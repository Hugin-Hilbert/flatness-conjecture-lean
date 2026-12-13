import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Mollification by a normed bump function

General facts for Hörmander's smooth pseudoconvex exhaustion, in Mathlib's vocabulary: the
convolution `mollify μ φ v = φ.normed μ ⋆ v` of a continuous real function with a normed bump
function is smooth (`contDiff_mollify`), uniformly close to `v` when `v` oscillates little at scale
`φ.rOut` (`dist_mollify_le`), and inherits every averaged inequality
`v (a - t) ≤ C ∫ v (γ θ - t) dθ` that holds for all translations `‖t‖ < φ.rOut`
(`mollify_le_integral`, by Fubini). The last fact is how sub-mean-value properties
(plurisubharmonicity) pass to the regularization.
-/

namespace CConvexGromov.Standard.HormanderExhaustion

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff Convolution

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

/-- The mollification `φ.normed μ ⋆ v` of `v : G → ℝ` by the normed bump function `φ`. -/
noncomputable def mollify (φ : ContDiffBump (0 : G)) (v : G → ℝ) : G → ℝ :=
  φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] v

variable {μ} {φ : ContDiffBump (0 : G)} {v : G → ℝ}

theorem mollify_apply (x : G) : mollify μ φ v x = ∫ t, φ.normed μ t * v (x - t) ∂μ := rfl

theorem contDiff_mollify (hv : Continuous v) : ContDiff ℝ ∞ (mollify μ φ v) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    hv.locallyIntegrable

theorem dist_mollify_le (hv : Continuous v) {η : ℝ}
    (h : ∀ x y, dist x y < φ.rOut → dist (v x) (v y) ≤ η) (x : G) :
    dist (mollify μ φ v x) (v x) ≤ η :=
  φ.dist_normed_convolution_le hv.aestronglyMeasurable fun y hy => h y x hy

/-- Averaged inequalities pass to the mollification: if `v (a - t) ≤ C ∫_α^β v (γ θ - t) dθ` for
all translations `‖t‖ < φ.rOut`, then the same inequality holds for `mollify μ φ v`. -/
theorem mollify_le_integral (hv : Continuous v) {γ : ℝ → G} (hγ : Continuous γ) {a : G}
    {α β C : ℝ} (hαβ : α ≤ β)
    (h : ∀ t, ‖t‖ < φ.rOut → v (a - t) ≤ C * ∫ θ in α..β, v (γ θ - t)) :
    mollify μ φ v a ≤ C * ∫ θ in α..β, mollify μ φ v (γ θ) := by
  set ψ : G → ℝ := φ.normed μ with hψdef
  have hψc : Continuous ψ := φ.continuous_normed
  have hψs : ∀ t, ¬ ‖t‖ < φ.rOut → ψ t = 0 := by
    intro t ht
    have : t ∉ support ψ := by
      rw [hψdef, φ.support_normed_eq, mem_ball_zero_iff]
      exact ht
    simpa using this
  let F : G → ℝ → ℝ := fun t θ => ψ t * v (γ θ - t)
  have hFc : Continuous (uncurry F) := by
    have h1 : Continuous fun p : G × ℝ => ψ p.1 := hψc.comp continuous_fst
    have h2 : Continuous fun p : G × ℝ => v (γ p.2 - p.1) :=
      hv.comp ((hγ.comp continuous_snd).sub continuous_fst)
    exact h1.mul h2
  have hFint : Integrable (uncurry F) (μ.prod (volume.restrict (Ioc α β))) := by
    have hcpt : IsCompact (closedBall (0 : G) φ.rOut ×ˢ Icc α β) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    have h1 : IntegrableOn (uncurry F) (closedBall (0 : G) φ.rOut ×ˢ Icc α β) (μ.prod volume) :=
      hFc.continuousOn.integrableOn_compact hcpt
    have h2 : IntegrableOn (uncurry F) (univ ×ˢ Icc α β) (μ.prod volume) := by
      refine h1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc) ?_
      rintro ⟨t, θ⟩ ⟨ht, hnt⟩
      have : ¬ ‖t‖ < φ.rOut := by
        intro hlt
        exact hnt ⟨by simpa using hlt.le, ht.2⟩
      simp [F, hψs t this]
    have h3 : IntegrableOn (uncurry F) (univ ×ˢ Ioc α β) (μ.prod volume) :=
      h2.mono_set (prod_mono_right Ioc_subset_Icc_self)
    have h4 : μ.prod (volume.restrict (Ioc α β)) = (μ.prod volume).restrict (univ ×ˢ Ioc α β) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h4]
    exact h3
  have hleft : Integrable (fun t => ψ t * v (a - t)) μ := by
    refine Continuous.integrable_of_hasCompactSupport
      (hψc.mul (hv.comp (continuous_const.sub continuous_id))) ?_
    exact (φ.hasCompactSupport_normed (μ := μ)).mul_right
  have hright : Integrable (fun t => ∫ θ in Ioc α β, F t θ) μ := hFint.integral_prod_left
  calc mollify μ φ v a = ∫ t, ψ t * v (a - t) ∂μ := rfl
    _ ≤ ∫ t, (C * ∫ θ in Ioc α β, F t θ) ∂μ := by
        refine integral_mono hleft (hright.const_mul C) fun t => ?_
        by_cases ht : ‖t‖ < φ.rOut
        · have h0 : 0 ≤ ψ t := φ.nonneg_normed t
          calc ψ t * v (a - t) ≤ ψ t * (C * ∫ θ in α..β, v (γ θ - t)) :=
                mul_le_mul_of_nonneg_left (h t ht) h0
            _ = C * ∫ θ in Ioc α β, F t θ := by
                rw [intervalIntegral.integral_of_le hαβ]
                simp only [F]
                rw [integral_const_mul]
                ring
        · simp [F, hψs t ht]
    _ = C * ∫ t, (∫ θ in Ioc α β, F t θ) ∂μ := integral_const_mul _ _
    _ = C * ∫ θ in Ioc α β, ∫ t, F t θ ∂μ := by rw [integral_integral_swap hFint]
    _ = C * ∫ θ in α..β, mollify μ φ v (γ θ) := by
        rw [intervalIntegral.integral_of_le hαβ]
        rfl

end CConvexGromov.Standard.HormanderExhaustion
