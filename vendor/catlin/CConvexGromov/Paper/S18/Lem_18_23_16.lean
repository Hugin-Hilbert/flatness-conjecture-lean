import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Foundations.API.Psh
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- A point at distance at most `ε` from a point of the closed `ε`-neighbourhood of `K` lies in
the closed `2ε`-neighbourhood of `K`. -/
private theorem mem_cthickening_two {n : ℕ} (K : Set (Cn n)) (ε : ℝ) (hε : 0 < ε) (x : Cn n)
    (hx : x ∈ Metric.cthickening ε K) (y : Cn n) (hy : dist y x ≤ ε) :
    y ∈ Metric.cthickening (2 * ε) K := by
  rw [Metric.cthickening_eq_biUnion_closedBall K hε.le] at hx
  simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop] at hx
  obtain ⟨k, hk, hxk⟩ := hx
  rw [← Metric.cthickening_closure]
  refine Metric.mem_cthickening_of_dist_le y k (2 * ε) (closure K) hk ?_
  linarith [dist_triangle y x k]

/-- `[lem:R-psh-mollify]` Mollifying a continuous plurisubharmonic function `ψ` on `D`: if the closed
`2ε`-neighbourhood of the compact set `K` lies in `D`, there is a smooth `ψε` on `ℂⁿ` which on the
closed `ε`-neighbourhood `K_ε` of `K` is as close to `ψ` as the oscillation of `ψ` on balls of
radius `ε`, and has the sub-mean-value property on every closed disc contained in `K_ε`. -/
theorem lem_18_23_16 {n : ℕ} (D : Set (Cn n)) (ψ : Cn n → ℝ) (hψ : IsContinuousPSH D ψ)
    (K : Set (Cn n)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε)
    (hKD : Metric.cthickening (2 * ε) K ⊆ D) :
    ∃ ψε : Cn n → ℝ, ContDiff ℝ ∞ ψε ∧
      (∀ x ∈ Metric.cthickening ε K, ∀ δ : ℝ,
        (∀ y : Cn n, dist y x ≤ ε → |ψ y - ψ x| ≤ δ) → |ψε x - ψ x| ≤ δ) ∧
      (∀ a b : Cn n, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ Metric.cthickening ε K) →
        ψε a ≤ (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ψε (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) := by
  classical
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : Set (Cn n), K₂ = Metric.cthickening (2 * ε) K := ⟨_, rfl⟩
  rw [← hK₂] at hKD
  have hK₂c : IsCompact K₂ := by rw [hK₂]; exact hK.cthickening
  have hK₂m : MeasurableSet K₂ := hK₂c.isClosed.measurableSet
  have hψK₂ : ContinuousOn ψ K₂ := hψ.1.mono hKD
  obtain ⟨Mb, hMb⟩ := hK₂c.exists_bound_of_continuousOn hψK₂
  have hthick : ∀ x ∈ Metric.cthickening ε K, ∀ y : Cn n, dist y x ≤ ε → y ∈ K₂ := by
    intro x hx y hy; rw [hK₂]; exact mem_cthickening_two K ε hε x hx y hy
  obtain ⟨ψt, hψt⟩ : ∃ ψt : Cn n → ℝ, ψt = K₂.indicator ψ := ⟨_, rfl⟩
  have hψt_meas : Measurable ψt := by
    have h := hψK₂.measurable_piecewise (g := (0 : Cn n → ℝ)) continuousOn_const hK₂m
    rw [Set.piecewise_eq_indicator] at h
    rw [hψt]; exact h
  have hψt_eq : ∀ x ∈ K₂, ψt x = ψ x := fun x hx => by rw [hψt]; exact Set.indicator_of_mem hx ψ
  have hψt_bound : ∀ x : Cn n, ‖ψt x‖ ≤ max Mb 0 := by
    intro x
    by_cases hx : x ∈ K₂
    · rw [hψt_eq x hx]; exact (hMb x hx).trans (le_max_left _ _)
    · rw [hψt, Set.indicator_of_notMem hx, norm_zero]; exact le_max_right _ _
  have hψt_int : Integrable ψt volume := by
    rw [hψt]
    exact (integrable_indicator_iff hK₂m).2 (hψK₂.integrableOn_compact hK₂c)
  let φ : ContDiffBump (0 : Cn n) := ⟨ε / 2, ε, by positivity, by linarith⟩
  obtain ⟨w, hw⟩ : ∃ w : Cn n → ℝ, w = φ.normed volume := ⟨_, rfl⟩
  have hw_supp : ∀ t : Cn n, w t ≠ 0 → ‖t‖ < ε := by
    intro t ht
    have h1 : t ∈ Function.support w := ht
    rw [hw, φ.support_normed_eq] at h1
    have h2 : dist t 0 < ε := Metric.mem_ball.1 h1
    rwa [dist_zero_right] at h2
  have hw_nonneg : ∀ t : Cn n, 0 ≤ w t := fun t => by rw [hw]; exact φ.nonneg_normed t
  have hw_int : Integrable w volume := by rw [hw]; exact φ.integrable_normed
  have hw_cont : Continuous w := by rw [hw]; exact φ.continuous_normed
  obtain ⟨ψε, hψε⟩ : ∃ ψε : Cn n → ℝ,
      ψε = MeasureTheory.convolution w ψt (ContinuousLinearMap.lsmul ℝ ℝ) volume := ⟨_, rfl⟩
  have hψε_apply : ∀ x : Cn n, ψε x = ∫ t, w t * ψt (x - t) := fun x => by rw [hψε]; rfl
  refine ⟨ψε, ?_, ?_, ?_⟩
  · rw [hψε, hw]
    exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hψt_int.locallyIntegrable
  · intro x hx δ hδ
    have hxx : x ∈ K₂ := hthick x hx x (by rw [dist_self]; exact hε.le)
    have h := φ.dist_normed_convolution_le (μ := volume) (g := ψt) (x₀ := x) (ε := δ)
      hψt_meas.aestronglyMeasurable (fun y hy => by
        have hy' : dist y x ≤ ε := (Metric.mem_ball.1 hy).le
        rw [hψt_eq y (hthick x hx y hy'), hψt_eq x hxx, Real.dist_eq]
        exact hδ y hy')
    rw [Real.dist_eq, hψt_eq x hxx] at h
    rw [hψε, hw]
    exact h
  · intro a b hab
    obtain ⟨νθ, hνθ⟩ : ∃ νθ : Measure ℝ, νθ = volume.restrict (Set.Ioc 0 (2 * Real.pi)) :=
      ⟨_, rfl⟩
    have : IsFiniteMeasure νθ := by rw [hνθ]; infer_instance
    obtain ⟨f, hf⟩ : ∃ f : Cn n → ℝ → ℝ,
        f = fun (t : Cn n) (θ : ℝ) => w t * ψt (a + Complex.exp ((θ : ℂ) * Complex.I) • b - t) := ⟨_, rfl⟩
    have hf_meas : Measurable (Function.uncurry f) := by
      have h1 : Measurable (fun z : Cn n × ℝ => w z.1) := (hw_cont.comp continuous_fst).measurable
      have h2 : Measurable (fun z : Cn n × ℝ =>
          ψt (a + Complex.exp ((z.2 : ℂ) * Complex.I) • b - z.1)) :=
        hψt_meas.comp (Continuous.measurable (by fun_prop))
      rw [hf]
      exact h1.mul h2
    have hf_int : Integrable (Function.uncurry f) (volume.prod νθ) := by
      have hdom : Integrable (fun z : Cn n × ℝ => w z.1 * (max Mb 0)) (volume.prod νθ) :=
        hw_int.mul_prod (integrable_const (max Mb 0))
      refine hdom.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [hf]
      simp only [Function.uncurry]
      rw [norm_mul, Real.norm_of_nonneg (hw_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hψt_bound _) (hw_nonneg _)
    have hpt : ∀ t : Cn n, w t * ψt (a - t) ≤ (2 * Real.pi)⁻¹ * ∫ θ, f t θ ∂νθ := by
      intro t
      rw [hf]
      by_cases ht : w t = 0
      · simp [ht]
      · have htn := hw_supp t ht
        have hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (a - t) + ζ • b ∈ K₂ := by
          intro ζ hζ
          apply hthick _ (hab ζ hζ)
          rw [dist_eq_norm]
          have h1 : a - t + ζ • b - (a + ζ • b) = -t := by abel
          rw [h1, norm_neg]; exact htn.le
        have hpsh := hψ.2 (a - t) b (fun ζ hζ => hKD (hdisc ζ hζ))
        have h0 : ψt (a - t) = ψ (a - t) := by
          have h1 := hdisc 0 (by simp)
          rw [zero_smul, add_zero] at h1
          exact hψt_eq _ h1
        have hθ : ∀ θ : ℝ, ψt (a + Complex.exp ((θ : ℂ) * Complex.I) • b - t) =
            ψ (a - t + Complex.exp ((θ : ℂ) * Complex.I) • b) := by
          intro θ
          have hm := hdisc (Complex.exp ((θ : ℂ) * Complex.I))
            (by rw [Complex.norm_exp_ofReal_mul_I])
          have he : a + Complex.exp ((θ : ℂ) * Complex.I) • b - t =
              a - t + Complex.exp ((θ : ℂ) * Complex.I) • b := by abel
          rw [he]; exact hψt_eq _ hm
        simp only [hθ]
        rw [MeasureTheory.integral_const_mul, h0, hνθ,
          ← intervalIntegral.integral_of_le (by positivity)]
        calc w t * ψ (a - t) ≤ w t * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ψ (a - t + Complex.exp ((θ : ℂ) * Complex.I) • b)) :=
            mul_le_mul_of_nonneg_left hpsh (hw_nonneg t)
          _ = _ := by ring
    have hL_int : Integrable (fun t : Cn n => w t * ψt (a - t)) volume :=
      hw_int.mul_bdd (c := max Mb 0)
        (hψt_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun t => hψt_bound _)
    have hR_int : Integrable (fun t : Cn n => ∫ θ, f t θ ∂νθ) volume := hf_int.integral_prod_left
    have h1 : (∫ t, w t * ψt (a - t)) ≤ ∫ t, (2 * Real.pi)⁻¹ * ∫ θ, f t θ ∂νθ :=
      integral_mono hL_int (hR_int.const_mul _) hpt
    rw [MeasureTheory.integral_const_mul, integral_integral_swap hf_int] at h1
    rw [intervalIntegral.integral_of_le (by positivity), hψε_apply a]
    have h2 : (∫ θ, ∫ t, f t θ ∂volume ∂νθ) =
        ∫ θ in Set.Ioc 0 (2 * Real.pi), ψε (a + Complex.exp ((θ : ℂ) * Complex.I) • b) := by
      rw [hνθ]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      simp only [hψε_apply, hf]
    rw [← h2]
    exact h1

end CConvexGromov.Paper
