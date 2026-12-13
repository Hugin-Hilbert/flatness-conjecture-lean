import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open Filter Topology
open scoped ContDiff

/-- `[lem:mkh-taylor2]` Second-order Taylor formula with Peano remainder at a point where `f` is
`C²`: `f(x+z) = f(x) + Df(x)z + ½ D²f(x)(z,z) + o(‖z‖²)`. -/
theorem taylor2_peano {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (hf : ContDiffAt ℝ 2 f x) :
    (fun z : E => f (x + z) - f x - fderiv ℝ f x z - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x z z)
      =o[𝓝 0] (fun z : E => ‖z‖ ^ 2) := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hd1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have h2' := (Asymptotics.isLittleO_iff.mp hd2.isLittleO) hε
  have ht : Tendsto (fun z : E => x + z) (𝓝 0) (𝓝 x) := by
    have h : Continuous (fun z : E => x + z) := by fun_prop
    have := h.tendsto (0 : E)
    simpa using this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (hd1.and h2'))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with z hz
  set B : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f) x with hB
  set g : E → ℝ := fun z => f (x + z) - f x - fderiv ℝ f x z - (1 / 2 : ℝ) * B z z with hg
  have hzn : ‖z‖ < δ := by simpa using hz
  have hderiv : ∀ y ∈ Metric.closedBall (0 : E) ‖z‖,
      HasFDerivWithinAt g (fderiv ℝ f (x + y) - fderiv ℝ f x - B y)
        (Metric.closedBall (0 : E) ‖z‖) y := by
    intro y hy
    have hyδ : dist y 0 < δ := lt_of_le_of_lt (by simpa using hy) (by simpa using hzn)
    have h1 : HasFDerivAt (fun y : E => f (x + y)) (fderiv ℝ f (x + y)) y := by
      have := (hball hyδ).1.hasFDerivAt
      have h := this.comp y ((hasFDerivAt_id y).const_add x)
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    have h3 : HasFDerivAt (fun y : E => B y y)
        (B.precompR E y (ContinuousLinearMap.id ℝ E) +
          B.precompL E (ContinuousLinearMap.id ℝ E) y) y :=
      B.hasFDerivAt_of_bilinear (hasFDerivAt_id y) (hasFDerivAt_id y)
    have h4 := ((h1.sub_const (f x)).sub (fderiv ℝ f x).hasFDerivAt).sub (h3.const_mul (1 / 2 : ℝ))
    have heq : fderiv ℝ f (x + y) - fderiv ℝ f x -
        (1 / 2 : ℝ) • (B.precompR E y (ContinuousLinearMap.id ℝ E) +
          B.precompL E (ContinuousLinearMap.id ℝ E) y) =
        fderiv ℝ f (x + y) - fderiv ℝ f x - B y := by
      ext w
      have hs : B w y = B y w := hsymm w y
      simp [hs]
      ring
    rw [← heq]
    exact h4.hasFDerivWithinAt
  have hbound : ∀ y ∈ Metric.closedBall (0 : E) ‖z‖,
      ‖fderiv ℝ f (x + y) - fderiv ℝ f x - B y‖ ≤ ε * ‖z‖ := by
    intro y hy
    have hyz : ‖y‖ ≤ ‖z‖ := by simpa using hy
    have hyδ : dist y 0 < δ := by
      rw [dist_zero_right]; exact lt_of_le_of_lt hyz hzn
    have := (hball hyδ).2
    simp only [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_left hyz hε.le)
  have hmv := (convex_closedBall (0 : E) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound (Metric.mem_closedBall_self (norm_nonneg z)) (by simp : z ∈ Metric.closedBall (0 : E) ‖z‖)
  have hg0 : g 0 = 0 := by simp [hg]
  rw [hg0, sub_zero, sub_zero] at hmv
  calc ‖g z‖ ≤ ε * ‖z‖ * ‖z‖ := hmv
    _ = ε * ‖‖z‖ ^ 2‖ := by rw [Real.norm_of_nonneg (by positivity)]; ring

end CConvexGromov.Standard.Mkh
