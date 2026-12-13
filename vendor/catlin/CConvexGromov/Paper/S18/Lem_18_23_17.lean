import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Standard.Mkh.PartLGradient
import CConvexGromov.Standard.Mkh.PartLCircle

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- Near a point `X₀` of the open set `V`, a `C¹` function `g` satisfies
`g(Z) ≥ g(Y) + Dg(X₀)(Z - Y) - η |Z - Y|` on a ball `B(X₀, δ) ⊆ V`. -/
private theorem c1_lower_bound {n : ℕ} (V : Set (Cn n)) (hV : IsOpen V) (g : Cn n → ℝ)
    (hg : ContDiffOn ℝ 1 g V) (X₀ : Cn n) (hX₀ : X₀ ∈ V) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ y : Cn n, dist y X₀ < δ → y ∈ V) ∧
      ∀ Y Z : Cn n, dist Y X₀ < δ → dist Z X₀ < δ →
        g Y + fderiv ℝ g X₀ (Z - Y) - η * ‖Z - Y‖ ≤ g Z := by
  have hfc : ContinuousAt (fderiv ℝ g) X₀ :=
    (hg.continuousOn_fderiv_of_isOpen hV le_rfl).continuousAt (hV.mem_nhds hX₀)
  obtain ⟨δa, hδa, hballV⟩ := Metric.isOpen_iff.1 hV X₀ hX₀
  obtain ⟨δb, hδb, hfd⟩ := Metric.continuousAt_iff.1 hfc η hη
  refine ⟨min δa δb, lt_min hδa hδb, fun y hy => hballV (Metric.mem_ball.2 (lt_of_lt_of_le hy (min_le_left _ _))),
    fun Y Z hY hZ => ?_⟩
  have hder : ∀ y ∈ Metric.ball X₀ (min δa δb),
      HasFDerivWithinAt (fun y => g y - fderiv ℝ g X₀ y) (fderiv ℝ g y - fderiv ℝ g X₀)
        (Metric.ball X₀ (min δa δb)) y := fun y hy =>
    (((hg.differentiableOn one_ne_zero).differentiableAt
      (hV.mem_nhds (hballV (Metric.ball_subset_ball (min_le_left _ _) hy)))).hasFDerivAt.sub
        (fderiv ℝ g X₀).hasFDerivAt).hasFDerivWithinAt
  have hbd : ∀ y ∈ Metric.ball X₀ (min δa δb), ‖fderiv ℝ g y - fderiv ℝ g X₀‖ ≤ η := fun y hy => by
    rw [← dist_eq_norm]
    exact (hfd (lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_right _ _))).le
  have hb := (convex_ball X₀ (min δa δb)).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
    (Metric.mem_ball.2 hY) (Metric.mem_ball.2 hZ)
  rw [Real.norm_eq_abs] at hb
  have h1 := (abs_le.1 hb).1
  have hL : fderiv ℝ g X₀ (Z - Y) = fderiv ℝ g X₀ Z - fderiv ℝ g X₀ Y := map_sub _ _ _
  linarith

/-- `[lem:R-max-quadratic-smooth]` Maximum principle on quadratic discs for differentiable functions
with the sub-mean-value property on affine discs: if `g ∈ C¹(V)` (the plan asks for `C²`; `C¹` is
enough) satisfies the sub-mean-value inequality on every closed affine disc in the open set `V`
and the quadratic disc `ζ ↦ P + ζT + ζ²M`, `|ζ| ≤ 1`, lies in `V`, then
`g(P) ≤ g(P + ζT + ζ²M)` for some `|ζ| = 1`. -/
theorem lem_18_23_17 {n : ℕ} (V : Set (Cn n)) (hV : IsOpen V) (g : Cn n → ℝ)
    (hg : ContDiffOn ℝ 1 g V)
    (hsub : ∀ a b : Cn n, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ V) →
      g a ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (a + Complex.exp ((θ : ℂ) * Complex.I) • b))
    (P T M : Cn n) (hd : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → P + ζ • T + ζ ^ 2 • M ∈ V) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ g P ≤ g (P + ζ • T + ζ ^ 2 • M) := by
  have hdcont : Continuous (fun ζ : ℂ => P + ζ • T + ζ ^ 2 • M) := by fun_prop
  have hgd : ContinuousOn (fun ζ : ℂ => g (P + ζ • T + ζ ^ 2 • M)) (Metric.closedBall 0 1) :=
    hg.continuousOn.comp hdcont.continuousOn (fun ζ hζ => hd ζ (by simpa using hζ))
  -- the maximum on the unit circle
  obtain ⟨ζs, hζs, hmaxs⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩
    (hgd.mono Metric.sphere_subset_closedBall)
  have hζs1 : ‖ζs‖ = 1 := by simpa using hζs
  refine ⟨ζs, hζs1, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (g P - g (P + ζs • T + ζs ^ 2 • M)) / 2 := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; linarith
  -- the maximum of `h_ε` on the closed disc
  have hhc : ContinuousOn (fun ζ : ℂ => g (P + ζ • T + ζ ^ 2 • M) + ε * ‖ζ‖ ^ 2)
      (Metric.closedBall 0 1) := hgd.add (by fun_prop)
  obtain ⟨ζ₀, hζ₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩ hhc
  have hζ₀1 : ‖ζ₀‖ ≤ 1 := by simpa using hζ₀
  have hmax' : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → g (P + ζ • T + ζ ^ 2 • M) + ε * ‖ζ‖ ^ 2 ≤
      g (P + ζ₀ • T + ζ₀ ^ 2 • M) + ε * ‖ζ₀‖ ^ 2 := fun ζ hζ =>
    hmax (show ζ ∈ Metric.closedBall (0 : ℂ) 1 by simpa using hζ)
  have hζ₀lt : ‖ζ₀‖ < 1 := by
    by_contra h
    have h1 : ‖ζ₀‖ = 1 := le_antisymm hζ₀1 (not_lt.1 h)
    have h2 : g (P + ζ₀ • T + ζ₀ ^ 2 • M) ≤ g (P + ζs • T + ζs ^ 2 • M) :=
      hmaxs (show ζ₀ ∈ Metric.sphere (0 : ℂ) 1 by simpa using h1)
    have h3 := hmax' 0 (by simp)
    simp only [zero_smul, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] at h3
    rw [h1] at h3
    linarith
  -- the expansion around the maximum point
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : Cn n, X₀ = P + ζ₀ • T + ζ₀ ^ 2 • M := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Cn n, T₀ = T + (2 * ζ₀) • M := ⟨_, rfl⟩
  have hdexp : ∀ ξ : ℂ, P + (ζ₀ + ξ) • T + (ζ₀ + ξ) ^ 2 • M = X₀ + ξ • T₀ + ξ ^ 2 • M := by
    intro ξ; rw [hX₀, hT₀]; module
  rw [← hX₀] at hmax'
  have hX₀V : X₀ ∈ V := by rw [hX₀]; exact hd ζ₀ hζ₀1
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (2 * (‖M‖ + 1)) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  have hηM : η * ‖M‖ ≤ ε / 2 := by
    have h1 : η * (‖M‖ + 1) = ε / 2 := by rw [hη]; field_simp
    nlinarith [norm_nonneg M]
  obtain ⟨δ, hδ, hballV, hlow⟩ := c1_lower_bound V hV g hg X₀ hX₀V η hηpos
  -- the radius
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (1 - ‖ζ₀‖) (min 1 (δ / (2 * (‖T₀‖ + ‖M‖ + 1)))) := ⟨_, rfl⟩
  have hrpos : 0 < r := by
    rw [hr]; exact lt_min (by linarith) (lt_min one_pos (by positivity))
  have hr1 : r ≤ 1 := by rw [hr]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrζ : ‖ζ₀‖ + r ≤ 1 := by
    have : r ≤ 1 - ‖ζ₀‖ := by rw [hr]; exact min_le_left _ _
    linarith
  have hrδ : r * (‖T₀‖ + ‖M‖ + 1) ≤ δ / 2 := by
    have h : r ≤ δ / (2 * (‖T₀‖ + ‖M‖ + 1)) := by
      rw [hr]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hrT : r * ‖T₀‖ + r * ‖M‖ < δ := by
    have : r * (‖T₀‖ + ‖M‖ + 1) = r * ‖T₀‖ + r * ‖M‖ + r := by ring
    linarith
  have hr2 : r ^ 2 * ‖M‖ ≤ r * ‖M‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [pow_two]; exact mul_le_of_le_one_left hrpos.le hr1
  have hrTn : 0 ≤ r * ‖T₀‖ := by positivity
  have hrMn : 0 ≤ r * ‖M‖ := by positivity
  -- the affine disc at `X₀`
  have hdiscX : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → X₀ + ζ • ((r : ℂ) • T₀) ∈ V := by
    intro ζ hζ
    apply hballV
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hrpos]
    have : ‖ζ‖ * (r * ‖T₀‖) ≤ 1 * (r * ‖T₀‖) := mul_le_mul_of_nonneg_right hζ hrTn
    linarith
  have hsubX := hsub X₀ ((r : ℂ) • T₀) hdiscX
  -- the linear functional `Dg(X₀)` on complex multiples of `M`
  obtain ⟨A₂, hA₂re, hA₂im⟩ : ∃ A₂ : ℂ, A₂.re = fderiv ℝ g X₀ M ∧
      A₂.im = -(fderiv ℝ g X₀ (Complex.I • M)) := ⟨⟨_, _⟩, rfl, rfl⟩
  have hLre : ∀ u : ℂ, fderiv ℝ g X₀ (u • M) = (A₂ * u).re := by
    intro u
    rw [smul_re_im u M, map_add, map_smul, map_smul, Complex.mul_re, hA₂re, hA₂im]
    simp only [smul_eq_mul]
    ring
  -- the pointwise bound on the circle
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = g X₀ - ε * r ^ 2 + η * r ^ 2 * ‖M‖ := ⟨_, rfl⟩
  have hpt : ∀ θ : ℝ, g (X₀ + Complex.exp ((θ : ℂ) * Complex.I) • ((r : ℂ) • T₀)) ≤
      C - (2 * ε * r) * ((starRingEnd ℂ) ζ₀ * Complex.exp ((θ : ℂ) * Complex.I) ^ 1).re
        - r ^ 2 * (A₂ * Complex.exp ((θ : ℂ) * Complex.I) ^ 2).re := by
    intro θ
    obtain ⟨e, he⟩ : ∃ e : ℂ, e = Complex.exp ((θ : ℂ) * Complex.I) := ⟨_, rfl⟩
    rw [← he]
    have hen : ‖e‖ = 1 := by rw [he]; exact Complex.norm_exp_ofReal_mul_I θ
    have hξn : ‖e * (r : ℂ)‖ = r := by
      rw [norm_mul, hen, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    have h1 := hmax' (ζ₀ + e * (r : ℂ)) ((norm_add_le _ _).trans (by rw [hξn]; exact hrζ))
    rw [hdexp] at h1
    have hY : dist (X₀ + (e * (r : ℂ)) • T₀) X₀ < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hξn]; linarith
    have hZ : dist (X₀ + (e * (r : ℂ)) • T₀ + (e * (r : ℂ)) ^ 2 • M) X₀ < δ := by
      rw [dist_eq_norm]
      have h2 : X₀ + (e * (r : ℂ)) • T₀ + (e * (r : ℂ)) ^ 2 • M - X₀ =
          (e * (r : ℂ)) • T₀ + (e * (r : ℂ)) ^ 2 • M := by abel
      rw [h2]
      have h3 := norm_add_le ((e * (r : ℂ)) • T₀) ((e * (r : ℂ)) ^ 2 • M)
      rw [norm_smul, norm_smul, norm_pow, hξn] at h3
      linarith
    have h4 := hlow _ _ hY hZ
    have h5 : X₀ + (e * (r : ℂ)) • T₀ + (e * (r : ℂ)) ^ 2 • M - (X₀ + (e * (r : ℂ)) • T₀) =
        (e * (r : ℂ)) ^ 2 • M := by abel
    rw [h5, norm_smul, norm_pow, hξn, hLre] at h4
    have h6 : (A₂ * (e * (r : ℂ)) ^ 2).re = r ^ 2 * (A₂ * e ^ 2).re := by
      have : A₂ * (e * (r : ℂ)) ^ 2 = (A₂ * e ^ 2) * ((r ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.re_mul_ofReal]; ring
    have h7 : ‖ζ₀ + e * (r : ℂ)‖ ^ 2 = ‖ζ₀‖ ^ 2 + r ^ 2 +
        2 * r * ((starRingEnd ℂ) ζ₀ * e ^ 1).re := by
      rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, hξn, pow_one]
      have : (ζ₀ * (starRingEnd ℂ) (e * (r : ℂ))).re = r * ((starRingEnd ℂ) ζ₀ * e).re := by
        simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [this]; ring
    have h8 : X₀ + e • ((r : ℂ) • T₀) = X₀ + (e * (r : ℂ)) • T₀ := by rw [smul_smul]
    rw [h8, hC]
    rw [h6] at h4
    rw [h7] at h1
    have h9 : ε * (‖ζ₀‖ ^ 2 + r ^ 2 + 2 * r * ((starRingEnd ℂ) ζ₀ * e ^ 1).re) =
        ε * ‖ζ₀‖ ^ 2 + ε * r ^ 2 + 2 * ε * r * ((starRingEnd ℂ) ζ₀ * e ^ 1).re := by ring
    rw [h9] at h1
    linarith
  -- integrate over the circle
  have hFint : IntervalIntegrable
      (fun θ : ℝ => g (X₀ + Complex.exp ((θ : ℂ) * Complex.I) • ((r : ℂ) • T₀)))
      volume (0 : ℝ) (2 * Real.pi) :=
    intervalIntegrable_comp_circleDiscMap hg.continuousOn hdiscX
  have hU1 : IntervalIntegrable (fun θ : ℝ => (2 * ε * r) *
      ((starRingEnd ℂ) ζ₀ * Complex.exp ((θ : ℂ) * Complex.I) ^ 1).re) volume (0 : ℝ) (2 * Real.pi) :=
    ((continuous_re_mul_exp_pow _ 1).const_mul _).intervalIntegrable _ _
  have hU2 : IntervalIntegrable (fun θ : ℝ => r ^ 2 *
      (A₂ * Complex.exp ((θ : ℂ) * Complex.I) ^ 2).re) volume (0 : ℝ) (2 * Real.pi) :=
    ((continuous_re_mul_exp_pow _ 2).const_mul _).intervalIntegrable _ _
  have hUc : IntervalIntegrable (fun _ : ℝ => C) volume (0 : ℝ) (2 * Real.pi) :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hFint
    ((hUc.sub hU1).sub hU2) (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_sub (hUc.sub hU1) hU2, intervalIntegral.integral_sub hUc hU1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_re_mul_exp_pow _ 1 one_ne_zero, integral_re_mul_exp_pow _ 2 two_ne_zero,
    intervalIntegral.integral_const, mul_zero, mul_zero, sub_zero, sub_zero, sub_zero,
    smul_eq_mul] at hmono
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h10 : g X₀ ≤ C := by
    have h11 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (X₀ + Complex.exp ((θ : ℂ) * Complex.I) • ((r : ℂ) • T₀)) ≤
        (2 * Real.pi)⁻¹ * (2 * Real.pi * C) :=
      mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hpi.le)
    rw [inv_mul_cancel_left₀ hpi.ne'] at h11
    linarith
  have h12 : η * r ^ 2 * ‖M‖ ≤ ε / 2 * r ^ 2 := by
    have : η * r ^ 2 * ‖M‖ = η * ‖M‖ * r ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hηM (by positivity)
  have h13 : 0 < ε * r ^ 2 := by positivity
  rw [hC] at h10
  linarith

end CConvexGromov.Paper
