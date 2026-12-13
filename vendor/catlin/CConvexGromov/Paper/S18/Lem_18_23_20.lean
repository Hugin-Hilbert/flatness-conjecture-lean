import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.PartLGradient
import CConvexGromov.Standard.Mkh.Taylor2

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- Moving a point `y` near `p` in the direction `-G` strictly decreases `ρ`, as long as
`dρ(·)G > 0` on the ball `B(p, δ)` containing the segment. -/
private theorem rho_push_lt {n : ℕ} (ρ : Cn n → ℝ) (hρ : ContDiff ℝ 2 ρ) (p G : Cn n) (δ : ℝ)
    (hpos : ∀ y : Cn n, dist y p < δ → 0 < fderiv ℝ ρ y G) (y : Cn n) (hy : dist y p ≤ δ / 2)
    (s : ℝ) (hs : 0 < s) (hsG : s * ‖G‖ < δ / 2) : ρ (y - s • G) < ρ y := by
  have hdiff : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hder : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => ρ (y - τ • G)) (-(fderiv ℝ ρ (y - τ • G) G)) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => y - τ • G) (-G) τ := by
      have := ((hasDerivAt_id τ).smul_const G).const_sub y
      simpa using this
    have h2 := (hdiff (y - τ • G)).hasFDerivAt.comp_hasDerivAt τ h1
    rw [map_neg] at h2
    exact h2
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun τ : ℝ => ρ (y - τ • G))
    (fun τ : ℝ => -(fderiv ℝ ρ (y - τ • G) G)) hs
    (fun τ _ => (hder τ).continuousAt.continuousWithinAt) (fun τ _ => hder τ)
  have hcpos : 0 < fderiv ℝ ρ (y - c • G) G := by
    apply hpos
    have h1 : dist (y - c • G) p ≤ dist y p + ‖c • G‖ := by
      calc dist (y - c • G) p ≤ dist (y - c • G) y + dist y p := dist_triangle _ _ _
        _ = dist y p + ‖c • G‖ := by rw [dist_eq_norm]; simp [add_comm]
    have h2 : ‖c • G‖ ≤ s * ‖G‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc.1]
      exact mul_le_mul_of_nonneg_right hc.2.le (norm_nonneg _)
    linarith
  simp only [zero_smul, sub_zero] at hceq
  have h3 : ρ (y - s • G) - ρ y = -(fderiv ℝ ρ (y - c • G) G) * s := by
    rw [hceq]; field_simp
  have h4 : -(fderiv ℝ ρ (y - c • G) G) * s < 0 := by
    have := mul_pos hcpos hs
    linarith
  linarith

/-- `[lem:R-negative-disc]` Quadratic discs at a point of negative Levi form. Let `ρ ∈ C²(ℂⁿ)`,
`ρ(p) = 0`, `dρ(p) ≠ 0`, and let `t` be a complex tangent vector at `p` (`∑_j ρ_j(p) t_j = 0`) with
negative Levi form. Then there are vectors `ν, T, M` and constants `s₀, κ > 0` such that the
quadratic discs `d_s(ζ) = p - sν + ζT + ζ²M`, `0 < s ≤ s₀`, stay in the unit ball around `p`,
`ρ ∘ d_s < 0` on the closed unit disc and `ρ ∘ d_s ≤ -κ` on the unit circle.
(`T = r t` and `M = c r² ν` in the notation of the plan; only these consequences are used.) -/
theorem lem_18_23_20 {n : ℕ} (ρ : Cn n → ℝ) (hρ : ContDiff ℝ 2 ρ) (p : Cn n) (hp : ρ p = 0)
    (hne : fderiv ℝ ρ p ≠ 0) (t : Cn n) (ht : dFormReal ρ p t = 0)
    (hneg : leviFormVec ρ p t < 0) :
    ∃ (ν T M : Cn n) (s₀ κ : ℝ), 0 < s₀ ∧ 0 < κ ∧
      ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
        dist (p - s • ν + ζ • T + ζ ^ 2 • M) p ≤ 1 ∧
        ρ (p - s • ν + ζ • T + ζ ^ 2 • M) < 0 ∧
        (‖ζ‖ = 1 → ρ (p - s • ν + ζ • T + ζ ^ 2 • M) ≤ -κ) := by
  obtain ⟨G, hG⟩ : ∃ G : Cn n, G = rgrad ρ p := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Cn n →L[ℝ] Cn n →L[ℝ] ℝ, B = fderiv ℝ (fderiv ℝ ρ) p := ⟨_, rfl⟩
  have hG0 : G ≠ 0 := by rw [hG]; exact rgrad_ne_zero ρ p hne
  have hGn : 0 < ‖G‖ := norm_pos_iff.2 hG0
  have hGpos : 0 < ‖G‖ ^ 2 := by positivity
  have hℓG : ∀ u : ℂ, fderiv ℝ ρ p (u • G) = u.re * ‖G‖ ^ 2 := by
    intro u; rw [hG]; exact fderiv_smul_rgrad ρ p u
  have hℓt : ∀ ζ : ℂ, fderiv ℝ ρ p (ζ • t) = 0 := fderiv_smul_eq_zero_of_dFormReal ρ p t ht
  have hsymm : ∀ v w : Cn n, B v w = B w v := by
    intro v w; rw [hB]
    exact (hρ.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) v w
  have hlevi : leviFormVec ρ p t =
      (1 / 4 : ℝ) * (B t t + B (Complex.I • t) (Complex.I • t)) := by
    rw [hB]; exact leviFormVec_eq_hessian ρ p hρ.contDiffAt t
  have htay : (fun z : Cn n => ρ (p + z) - ρ p - fderiv ℝ ρ p z - (1 / 2 : ℝ) * B z z)
      =o[𝓝 0] (fun z : Cn n => ‖z‖ ^ 2) := by
    rw [hB]; exact taylor2_peano ρ p hρ.contDiffAt
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = leviFormVec ρ p t := ⟨_, rfl⟩
  rw [← hlam] at hneg hlevi
  obtain ⟨A, hAre, hAim⟩ : ∃ A : ℂ, A.re = (B t t - B (Complex.I • t) (Complex.I • t)) / 4 ∧
      A.im = -(B t (Complex.I • t)) / 2 := ⟨⟨_, _⟩, rfl, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = -A / ((‖G‖ ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Cn n, M₀ = c • G := ⟨_, rfl⟩
  have hGc : ((‖G‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hGpos.ne'
  -- the first-order term
  have hℓw : ∀ ξ : ℂ, fderiv ℝ ρ p (ξ • t + ξ ^ 2 • M₀) = -(A * ξ ^ 2).re := by
    intro ξ
    rw [map_add, hℓt, zero_add, hM₀, smul_smul, hℓG]
    have h1 : ξ ^ 2 * c * ((‖G‖ ^ 2 : ℝ) : ℂ) = -(A * ξ ^ 2) := by
      rw [hc]; field_simp
    have h2 := congrArg Complex.re h1
    rw [Complex.re_mul_ofReal, Complex.neg_re] at h2
    exact h2
  -- the quadratic term on the tangent direction
  have hQ : ∀ ξ : ℂ, (1 / 2 : ℝ) * B (ξ • t) (ξ • t) = lam * ‖ξ‖ ^ 2 + (A * ξ ^ 2).re := by
    intro ξ
    rw [smul_re_im ξ t]
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [hsymm (Complex.I • t) t, hlevi, Complex.sq_norm, Complex.normSq_apply]
    simp only [pow_two, Complex.mul_re, Complex.mul_im, hAre, hAim]
    ring
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = ‖B‖ * (‖t‖ * ‖M₀‖ + ‖M₀‖ ^ 2) := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ‖t‖ + ‖M₀‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hwnorm : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → ‖ξ • t + ξ ^ 2 • M₀‖ ≤ ‖ξ‖ * (N + 1) := by
    intro ξ hξ
    have h1 := norm_add_le (ξ • t) (ξ ^ 2 • M₀)
    rw [norm_smul, norm_smul, norm_pow] at h1
    have h2 : ‖ξ‖ ^ 2 * ‖M₀‖ ≤ ‖ξ‖ * ‖M₀‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [pow_two]
      exact mul_le_of_le_one_left (norm_nonneg _) hξ
    have h3 : ‖ξ‖ * (N + 1) = ‖ξ‖ * ‖t‖ + ‖ξ‖ * ‖M₀‖ + ‖ξ‖ := by rw [hN]; ring
    linarith [norm_nonneg ξ]
  have hBw : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → (1 / 2 : ℝ) * B (ξ • t + ξ ^ 2 • M₀) (ξ • t + ξ ^ 2 • M₀) ≤
      lam * ‖ξ‖ ^ 2 + (A * ξ ^ 2).re + C₃ * ‖ξ‖ ^ 3 := by
    intro ξ hξ
    have h1 : B (ξ • t) (ξ ^ 2 • M₀) ≤ ‖B‖ * (‖ξ‖ * ‖t‖) * (‖ξ‖ ^ 2 * ‖M₀‖) := by
      have := B.le_opNorm₂ (ξ • t) (ξ ^ 2 • M₀)
      rw [norm_smul, norm_smul, norm_pow] at this
      exact (le_abs_self _).trans this
    have h2 : B (ξ ^ 2 • M₀) (ξ ^ 2 • M₀) ≤ ‖B‖ * (‖ξ‖ ^ 2 * ‖M₀‖) * (‖ξ‖ ^ 2 * ‖M₀‖) := by
      have := B.le_opNorm₂ (ξ ^ 2 • M₀) (ξ ^ 2 • M₀)
      rw [norm_smul, norm_pow] at this
      exact (le_abs_self _).trans this
    have h3 : ‖ξ‖ ^ 4 ≤ ‖ξ‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg _) hξ (by norm_num)
    have h4 : ‖B‖ * ‖M₀‖ ^ 2 * ‖ξ‖ ^ 4 ≤ ‖B‖ * ‖M₀‖ ^ 2 * ‖ξ‖ ^ 3 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 0 ≤ ‖B‖ * ‖M₀‖ ^ 2 * ‖ξ‖ ^ 4 := by positivity
    have hexp : B (ξ • t + ξ ^ 2 • M₀) (ξ • t + ξ ^ 2 • M₀) =
        B (ξ • t) (ξ • t) + 2 * B (ξ • t) (ξ ^ 2 • M₀) + B (ξ ^ 2 • M₀) (ξ ^ 2 • M₀) := by
      simp only [map_add, FunLike.coe_add, Pi.add_apply]
      rw [hsymm (ξ ^ 2 • M₀) (ξ • t)]
      ring
    have hq := hQ ξ
    rw [hexp, hC₃]
    have h6 : ‖B‖ * (‖ξ‖ * ‖t‖) * (‖ξ‖ ^ 2 * ‖M₀‖) = ‖B‖ * ‖t‖ * ‖M₀‖ * ‖ξ‖ ^ 3 := by ring
    have h7 : ‖B‖ * (‖ξ‖ ^ 2 * ‖M₀‖) * (‖ξ‖ ^ 2 * ‖M₀‖) = ‖B‖ * ‖M₀‖ ^ 2 * ‖ξ‖ ^ 4 := by ring
    have h8 : ‖B‖ * (‖t‖ * ‖M₀‖ + ‖M₀‖ ^ 2) * ‖ξ‖ ^ 3 =
        ‖B‖ * ‖t‖ * ‖M₀‖ * ‖ξ‖ ^ 3 + ‖B‖ * ‖M₀‖ ^ 2 * ‖ξ‖ ^ 3 := by ring
    rw [h6] at h1
    rw [h7] at h2
    rw [h8]
    linarith
  -- the Taylor remainder
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = -lam / (4 * (N + 1) ^ 2) := ⟨_, rfl⟩
  have hN1 : 0 < N + 1 := by linarith
  have hηpos : 0 < η := by
    rw [hη]; apply div_pos (by linarith) (by positivity)
  have hηN : η * (N + 1) ^ 2 = -lam / 4 := by
    rw [hη]; field_simp
  obtain ⟨δ₁, hδ₁, htay'⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp htay) hηpos)
  -- positivity of the derivative along `G`
  have hcont : Continuous (fun y : Cn n => fderiv ℝ ρ y G) :=
    (hρ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpG : 0 < fderiv ℝ ρ p G := by
    have := hℓG 1
    rw [one_smul] at this
    rw [this]; simpa using hGpos
  obtain ⟨δ₂', hδ₂', hpos'⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (lt_mem_nhds hpG))
  obtain ⟨δ₂, hδ₂def⟩ : ∃ δ₂ : ℝ, δ₂ = min δ₂' 1 := ⟨_, rfl⟩
  have hδ₂ : 0 < δ₂ := by rw [hδ₂def]; exact lt_min hδ₂' one_pos
  have hδ₂1 : δ₂ ≤ 1 := by rw [hδ₂def]; exact min_le_right _ _
  have hpos : ∀ y : Cn n, dist y p < δ₂ → 0 < fderiv ℝ ρ y G := fun y hy =>
    hpos' (lt_of_lt_of_le hy (by rw [hδ₂def]; exact min_le_left _ _))
  -- the radius
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min 1 (min (δ₁ / (2 * (N + 1)))
      (min (-lam / (4 * (C₃ + 1))) (δ₂ / (2 * (N + 1))))) := ⟨_, rfl⟩
  have hC1 : 0 < C₃ + 1 := by linarith
  have hrpos : 0 < r := by
    rw [hr]
    refine lt_min one_pos (lt_min (by positivity) (lt_min ?_ (by positivity)))
    exact div_pos (by linarith) (by positivity)
  have hr1 : r ≤ 1 := by rw [hr]; exact min_le_left _ _
  have hrδ₁ : r * (N + 1) ≤ δ₁ / 2 := by
    have h : r ≤ δ₁ / (2 * (N + 1)) := by
      rw [hr]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hrC : r * (C₃ + 1) ≤ -lam / 4 := by
    have h : r ≤ -lam / (4 * (C₃ + 1)) := by
      rw [hr]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hrδ₂ : r * (N + 1) ≤ δ₂ / 2 := by
    have h : r ≤ δ₂ / (2 * (N + 1)) := by
      rw [hr]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  -- the main estimate on the disc without the push
  have hmain : ∀ ξ : ℂ, ‖ξ‖ ≤ r → ρ (p + (ξ • t + ξ ^ 2 • M₀)) ≤ lam / 2 * ‖ξ‖ ^ 2 := by
    intro ξ hξ
    have hξ1 : ‖ξ‖ ≤ 1 := hξ.trans hr1
    have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
    have hw := hwnorm ξ hξ1
    have hw2 : ‖ξ‖ * (N + 1) ≤ r * (N + 1) := mul_le_mul_of_nonneg_right hξ hN1.le
    have hwδ : dist (ξ • t + ξ ^ 2 • M₀) 0 < δ₁ := by
      rw [dist_zero_right]; linarith
    have ht' := htay' hwδ
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ξ • t + ξ ^ 2 • M₀‖ ^ 2)] at ht'
    have ht'' := (le_abs_self _).trans ht'
    rw [hp, hℓw ξ] at ht''
    have hb := hBw ξ hξ1
    have hsq : ‖ξ • t + ξ ^ 2 • M₀‖ ^ 2 ≤ (‖ξ‖ * (N + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h6 : η * ‖ξ • t + ξ ^ 2 • M₀‖ ^ 2 ≤ -lam / 4 * ‖ξ‖ ^ 2 := by
      calc η * ‖ξ • t + ξ ^ 2 • M₀‖ ^ 2 ≤ η * (‖ξ‖ * (N + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hηpos.le
        _ = η * (N + 1) ^ 2 * ‖ξ‖ ^ 2 := by ring
        _ = -lam / 4 * ‖ξ‖ ^ 2 := by rw [hηN]
    have h7 : C₃ * ‖ξ‖ ^ 3 ≤ -lam / 4 * ‖ξ‖ ^ 2 := by
      have h8 : C₃ * ‖ξ‖ ≤ r * (C₃ + 1) := by
        have h9 : C₃ * ‖ξ‖ ≤ C₃ * r := mul_le_mul_of_nonneg_left hξ hC₃0
        have h10 : r * (C₃ + 1) = C₃ * r + r := by ring
        linarith
      calc C₃ * ‖ξ‖ ^ 3 = C₃ * ‖ξ‖ * ‖ξ‖ ^ 2 := by ring
        _ ≤ -lam / 4 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right (h8.trans hrC) (by positivity)
    linarith
  -- the discs
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = δ₂ / (4 * (‖G‖ + 1)) := ⟨_, rfl⟩
  have hs₀pos : 0 < s₀ := by rw [hs₀]; positivity
  have hs₀G : s₀ * ‖G‖ ≤ δ₂ / 4 := by
    have h1 : s₀ * (‖G‖ + 1) = δ₂ / 4 := by rw [hs₀]; field_simp
    have h2 : s₀ * ‖G‖ ≤ s₀ * (‖G‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hs₀pos.le
    linarith
  refine ⟨G, (r : ℂ) • t, ((r : ℂ) ^ 2) • M₀, s₀, -lam / 2 * r ^ 2, hs₀pos,
    mul_pos (by linarith) (pow_pos hrpos 2), ?_⟩
  intro s hs hss ζ hζ
  have hξn : ‖ζ * (r : ℂ)‖ = ‖ζ‖ * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
  have hξr : ‖ζ * (r : ℂ)‖ ≤ r := by
    rw [hξn]; exact mul_le_of_le_one_left hrpos.le hζ
  have hpt : p - s • G + ζ • (r : ℂ) • t + ζ ^ 2 • ((r : ℂ) ^ 2) • M₀ =
      (p + ((ζ * (r : ℂ)) • t + (ζ * (r : ℂ)) ^ 2 • M₀)) - s • G := by
    rw [smul_smul, smul_smul, mul_pow]
    abel
  rw [hpt]
  have hm := hmain _ hξr
  have hw := hwnorm _ (hξr.trans hr1)
  have hwδ : ‖(ζ * (r : ℂ)) • t + (ζ * (r : ℂ)) ^ 2 • M₀‖ ≤ δ₂ / 2 :=
    hw.trans ((mul_le_mul_of_nonneg_right hξr hN1.le).trans hrδ₂)
  have hy : dist (p + ((ζ * (r : ℂ)) • t + (ζ * (r : ℂ)) ^ 2 • M₀)) p ≤ δ₂ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left]; exact hwδ
  have hsG : s * ‖G‖ ≤ δ₂ / 4 := (mul_le_mul_of_nonneg_right hss (norm_nonneg _)).trans hs₀G
  have hlt := rho_push_lt ρ hρ p G δ₂ hpos _ hy s hs (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    have h1 : p + ((ζ * (r : ℂ)) • t + (ζ * (r : ℂ)) ^ 2 • M₀) - s • G - p =
        ((ζ * (r : ℂ)) • t + (ζ * (r : ℂ)) ^ 2 • M₀) - s • G := by abel
    rw [h1]
    have h2 := norm_sub_le ((ζ * (r : ℂ)) • t + (ζ * (r : ℂ)) ^ 2 • M₀) (s • G)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h2
    linarith
  · have h1 : lam / 2 * ‖ζ * (r : ℂ)‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith
  · intro hζ1
    rw [hξn, hζ1, one_mul] at hm
    linarith

end CConvexGromov.Paper
