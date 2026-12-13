import CConvexGromov.Standard.Mkh.Flat
import CConvexGromov.Standard.Mkh.PartFWeak
import CConvexGromov.Standard.Mkh.PartFHardy
import CConvexGromov.Paper.S18.Lem_18_23_24
import CConvexGromov.Paper.S18.Lem_18_23_28
import CConvexGromov.Paper.S18.Prop_18_23_29

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convergence in `L²(E)` implies convergence in `L²(S)`. -/
private theorem tendsto_eLpNorm_restrict {f : ℕ → E → ℂ} {f₀ : E → ℂ} (S : Set E)
    (h : Tendsto (fun k => eLpNorm (f k - f₀) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k - f₀) 2 (volume.restrict S)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- The integral of an integrable function over the slab `S_δ` tends to `0` as `δ → 0+`. -/
private theorem tendsto_setIntegral_slab_zero (e : E) {f : E → ℝ} (hf : Integrable f volume) :
    Tendsto (fun δ : ℝ => ∫ y in slab e δ, f y) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => ∫ y, (slab e δ).indicator f y) (𝓝[>] 0)
      (𝓝 (∫ _ : E, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖) ?_ ?_ hf.norm ?_
    · exact Eventually.of_forall fun δ =>
        hf.aestronglyMeasurable.indicator (measurableSet_slab e δ)
    · exact Eventually.of_forall fun δ => Eventually.of_forall fun y =>
        norm_indicator_le_norm_self _ _
    · refine Eventually.of_forall fun y => ?_
      have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, (slab e δ).indicator f y = 0 := by
        by_cases ht : 0 ≤ inner ℝ y e
        · exact Eventually.of_forall fun δ =>
            Set.indicator_of_notMem (fun hy => absurd hy.2 (not_lt.2 ht)) _
        · rw [not_le] at ht
          have h3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < -inner ℝ y e :=
            nhdsWithin_le_nhds (Iio_mem_nhds (neg_pos.2 ht))
          filter_upwards [h3] with δ hδ
          exact Set.indicator_of_notMem (fun hy => by linarith [hy.1]) _
      exact tendsto_const_nhds.congr' (h2.mono fun δ h => h.symm)
  have e1 : ∀ δ : ℝ, ∫ y, (slab e δ).indicator f y = ∫ y in slab e δ, f y := fun δ =>
    integral_indicator (measurableSet_slab e δ)
  simp_rw [e1, integral_zero] at h1
  exact h1

/-- `[thm:R-flat]` Normal regularity in a half-space. Let `N ∈ L²(E)` vanish outside a compact
subset of the open set `W` and on `{⟨y,e⟩ > 0}`. Assume `(α)`: `D_e N = -G₀ + ∑ D_{w_i} G_i` in
distributions with `G₀, G_i ∈ L²` and `w_i ⟂ e`; and `(β)`: `|∫ N div(B∇ψ)| ≤ M (‖∇ψ‖ + ‖ψ‖)` for
test functions `ψ` supported in `{⟨y,e⟩ < 0} ∩ W`, where `B` is a smooth bounded field of symmetric
maps with bounded derivative, uniformly elliptic on `W`. Then `N` has a weak derivative `D_e N ∈ L²`,
`∫_{S_δ} |N|² ≤ δ² ∫_{S_δ} |D_e N|²` on the slabs `S_δ = {-δ < ⟨y,e⟩ < 0}`, and
`δ⁻² ∫_{S_δ} |N|² → 0`. -/
theorem thm_18_23_30 (e : E) (he : ‖e‖ = 1) (W : Set E) (hW : IsOpen W)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ ∞ B) (MB : ℝ) (hB1 : ∀ y, ‖B y‖ ≤ MB)
    (hB2 : ∀ y, ‖fderiv ℝ B y‖ ≤ MB)
    (hBs : ∀ y ξ ζ, inner ℝ (B y ξ) ζ = inner ℝ ξ (B y ζ))
    (lam : ℝ) (hlam : 0 < lam) (hBe : ∀ y ∈ W, ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (B y ξ) ξ)
    (N : E → ℂ) (hN : MemLp N 2 volume) (K₀ : Set E) (hK₀ : IsCompact K₀) (hK₀W : K₀ ⊆ W)
    (hN0 : ∀ᵐ y, y ∉ K₀ → N y = 0) (hN1 : ∀ᵐ y, 0 < inner ℝ y e → N y = 0)
    (m : ℕ) (G₀ : E → ℂ) (G : Fin m → E → ℂ) (w : Fin m → E)
    (hG₀ : MemLp G₀ 2 volume) (hG : ∀ i, MemLp (G i) 2 volume)
    (hw : ∀ i, inner ℝ (w i) e = 0)
    (hα : ∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ y, N y * fderiv ℝ θ y e =
        (∫ y, G₀ y * θ y) + ∑ i, ∫ y, G i y * fderiv ℝ θ y (w i))
    (M : ℝ)
    (hβ : ∀ ψ : E → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ {y | inner ℝ y e < 0} ∩ W →
      ‖∫ y, N y * divB B ψ y‖ ≤ M * (gradL2 ψ + Real.sqrt (∫ y, ‖ψ y‖ ^ 2))) :
    ∃ g : E → ℂ, HasWeakDeriv e N g ∧
      (∀ δ : ℝ, 0 < δ →
        ∫ y in slab e δ, ‖N y‖ ^ 2 ≤ δ ^ 2 * ∫ y in slab e δ, ‖g y‖ ^ 2) ∧
      Tendsto (fun δ : ℝ => δ⁻¹ ^ 2 * ∫ y in slab e δ, ‖N y‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  -- bumps of radius `ε₀ / (k + 2)` with a common Friedrichs constant
  obtain ⟨CF, hCF⟩ := exists_bump_friedrichsConst_le (E := E)
  obtain ⟨ε₀, hε₀, C, hC⟩ := prop_18_23_29 e he W hW B hB MB hB1 hB2 hBs lam hlam hBe N hN K₀
    hK₀ hK₀W hN0 hN1 m G₀ G w hG₀ hG hw hα M hβ CF
  have hεpos : ∀ k : ℕ, 0 < ε₀ / ((k : ℝ) + 2) := fun k => by positivity
  choose φ hφr hφc using fun k : ℕ => hCF (ε₀ / ((k : ℝ) + 2)) (hεpos k)
  have hφlt : ∀ k, (φ k).rOut < ε₀ := fun k => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hφr, div_lt_iff₀ (by positivity)]
    nlinarith
  -- the uniform bound of the energy proposition in the direction `e`
  choose gm hgm hgmb using fun k : ℕ => hC (φ k) (hφlt k) (hφc k) e
  -- `J N → N` in `L²`
  have htend : Tendsto (fun k => eLpNorm (tmoll e (φ k) N - N) 2 volume) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases htop : ε = ⊤
    · exact ⟨0, fun k _ => htop ▸ le_top⟩
    obtain ⟨δ, hδ, hδφ⟩ :=
      (lem_18_23_24 e he).2.2.1 N hN ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    obtain ⟨n, hn⟩ := exists_nat_gt (ε₀ / δ)
    refine ⟨n, fun k hk => ?_⟩
    have hlt : (φ k).rOut < δ := by
      have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : ε₀ / δ < (k : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hδ] at h1
      rw [hφr, div_lt_iff₀ (by positivity)]
      linarith
    have h2 := hδφ (φ k) hlt
    rwa [ENNReal.ofReal_toReal htop] at h2
  -- closedness of weak derivatives
  obtain ⟨g, hg, -⟩ := hasWeakDeriv_of_tendsto (C * ‖e‖) hN hgm hgmb htend
  have hgL : MemLp g 2 volume := hg.2.1
  -- approximation from inside the half-space
  obtain ⟨ψ, hψ, hψN, hψd⟩ := lem_18_23_28 e he N hN K₀ W hK₀ hW hK₀W hN0 hN1
  have hψd' := hψd e g hg
  have hψmem : ∀ k, MemLp (ψ k) 2 volume := fun k =>
    (hψ k).1.continuous.memLp_of_hasCompactSupport (hψ k).2.1
  have hdmem : ∀ k, MemLp (fun y => fderiv ℝ (ψ k) y e) 2 volume := fun k =>
    (((hψ k).1.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport ((hψ k).2.1.fderiv_apply ℝ e)
  have hardy : ∀ δ : ℝ, 0 < δ →
      ∫ y in slab e δ, ‖N y‖ ^ 2 ≤ δ ^ 2 * ∫ y in slab e δ, ‖g y‖ ^ 2 := by
    intro δ hδ
    have l1 := tendsto_integral_norm_sq_of_tendsto_eLpNorm (μ := volume.restrict (slab e δ))
      (fun k => (hψmem k).restrict _) (hN.restrict _) (tendsto_eLpNorm_restrict _ hψN)
    have l2 := tendsto_integral_norm_sq_of_tendsto_eLpNorm (μ := volume.restrict (slab e δ))
      (fun k => (hdmem k).restrict _) (hgL.restrict _) (tendsto_eLpNorm_restrict _ hψd')
    exact le_of_tendsto_of_tendsto' l1 (l2.const_mul (δ ^ 2)) (fun k =>
      slab_hardy_smooth e he (ψ k) (hψ k).1 (hψ k).2.1 (fun y hy => ((hψ k).2.2 hy).1) δ hδ)
  refine ⟨g, hg, hardy, ?_⟩
  -- the last limit
  have hgsq : Integrable (fun y => ‖g y‖ ^ 2) volume := hgL.norm.integrable_sq
  have hlim := tendsto_setIntegral_slab_zero e hgsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun δ =>
      mul_nonneg (by positivity) (integral_nonneg fun y => by positivity)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    calc δ⁻¹ ^ 2 * ∫ y in slab e δ, ‖N y‖ ^ 2
        ≤ δ⁻¹ ^ 2 * (δ ^ 2 * ∫ y in slab e δ, ‖g y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hardy δ hδ') (by positivity)
      _ = ∫ y in slab e δ, ‖g y‖ ^ 2 := by field_simp

end CConvexGromov.Paper
