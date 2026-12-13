-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Paper.S18.Lem_18_18_6

namespace CConvexGromov.Paper

open CConvexGromov.Standard.SignedDistance
open Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

/-- `[lem:R-ift]` Regularity along the normal lines, by the inverse function theorem applied to
`(y, s) ↦ (y + s N(y), ρ(y))`, where `N` is the normalised gradient of a local defining
function `ρ`: with local data of radius `r` and curvature bound `L`, `r L < 1`, the signed
distance is `C^{m+1}` at `p + t N(p)` for `|t| < r` whenever `1 ≤ m` and `ρ` is `C^{m+1}`, and
its derivative there is `⟪N(p), ·⟫`. -/
theorem lem_18_18_7 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} (hΩ : IsOpen Ω) {k : WithTop ℕ∞} {r L : ℝ}
    (hrL : r * L < 1) {p : F} {ρ : F → ℝ} {δ : ℝ} (hD : LocalData k Ω r L p ρ δ)
    (hp : p ∈ frontier Ω) {t : ℝ} (ht : |t| < r) {m : ℕ} (hm : 1 ≤ m)
    (hmk : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ k) :
    ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (sdist Ω) (p + t • unitGrad ρ p) ∧
      fderiv ℝ (sdist Ω) (p + t • unitGrad ρ p) = innerSL ℝ (unitGrad ρ p) := by
  have hr : 0 < r := (abs_nonneg t).trans_lt ht
  have hpB : p ∈ ball p δ := mem_ball_self hD.pos
  have hρm : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) ρ p := (hD.contDiffAt p hpB).of_le hmk
  have hρm' : ContDiffAt ℝ m ρ p := hρm.of_le (by norm_cast; omega)
  have hNm : ContDiffAt ℝ m (unitGrad ρ) p := contDiffAt_unitGrad hρm (hD.fderiv_ne p hpB)
  have hm0 : (m : WithTop ℕ∞) ≠ 0 := by norm_cast; omega
  have hρd : HasFDerivAt ρ (fderiv ℝ ρ p) p := (hρm'.differentiableAt hm0).hasFDerivAt
  have hNd : HasFDerivAt (unitGrad ρ) (fderiv ℝ (unitGrad ρ) p) p :=
    (hNm.differentiableAt hm0).hasFDerivAt
  have hν1 : ‖unitGrad ρ p‖ = 1 := norm_unitGrad (hD.fderiv_ne p hpB)
  have hρp : ρ p = 0 := eq_zero_of_mem_frontier hΩ (isOpen_ball.mem_nhds hpB) hD.mem_iff
    hρd.continuousAt hp
  -- the map and its derivative
  let G : F × ℝ → F × ℝ := fun z => (z.1 + z.2 • unitGrad ρ z.1, ρ z.1)
  have hG : ContDiffAt ℝ m G (p, t) := by
    refine ContDiffAt.prodMk (contDiffAt_fst.add (contDiffAt_snd.smul ?_)) ?_
    · exact ContDiffAt.comp (p, t) hNm contDiffAt_fst
    · exact ContDiffAt.comp (p, t) hρm' contDiffAt_fst
  obtain ⟨N', hN'⟩ : ∃ N', N' = fderiv ℝ (unitGrad ρ) p := ⟨_, rfl⟩
  rw [← hN'] at hNd
  let G' : F × ℝ →L[ℝ] F × ℝ :=
    (ContinuousLinearMap.fst ℝ F ℝ + (t • N'.comp (ContinuousLinearMap.fst ℝ F ℝ) +
      (ContinuousLinearMap.snd ℝ F ℝ).smulRight (unitGrad ρ p))).prod
      ((fderiv ℝ ρ p).comp (ContinuousLinearMap.fst ℝ F ℝ))
  have hG' : HasFDerivAt G G' (p, t) := by
    have hfst : HasFDerivAt (Prod.fst : F × ℝ → F) (ContinuousLinearMap.fst ℝ F ℝ) (p, t) :=
      hasFDerivAt_fst
    have h1 : HasFDerivAt (fun z : F × ℝ => unitGrad ρ z.1)
        (N'.comp (ContinuousLinearMap.fst ℝ F ℝ)) (p, t) :=
      HasFDerivAt.comp (g := unitGrad ρ) (p, t) hNd hfst
    have h2 : HasFDerivAt (fun z : F × ℝ => z.2 • unitGrad ρ z.1)
        (t • N'.comp (ContinuousLinearMap.fst ℝ F ℝ) +
          (ContinuousLinearMap.snd ℝ F ℝ).smulRight (unitGrad ρ p)) (p, t) :=
      (hasFDerivAt_snd (p := (p, t))).smul h1
    exact (hfst.add h2).prodMk (HasFDerivAt.comp (g := ρ) (p, t) hρd hfst)
  have hNL : ‖N'‖ ≤ L := hN' ▸ hD.norm_fderiv_le p hpB
  have hinj : ∀ z : F × ℝ, G' z = 0 → z = 0 := by
    rintro ⟨v, τ⟩ hz
    have hz1 : v + (t • N' v + τ • unitGrad ρ p) = 0 := congrArg Prod.fst hz
    have hz2 : fderiv ℝ ρ p v = 0 := congrArg Prod.snd hz
    have hNv : ⟪unitGrad ρ p, v⟫ = 0 := by
      have := fderiv_apply_eq ρ p v
      rw [hz2] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (norm_ne_zero_iff.2 (hD.fderiv_ne p hpB))
    have hv : v = 0 := by
      have h3 : ⟪v + (t • N' v + τ • unitGrad ρ p), v⟫ = 0 := by rw [hz1, inner_zero_left]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hNv,
        mul_zero, add_zero, real_inner_self_eq_norm_sq] at h3
      have h4 : |⟪N' v, v⟫| ≤ L * ‖v‖ ^ 2 := by
        calc |⟪N' v, v⟫| ≤ ‖N' v‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖N'‖ * ‖v‖) * ‖v‖ := by gcongr; exact N'.le_opNorm v
          _ ≤ (L * ‖v‖) * ‖v‖ := by gcongr
          _ = L * ‖v‖ ^ 2 := by ring
      by_contra hv0
      have hvpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
      have hL0 : 0 ≤ L := (norm_nonneg N').trans hNL
      have h5 : ‖v‖ ^ 2 ≤ |t| * (L * ‖v‖ ^ 2) := by
        calc ‖v‖ ^ 2 = |t * ⟪N' v, v⟫| := by
              rw [show t * ⟪N' v, v⟫ = -‖v‖ ^ 2 by linarith, abs_neg, abs_of_pos hvpos]
          _ = |t| * |⟪N' v, v⟫| := abs_mul _ _
          _ ≤ |t| * (L * ‖v‖ ^ 2) := by gcongr
      have h6 : |t| * (L * ‖v‖ ^ 2) ≤ r * (L * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right ht.le (mul_nonneg hL0 hvpos.le)
      have h7 : r * L * ‖v‖ ^ 2 < 1 * ‖v‖ ^ 2 := mul_lt_mul_of_pos_right hrL hvpos
      linarith
    subst hv
    have hτ : τ • unitGrad ρ p = 0 := by simpa using hz1
    have hτ0 : τ = 0 := by
      rcases smul_eq_zero.1 hτ with h | h
      · exact h
      · rw [h, norm_zero] at hν1
        exact absurd hν1 zero_ne_one
    rw [hτ0]
    rfl
  have hker : LinearMap.ker (G' : F × ℝ →ₗ[ℝ] F × ℝ) = ⊥ := LinearMap.ker_eq_bot'.2 hinj
  have hrange : LinearMap.range (G' : F × ℝ →ₗ[ℝ] F × ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker))
  let e : (F × ℝ) ≃L[ℝ] (F × ℝ) := ContinuousLinearEquiv.ofBijective G' hker hrange
  have he : (e : F × ℝ →L[ℝ] F × ℝ) = G' := by
    ext z <;> rfl
  have hGe : HasFDerivAt G (e : F × ℝ →L[ℝ] F × ℝ) (p, t) := he ▸ hG'
  -- the local inverse
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = p + t • unitGrad ρ p := ⟨_, rfl⟩
  rw [← hx₀]
  have hGpt : G (p, t) = (x₀, 0) := Prod.ext hx₀.symm hρp
  let H : F × ℝ → F × ℝ := hG.localInverse hGe hm0
  have hH : ContDiffAt ℝ m H (x₀, 0) := hGpt ▸ hG.to_localInverse hGe hm0
  have hHpt : H (x₀, 0) = (p, t) := hGpt ▸ hG.localInverse_apply_image hGe hm0
  have hright : ∀ᶠ w in 𝓝 (x₀, (0 : ℝ)), G (H w) = w :=
    hGpt ▸ (hG.hasStrictFDerivAt' hGe hm0).eventually_right_inverse
  let φ : F → F × ℝ := fun x => H (x, 0)
  have hφ : ContDiffAt ℝ m φ x₀ :=
    ContDiffAt.comp x₀ hH (contDiffAt_id.prodMk contDiffAt_const)
  have hφ0 : φ x₀ = (p, t) := hHpt
  have hmk0 : ContinuousAt (fun x : F => (x, (0 : ℝ))) x₀ := by fun_prop
  have ev1 : ∀ᶠ x in 𝓝 x₀, G (φ x) = (x, 0) := hmk0.eventually hright
  have hT : Tendsto φ (𝓝 x₀) (𝓝 (p, t)) := by
    have := hφ.continuousAt.tendsto
    rwa [hφ0] at this
  have ev2 : ∀ᶠ x in 𝓝 x₀, φ x ∈ ball p δ ×ˢ {s : ℝ | |s| < r} :=
    hT.eventually (prod_mem_nhds (ball_mem_nhds p hD.pos)
      ((isOpen_lt continuous_abs continuous_const).mem_nhds ht))
  have key : ∀ᶠ x in 𝓝 x₀, (φ x).1 ∈ frontier Ω ∧ (φ x).1 ∈ ball p δ ∧ |(φ x).2| < r ∧
      x = (φ x).1 + (φ x).2 • unitGrad ρ (φ x).1 := by
    filter_upwards [ev1, ev2] with x h1 h2
    have hy : (φ x).1 ∈ ball p δ := h2.1
    have hG1 : (φ x).1 + (φ x).2 • unitGrad ρ (φ x).1 = x := congrArg Prod.fst h1
    have hG2 : ρ (φ x).1 = 0 := congrArg Prod.snd h1
    exact ⟨mem_frontier_of_eq_zero hΩ (isOpen_ball.mem_nhds hy) hD.mem_iff hG2
      (hD.fderiv_ne _ hy), hy, h2.2, hG1.symm⟩
  have hsd : sdist Ω =ᶠ[𝓝 x₀] fun x => (φ x).2 := by
    filter_upwards [key] with x hx
    obtain ⟨hf, hy, hs, hxe⟩ := hx
    have := lem_18_18_2 hΩ hf (hD.isOuterNormal _ hy hf) hs
    rwa [← hxe] at this
  have hmtop : (m : WithTop ℕ∞) ≠ ∞ := by
    exact_mod_cast ENat.coe_ne_top m
  have hdiff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ (sdist Ω) x := by
    filter_upwards [hφ.eventually hmtop, hsd.eventually_nhds] with x h1 h2
    exact ((contDiffAt_snd.comp x h1).congr_of_eventuallyEq h2).differentiableAt hm0
  have hfd : ∀ᶠ x in 𝓝 x₀, HasFDerivAt (sdist Ω) (innerCLM (unitGrad ρ (φ x).1)) x := by
    filter_upwards [key, hdiff] with x hx hd
    obtain ⟨hf, hy, hs, hxe⟩ := hx
    have hd' : DifferentiableAt ℝ (sdist Ω) ((φ x).1 + (φ x).2 • unitGrad ρ (φ x).1) := by
      rw [← hxe]
      exact hd
    have := lem_18_18_6 hΩ hf (hD.isOuterNormal _ hy hf) hs hd'
    rw [← hxe] at this
    rw [innerCLM_apply, ← this]
    exact hd.hasFDerivAt
  have hcd : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (sdist Ω) x₀ := by
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun x => innerCLM (unitGrad ρ (φ x).1), hfd.exists_mem, ?_⟩
    have hNφ : ContDiffAt ℝ m (unitGrad ρ) (φ x₀).1 := by
      rw [hφ0]
      exact hNm
    have hfs : ContDiffAt ℝ m (fun x => (φ x).1) x₀ := contDiffAt_fst.comp x₀ hφ
    have hNc : ContDiffAt ℝ m (fun x => unitGrad ρ (φ x).1) x₀ :=
      ContDiffAt.comp (g := unitGrad ρ) x₀ hNφ hfs
    exact ContDiffAt.comp (g := innerCLM) x₀ innerCLM.contDiff.contDiffAt hNc
  refine ⟨hcd, ?_⟩
  have hd0 : DifferentiableAt ℝ (sdist Ω) (p + t • unitGrad ρ p) := by
    rw [← hx₀]
    exact hcd.differentiableAt (by norm_cast)
  rw [hx₀]
  exact lem_18_18_6 hΩ hp (hD.isOuterNormal p hpB hp) ht hd0

end CConvexGromov.Paper

