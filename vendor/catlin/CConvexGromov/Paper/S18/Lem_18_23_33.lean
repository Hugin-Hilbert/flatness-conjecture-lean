import CConvexGromov.Standard.Mkh.PartEChart
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant of a rank-one perturbation of the identity. -/
theorem lem_18_23_33_det (φ : E →L[ℝ] ℝ) (e : E) :
    (ContinuousLinearMap.id ℝ E + φ.smulRight e).det = 1 + φ e := by
  classical
  let b := Module.finBasis ℝ E
  have hM : LinearMap.toMatrix b b
      ((ContinuousLinearMap.id ℝ E + φ.smulRight e : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      1 + Matrix.replicateCol Unit (fun i => b.repr e i) *
        Matrix.replicateRow Unit (fun j => φ (b j)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [Matrix.mul_apply, Matrix.one_apply, Finsupp.single_apply, mul_comm, eq_comm]
  have h1 : (ContinuousLinearMap.id ℝ E + φ.smulRight e).det =
      (LinearMap.toMatrix b b
        ((ContinuousLinearMap.id ℝ E + φ.smulRight e : E →L[ℝ] E) : E →ₗ[ℝ] E)).det :=
    (LinearMap.det_toMatrix b _).symm
  rw [h1, hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  have h2 : φ e = φ (∑ j, b.repr e j • b j) := by rw [b.sum_repr]
  rw [h2, map_sum]
  simp [dotProduct, mul_comm]

/-- Cutting off a function with a critical zero at `p`: the cut-off function has small
derivative everywhere. -/
theorem lem_18_23_33_cutoff (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ) (p : E) (hp : σ p = 0)
    (hd : fderiv ℝ σ p = 0) :
    ∃ (r : ℝ) (s : E → ℝ), 0 < r ∧ ContDiff ℝ ∞ s ∧ (∀ x, ‖fderiv ℝ s x‖ ≤ 1 / 4) ∧
      (∀ x ∈ Metric.ball p r, s x = σ x) ∧ (∀ x, 2 * r ≤ ‖x - p‖ → s x = 0) := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχs : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
  have hχd : Differentiable ℝ (χ : E → ℝ) := hχs.differentiable (by simp)
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖fderiv ℝ (χ : E → ℝ) z‖ ≤ C :=
    (hχs.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hCne : 2 * C + 1 ≠ 0 := by positivity
  set ε : ℝ := 1 / (4 * (2 * C + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hcont : Continuous (fderiv ℝ σ) := hσ.continuous_fderiv (by simp)
  have hσd : Differentiable ℝ σ := hσ.differentiable (by simp)
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ > 0, ∀ x, dist x p < δ → ‖fderiv ℝ σ x‖ < ε := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hcont.continuousAt ε hεpos
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have := h hx
    rwa [hd, dist_zero_right] at this
  set r : ℝ := δ / 3 with hrdef
  have hr : 0 < r := by positivity
  have hball : ∀ x, ‖x - p‖ ≤ 2 * r → ‖fderiv ℝ σ x‖ ≤ ε := fun x hx =>
    (hδb x (by rw [dist_eq_norm]; linarith)).le
  have hσb : ∀ x, ‖x - p‖ ≤ 2 * r → |σ x| ≤ ε * ‖x - p‖ := by
    intro x hx
    have h := (convex_closedBall p (2 * r)).norm_image_sub_le_of_norm_fderiv_le (f := σ)
      (fun y _ => hσd y) (fun y hy => hball y (by simpa [dist_eq_norm] using hy))
      (Metric.mem_closedBall_self (by positivity))
      (show x ∈ Metric.closedBall p (2 * r) by simpa [dist_eq_norm] using hx)
    simpa [hp] using h
  let g : E → ℝ := fun x => χ (r⁻¹ • (x - p))
  let g' : E → (E →L[ℝ] ℝ) := fun x =>
    (fderiv ℝ (χ : E → ℝ) (r⁻¹ • (x - p))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)
  have hg : ∀ x, HasFDerivAt g (g' x) x := by
    intro x
    have h1 : HasFDerivAt (fun x : E => r⁻¹ • (x - p)) (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).sub_const p).const_smul r⁻¹
    exact HasFDerivAt.comp (g := (χ : E → ℝ)) x (hχd (r⁻¹ • (x - p))).hasFDerivAt h1
  have hs' : ∀ x, HasFDerivAt (fun x => g x * σ x) (g x • fderiv ℝ σ x + σ x • g' x) x :=
    fun x => (hg x).mul (hσd x).hasFDerivAt
  have hnu : ∀ x : E, ‖r⁻¹ • (x - p)‖ = r⁻¹ * ‖x - p‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  refine ⟨r, fun x => g x * σ x, hr, ?_, ?_, ?_, ?_⟩
  · exact (hχs.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)).mul hσ
  · intro x
    rw [(hs' x).fderiv]
    by_cases hx : ‖x - p‖ ≤ 2 * r
    · have hg1 : |g x| ≤ 1 := by
        rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
      have hg'1 : ‖g' x‖ ≤ C * r⁻¹ := by
        calc ‖g' x‖ ≤ ‖fderiv ℝ (χ : E → ℝ) (r⁻¹ • (x - p))‖ *
              ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ C * r⁻¹ := by
            gcongr
            · exact hC _
            · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
              exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) ContinuousLinearMap.norm_id_le
      have hσx : |σ x| ≤ ε * (2 * r) := (hσb x hx).trans (by gcongr)
      calc ‖g x • fderiv ℝ σ x + σ x • g' x‖
          ≤ ‖g x • fderiv ℝ σ x‖ + ‖σ x • g' x‖ := norm_add_le _ _
        _ = |g x| * ‖fderiv ℝ σ x‖ + |σ x| * ‖g' x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * ε + (ε * (2 * r)) * (C * r⁻¹) := by
            gcongr
            exact hball x hx
        _ = 1 / 4 := by
            rw [hε]; field_simp; ring
    · rw [not_le] at hx
      have hu : (2 : ℝ) < ‖r⁻¹ • (x - p)‖ := by
        rw [hnu, lt_inv_mul_iff₀ hr]; linarith
      have hg0 : g x = 0 :=
        χ.zero_of_le_dist (show (2 : ℝ) ≤ dist (r⁻¹ • (x - p)) 0 by
          rw [dist_zero_right]; exact hu.le)
      have hg'0 : fderiv ℝ (χ : E → ℝ) (r⁻¹ • (x - p)) = 0 := by
        have hev : (χ : E → ℝ) =ᶠ[𝓝 (r⁻¹ • (x - p))] fun _ => 0 := by
          have hopen : IsOpen {u : E | (2 : ℝ) < ‖u‖} := isOpen_lt continuous_const continuous_norm
          filter_upwards [hopen.mem_nhds hu] with u hu'
          exact χ.zero_of_le_dist (show (2 : ℝ) ≤ dist u 0 by
            rw [dist_zero_right]; exact (le_of_lt hu'))
        rw [hev.fderiv_eq]; simp
      have hz : g x • fderiv ℝ σ x + σ x • g' x = 0 := by
        simp only [g', hg0, hg'0]; simp
      rw [hz, norm_zero]; norm_num
  · intro x hx
    have hg1 : g x = 1 := by
      refine χ.one_of_mem_closedBall (show r⁻¹ • (x - p) ∈ Metric.closedBall (0 : E) 1 from ?_)
      rw [Metric.mem_closedBall, dist_zero_right, hnu, inv_mul_le_iff₀ hr, mul_one,
        ← dist_eq_norm]
      exact (Metric.mem_ball.1 hx).le
    simp [hg1]
  · intro x hx
    have hg0 : g x = 0 := by
      refine χ.zero_of_le_dist (show (2 : ℝ) ≤ dist (r⁻¹ • (x - p)) 0 from ?_)
      rw [dist_zero_right, hnu, le_inv_mul_iff₀ hr]; linarith
    simp [hg0]

/-- A map `x ↦ x - p + s x • e` with `‖Ds‖ ≤ 1/4` is a global diffeomorphism with controlled
derivative. -/
theorem lem_18_23_33_chart (p e : E) (he : ‖e‖ = 1) (s : E → ℝ) (hs : ContDiff ℝ ∞ s)
    (hs' : ∀ x, ‖fderiv ℝ s x‖ ≤ 1 / 4) :
    ∃ Φ : E ≃ₜ E, (∀ x, Φ x = x - p + s x • e) ∧ ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ x, (fderiv ℝ Φ x).det = inner ℝ (fderiv ℝ Φ x e) e) ∧
      (∀ x, 1 / 2 ≤ (fderiv ℝ Φ x).det) ∧ (∀ x, (fderiv ℝ Φ x).det ≤ 2) ∧
      (∀ x, ‖fderiv ℝ Φ x‖ ≤ 2) ∧ (∀ y, ‖fderiv ℝ Φ.symm y‖ ≤ 2) := by
  have hsd : Differentiable ℝ s := hs.differentiable (by simp)
  have hlip : ∀ x y, |s x - s y| ≤ 1 / 4 * ‖x - y‖ := fun x y => by
    simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := s) (fun z _ => hsd z)
      (fun z _ => hs' z) (Set.mem_univ y) (Set.mem_univ x)
  let Φ₀ : E → E := fun x => x - p + s x • e
  have hdiff : ∀ x y, Φ₀ x - Φ₀ y - (x - y) = (s x - s y) • e := by
    intro x y; simp only [Φ₀]; rw [sub_smul]; abel
  have hnt : Nontrivial E :=
    ⟨⟨e, 0, by intro h; rw [h, norm_zero] at he; exact zero_ne_one he⟩⟩
  have h4 : (((1 / 4 : ℝ≥0)) : ℝ) = 1 / 4 := by norm_num
  have happ : ApproximatesLinearOn Φ₀ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      Set.univ (1 / 4 : ℝ≥0) := by
    intro x _ y _
    show ‖Φ₀ x - Φ₀ y - (x - y)‖ ≤ ((1 / 4 : ℝ≥0) : ℝ) * ‖x - y‖
    rw [hdiff, norm_smul, he, mul_one, h4]
    exact hlip x y
  have hc : Subsingleton E ∨ (1 / 4 : ℝ≥0) <
      ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
    right
    have h1 : (((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := rfl
    rw [h1, ContinuousLinearMap.nnnorm_id, inv_one, ← NNReal.coe_lt_coe, h4]
    norm_num
  let Φ : E ≃ₜ E := happ.toHomeomorph Φ₀ hc
  have hΦ : ∀ x, Φ x = Φ₀ x := fun x => rfl
  have hfun : (Φ : E → E) = Φ₀ := rfl
  let A : E → (E →L[ℝ] E) := fun x =>
    ContinuousLinearMap.id ℝ E + (fderiv ℝ s x).smulRight e
  have hA : ∀ x, HasFDerivAt Φ (A x) x := fun x => by
    rw [hfun]
    exact ((hasFDerivAt_id x).sub_const p).add ((hsd x).hasFDerivAt.smul_const e)
  have hdet : ∀ x, (A x).det = 1 + fderiv ℝ s x e := fun x => lem_18_23_33_det _ _
  have habs : ∀ x, |fderiv ℝ s x e| ≤ 1 / 4 := fun x => by
    calc |fderiv ℝ s x e| = ‖fderiv ℝ s x e‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ s x‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 / 4 := by rw [he, mul_one]; exact hs' x
  have hsmooth : ContDiff ℝ ∞ Φ := by
    rw [hfun]
    exact (contDiff_id.sub contDiff_const).add (hs.smul contDiff_const)
  have hanti : ∀ x y, ‖x - y‖ ≤ 4 / 3 * ‖Φ x - Φ y‖ := by
    intro x y
    have h0 : x - y = (Φ₀ x - Φ₀ y) - (s x - s y) • e := by rw [← hdiff]; abel
    have h1 : ‖x - y‖ ≤ ‖Φ₀ x - Φ₀ y‖ + ‖(s x - s y) • e‖ := by
      calc ‖x - y‖ = ‖(Φ₀ x - Φ₀ y) - (s x - s y) • e‖ := by rw [← h0]
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, he, mul_one, Real.norm_eq_abs] at h1
    have h2 := hlip x y
    rw [hΦ, hΦ]; linarith
  have hne : ∀ x, (A x).det ≠ 0 := fun x => by
    rw [hdet]; have := abs_le.1 (habs x); linarith
  refine ⟨Φ, hΦ, hsmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Φ.contDiff_symm
      (f₀' := fun a => (A a).toContinuousLinearEquivOfDetNeZero (hne a))
      (fun a => by
        rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact hA a) hsmooth
  · intro x
    rw [(hA x).fderiv, hdet]
    simp [A, inner_add_left, inner_smul_left, he]
  · intro x
    rw [(hA x).fderiv, hdet]; have := abs_le.1 (habs x); linarith
  · intro x
    rw [(hA x).fderiv, hdet]; have := abs_le.1 (habs x); linarith
  · intro x
    rw [(hA x).fderiv]
    calc ‖A x‖ ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖(fderiv ℝ s x).smulRight e‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 4 := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · rw [ContinuousLinearMap.norm_smulRight_apply, he, mul_one]; exact hs' x
      _ ≤ 2 := by norm_num
  · intro y
    have h := norm_fderiv_le_of_lip' ℝ (f := Φ.symm) (x₀ := y) (C := 4 / 3) (by norm_num)
      (Eventually.of_forall fun z => by
        simpa using hanti (Φ.symm z) (Φ.symm y))
    linarith

/-- `[lem:R-chart]` Straightening the boundary along the normal. If `ρ` is smooth, `ρ p = 0` and
`dρ(p) ≠ 0`, there are a unit vector `e` (the normalised gradient of `ρ` at `p`), `c₀ = |∇ρ(p)|`,
a radius `r > 0` and a global `C^∞` diffeomorphism `Φ` of `E` with `Φ p = 0`, moving points only
along `e`, with `⟨Φ x, e⟩ = ρ x / c₀` on `B(p, r)`, with `det DΦ ∈ [1/2, 2]`, `‖DΦ‖ ≤ 2`,
`‖DΦ⁻¹‖ ≤ 2` everywhere, and equal to `x ↦ x - p` far away. On `B(p, r)` it is the map
`Ψ(x) - p`, `Ψ(x) = x + (ρ(x)/c₀ - ⟨x - p, e⟩) e`, of the plan. -/
theorem lem_18_23_33 (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (p : E) (hp : ρ p = 0)
    (hd : fderiv ℝ ρ p ≠ 0) :
    ∃ (e : E) (c₀ r : ℝ) (Φ : E ≃ₜ E), IsNormalChart ρ p e c₀ r Φ := by
  obtain ⟨G, hG⟩ : ∃ G : E, G = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ρ p) := ⟨_, rfl⟩
  have hGne : G ≠ 0 := by
    intro h
    apply hd
    rw [h] at hG
    have := congrArg (InnerProductSpace.toDual ℝ E) hG
    simpa using this.symm
  have hGv : ∀ v, fderiv ℝ ρ p v = inner ℝ G v := fun v => by
    rw [hG]; exact (InnerProductSpace.toDual_symm_apply).symm
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = ‖G‖ := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [hc₀def]; exact norm_pos_iff.2 hGne
  obtain ⟨e, hedef⟩ : ∃ e : E, e = c₀⁻¹ • G := ⟨_, rfl⟩
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, Real.norm_of_nonneg hc₀.le, ← hc₀def]
    exact inv_mul_cancel₀ hc₀.ne'
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  let σ : E → ℝ := fun x => ρ x / c₀ - inner ℝ (x - p) e
  have hσ : ContDiff ℝ ∞ σ :=
    (hρ.div_const c₀).sub ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
  have hσp : σ p = 0 := by simp [σ, hp]
  have hσd : fderiv ℝ σ p = 0 := by
    have hρd : HasFDerivAt ρ (fderiv ℝ ρ p) p := (hρ.differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (fun x : E => inner ℝ (x - p) e) (innerSL ℝ e) p := by
      have h := ((innerSL ℝ e).hasFDerivAt (x := p)).sub_const (innerSL ℝ e p)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      simp [inner_sub_left, real_inner_comm]
    have h3 : HasFDerivAt (fun x => ρ x / c₀) (c₀⁻¹ • fderiv ℝ ρ p) p := by
      simpa [div_eq_inv_mul] using hρd.const_mul c₀⁻¹
    have h1 : HasFDerivAt σ (c₀⁻¹ • fderiv ℝ ρ p - innerSL ℝ e) p := h3.sub h2
    rw [h1.fderiv]
    ext v
    simp [hGv, hedef]
  obtain ⟨r, s, hr, hs, hs', hsin, hsout⟩ := lem_18_23_33_cutoff σ hσ p hσp hσd
  obtain ⟨Φ, hΦ, h1, h2, h3, h4, h5, h6, h7⟩ := lem_18_23_33_chart p e he s hs hs'
  have hin : ∀ x, inner ℝ (Φ x) e = inner ℝ (x - p) e + s x := by
    intro x
    rw [hΦ, inner_add_left, inner_smul_left, hee]; simp
  refine ⟨e, c₀, r, Φ, ⟨he, hc₀, hr, h1, h2, ?_, ?_, ?_, h3, h4, h5, h6, h7, ⟨2 * r, ?_⟩⟩⟩
  · have hsp : s p = 0 := by rw [hsin p (Metric.mem_ball_self hr), hσp]
    rw [hΦ, hsp]; simp
  · intro x
    rw [hin, hΦ]; simp
  · intro x hx
    rw [hin, hsin x hx]; simp [σ]
  · intro x hx
    rw [hΦ, hsout x hx]; simp

end CConvexGromov.Paper
