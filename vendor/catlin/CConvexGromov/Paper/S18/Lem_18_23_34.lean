-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.PartEChart
import CConvexGromov.Standard.Mkh.PartETransfer
import CConvexGromov.Standard.Mkh.PartAForms
import CConvexGromov.Standard.Mkh.WeakLeibniz
import CConvexGromov.Paper.S18.Lem_18_23_31

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- A bounded continuous function times an `L²` function is in `L²`. -/
theorem memLp_bdd_mul {n : ℕ} {b h : Cn n → ℂ} (hb : Continuous b) {C : ℝ}
    (hC : ∀ y, ‖b y‖ ≤ C) (hh : MemLp h 2 volume) : MemLp (fun y => b y * h y) 2 volume :=
  MemLp.of_le_mul (c := C) hh (hb.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))

/-- A continuous compactly supported function times an `L²` function is in `L²`. -/
theorem memLp_cs_mul {n : ℕ} {b h : Cn n → ℂ} (hb : Continuous b) (hbs : HasCompactSupport b)
    (hh : MemLp h 2 volume) : MemLp (fun y => b y * h y) 2 volume := by
  obtain ⟨C, hC⟩ := hb.bounded_above_of_compact_support hbs
  exact memLp_bdd_mul hb hC hh

/-- The derivative of a normal chart on the ball where `⟨Φ x, e⟩ = ρ x / c₀`:
`DΦ(x) v = v + (dρ(x) v / c₀ - ⟨e, v⟩) e`. -/
theorem IsNormalChart_fderiv_apply {n : ℕ} {ρ : Cn n → ℝ} (hρ : ContDiff ℝ ∞ ρ) {p e : Cn n}
    {c₀ r : ℝ} {Φ : Cn n ≃ₜ Cn n} (hΦ : IsNormalChart ρ p e c₀ r Φ) {x : Cn n}
    (hx : x ∈ Metric.ball p r) (v : Cn n) :
    fderiv ℝ Φ x v = v + (c₀⁻¹ * fderiv ℝ ρ x v - inner ℝ e v) • e := by
  have hev : (Φ : Cn n → Cn n) =ᶠ[𝓝 x]
      fun z => z - p + (c₀⁻¹ * ρ z - inner ℝ (z - p) e) • e := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    have h := hΦ.tang z
    rw [hΦ.normal z hz, div_eq_inv_mul] at h
    exact h
  have hin : HasFDerivAt (fun z : Cn n => inner ℝ (z - p) e) (innerSL ℝ e) x := by
    have h1 : (fun z : Cn n => inner ℝ (z - p) e) =
        fun z => innerSL ℝ e z - innerSL ℝ e p := by
      funext z
      rw [innerSL_apply_apply, innerSL_apply_apply, inner_sub_left, real_inner_comm e z,
        real_inner_comm e p]
    rw [h1]
    exact (innerSL ℝ e).hasFDerivAt.sub_const _
  have hρd : HasFDerivAt ρ (fderiv ℝ ρ x) x := (hρ.differentiable (by simp) x).hasFDerivAt
  have h2 := ((hasFDerivAt_id x).sub_const p).add (((hρd.const_mul c₀⁻¹).sub hin).smul_const e)
  have h3 := (hev.hasFDerivAt_iff.2 h2).fderiv
  rw [h3]
  simp [innerSL_apply_apply]

/-- `[lem:R-transfer-div]` Hypothesis `(α)` of `thm_18_23_30` in the chart. Let `Φ` be a normal
chart at `p` for the defining function `ρ` of `U`, let `u` be supported in `U` with `∂̄*u = g`
on `U`, `|K| = q`, `N_K = (∂ρ ⌟ u)_K`, and `ζ` a smooth cut-off with compact support in
`Φ(B(p, r))`. Then the transferred function `𝖭 = chartN Φ ζ N_K` is in `L²`, vanishes a.e. on
`{⟨y, e⟩ > 0}`, and satisfies
`∫ 𝖭 D_e θ = ∫ G₀ θ + ∑_i ∫ G_i D_{w_i} θ` for all `θ ∈ C_c^∞`, with `G₀, G_i ∈ L²` and
`w_i ⟂ e`. These are literally the hypotheses `hN`, `hN1`, `hG₀`, `hG`, `hw`, `hα` of
`thm_18_23_30` for `E = ℂⁿ`. -/
theorem lem_18_23_34 {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U) (ρ : Cn n → ℝ)
    (hρ : IsDefiningFunction U ρ) (p e : Cn n) (c₀ r : ℝ) (Φ : Cn n ≃ₜ Cn n)
    (hΦ : IsNormalChart ρ p e c₀ r Φ)
    (u : L2Form n (q + 1)) (g : L2Form n q) (hu : SupportedIn U u) (hg : IsDbarStar U u g)
    (ζ : Cn n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζW : tsupport ζ ⊆ Φ '' Metric.ball p r) (K : MultiIdx n q) :
    MemLp (chartN Φ ζ (contrC ρ (frm u) K)) 2 volume ∧
    (∀ᵐ y, 0 < inner ℝ y e → chartN Φ ζ (contrC ρ (frm u) K) y = 0) ∧
    ∃ (m : ℕ) (G₀ : Cn n → ℂ) (G : Fin m → Cn n → ℂ) (w : Fin m → Cn n),
      MemLp G₀ 2 volume ∧ (∀ i, MemLp (G i) 2 volume) ∧ (∀ i, inner ℝ (w i) e = 0) ∧
      ∀ θ : Cn n → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        ∫ y, chartN Φ ζ (contrC ρ (frm u) K) y * fderiv ℝ θ y e =
          (∫ y, G₀ y * θ y) + ∑ i, ∫ y, G i y * fderiv ℝ θ y (w i) := by
  classical
  have hc₀ := hΦ.c_pos
  have hc₀' : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc₀.ne'
  have hwθ := (lem_18_23_31 (n := n) (q := q)).2.2 U u g hU hu hg
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have ha : ∀ j : Fin n, Continuous (dPartial j (fun y => (ρ y : ℂ))) := fun j =>
    (contDiff_dPartial (contDiff_ofReal hρ.smooth) h01 j).continuous
  have hJc : Continuous fun y => (chartJ Φ y : ℂ) :=
    Complex.continuous_ofReal.comp hΦ.contDiff_chartJ.continuous
  have hJb : ∀ y, ‖(chartJ Φ y : ℂ)‖ ≤ 2 := fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hΦ.chartJ_pos y)]
    exact hΦ.chartJ_le y
  have huL : ∀ j : Fin n, MemLp (cext (frm u) j K) 2 volume := fun j =>
    memLp_cext (fun I => Lp.memLp _) j K
  have hTu : ∀ j : Fin n,
      MemLp (fun y => (chartJ Φ y : ℂ) * cext (frm u) j K (Φ.symm y)) 2 volume := fun j =>
    memLp_bdd_mul hJc hJb (hΦ.memLp_comp_symm (huL j))
  have hTg : MemLp (fun y => (chartJ Φ y : ℂ) * frm g K (Φ.symm y)) 2 volume :=
    memLp_bdd_mul hJc hJb (hΦ.memLp_comp_symm (Lp.memLp _))
  set Tu : Fin n → Cn n → ℂ :=
    fun j y => (chartJ Φ y : ℂ) * cext (frm u) j K (Φ.symm y) with hTudef
  set Tg : Cn n → ℂ := fun y => (chartJ Φ y : ℂ) * frm g K (Φ.symm y) with hTgdef
  set A : Fin n → Cn n → ℂ :=
    fun j y => dPartial j (fun y => (ρ y : ℂ)) (Φ.symm y) with hAdef
  set ζc : Cn n → ℂ := fun y => (ζ y : ℂ) with hζcdef
  set Dζ : Cn n → Cn n → ℂ := fun v y => ((fderiv ℝ ζ y v : ℝ) : ℂ) with hDζdef
  set P : Cn n → Cn n := fun v => v - inner ℝ v e • e with hPdef
  set e1 : Fin n → Cn n := fun j => EuclideanSpace.single j (1 : ℂ) with he1
  set eI : Fin n → Cn n := fun j => EuclideanSpace.single j Complex.I with heI
  have hAc : ∀ j : Fin n, Continuous (A j) := fun j => (ha j).comp Φ.symm.continuous
  have hζcc : Continuous ζc := Complex.continuous_ofReal.comp hζ.continuous
  have hDζc : ∀ v, Continuous (Dζ v) := fun v =>
    Complex.continuous_ofReal.comp ((hζ.continuous_fderiv (by simp)).clm_apply continuous_const)
  -- everything multiplied by `ζ` or a derivative of `ζ` has compact support
  have hζ0 : ∀ y, y ∉ tsupport ζ → ζc y = 0 := fun y hy => by
    simp [hζcdef, image_eq_zero_of_notMem_tsupport hy]
  have hDζ0 : ∀ v y, y ∉ tsupport ζ → Dζ v y = 0 := fun v y hy => by
    simp [hDζdef, fderiv_of_notMem_tsupport (𝕜 := ℝ) hy]
  have hcs_of : ∀ b : Cn n → ℂ, (∀ y, y ∉ tsupport ζ → b y = 0) → HasCompactSupport b :=
    fun b hb => hζc.mono' fun y hy => by_contra fun h => hy (hb y h)
  have hNNeq : ∀ y, chartN Φ ζ (contrC ρ (frm u) K) y =
      ∑ j : Fin n, ζc y * A j y * Tu j y := by
    intro y
    simp only [chartN, contrC, hTudef, hAdef, hζcdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  -- (1) the transferred function is in `L²`
  have hNN : MemLp (chartN Φ ζ (contrC ρ (frm u) K)) 2 volume := by
    have h : chartN Φ ζ (contrC ρ (frm u) K) =
        fun y => ∑ j : Fin n, (ζc y * A j y) * Tu j y := funext hNNeq
    rw [h]
    exact memLp_finset_sum _ fun j _ => memLp_cs_mul (hζcc.mul (hAc j))
      (hcs_of _ fun y hy => by simp [hζ0 y hy]) (hTu j)
  -- (2) it vanishes on the positive side
  have hvan : ∀ᵐ y, 0 < inner ℝ y e → chartN Φ ζ (contrC ρ (frm u) K) y = 0 := by
    have h1 : ∀ᵐ x, x ∉ U → ∀ I : MultiIdx n (q + 1), frm u I x = 0 := by
      have h2 : ∀ I : MultiIdx n (q + 1), ∀ᵐ x, x ∉ U → frm u I x = 0 := fun I => by
        have h := hu I
        rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet.compl] at h
        exact h
      filter_upwards [ae_all_iff.2 h2] with x hx hxU I using hx I hxU
    filter_upwards [hΦ.ae_comp_symm h1] with y hy hpos
    by_cases hyζ : y ∈ tsupport ζ
    · obtain ⟨x, hx, rfl⟩ := hζW hyζ
      have hρpos : 0 < ρ x := by
        rw [hΦ.normal x hx] at hpos
        exact (div_pos_iff_of_pos_right hc₀).1 hpos
      have hxU : x ∉ U := fun h => by
        have := (hρ.mem_iff x).1 h
        linarith
      rw [Homeomorph.symm_apply_apply] at hy
      rw [hNNeq]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : cext (frm u) j K x = 0 :=
        (isCoord_formCoeffExt j K).eq_zero_of_forall fun I => hy hxU I
      simp [hTudef, h0]
    · simp [chartN, image_eq_zero_of_notMem_tsupport hyζ]
  set S : Fin n → Cn n → ℂ := fun j y => (c₀ / 2 : ℂ) * Dζ (P (e1 j)) y -
    (c₀ * Complex.I / 2) * Dζ (P (eI j)) y + Dζ e y * A j y with hSdef
  have hSc : ∀ j, Continuous (S j) := fun j =>
    ((continuous_const.mul (hDζc _)).sub (continuous_const.mul (hDζc _))).add
      ((hDζc e).mul (hAc j))
  have hSs : ∀ j, HasCompactSupport (S j) := fun j => hcs_of _ fun y hy => by
    simp [hSdef, hDζ0 _ y hy]
  have hPe : ∀ v : Cn n, inner ℝ (P v) e = 0 := fun v => by
    simp only [hPdef]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hΦ.norm_e]
    simp
  refine ⟨hNN, hvan, n + n,
    fun y => (c₀ : ℂ) * (ζc y * Tg y) - ∑ j : Fin n, S j y * Tu j y,
    Fin.addCases (motive := fun _ => Cn n → ℂ) (fun j y => -(c₀ / 2 : ℂ) * ζc y * Tu j y)
      (fun j y => (c₀ * Complex.I / 2) * ζc y * Tu j y),
    Fin.addCases (motive := fun _ => Cn n) (fun j => P (e1 j)) (fun j => P (eI j)),
    ?_, ?_, ?_, ?_⟩
  · exact ((memLp_cs_mul hζcc (hcs_of _ hζ0) hTg).const_mul _).sub
      (memLp_finset_sum _ fun j _ => memLp_cs_mul (hSc j) (hSs j) (hTu j))
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.addCases_left]
      exact memLp_cs_mul (continuous_const.mul hζcc)
        (hcs_of _ fun y hy => by simp [hζ0 y hy]) (hTu j)
    · rw [Fin.addCases_right]
      exact memLp_cs_mul (continuous_const.mul hζcc)
        (hcs_of _ fun y hy => by simp [hζ0 y hy]) (hTu j)
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.addCases_left]; exact hPe _
    · rw [Fin.addCases_right]; exact hPe _
  -- (3) the identity
  intro θ hθ hθc
  set Dθ : Cn n → Cn n → ℂ := fun v y => fderiv ℝ θ y v with hDθdef
  have hDθc : ∀ v, Continuous (Dθ v) := fun v =>
    (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
  set θt : Cn n → ℂ := fun y => ζc y * θ y with hθtdef
  have hθts : ContDiff ℝ ∞ θt := (contDiff_ofReal hζ).mul hθ
  have hθtc : HasCompactSupport θt := hcs_of _ fun y hy => by simp [hθtdef, hζ0 y hy]
  have hθtsupp : tsupport θt ⊆ tsupport ζ :=
    closure_minimal (fun y hy => by_contra fun h => hy (by simp [hθtdef, hζ0 y h]))
      (isClosed_tsupport ζ)
  have hFv : ∀ v y, fderiv ℝ θt y v = ζc y * Dθ v y + θ y * Dζ v y := by
    intro v y
    have h1 : HasFDerivAt ζc (Complex.ofRealCLM.comp (fderiv ℝ ζ y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (hζ.differentiable (by simp) y).hasFDerivAt
    have h2 := h1.mul (hθ.differentiable (by simp) y).hasFDerivAt
    have h3 : fderiv ℝ θt y = ζc y • fderiv ℝ θ y + θ y • Complex.ofRealCLM.comp (fderiv ℝ ζ y) :=
      h2.fderiv
    rw [h3]
    simp [hDθdef, hDζdef]
  set ψ : Cn n → ℂ := fun x => θt (Φ x) with hψdef
  have hψ : IsTestFn (Set.univ : Set (Cn n)) ψ :=
    ⟨hθts.comp hΦ.smooth, hθtc.comp_homeomorph Φ, Set.subset_univ _⟩
  have hchain : ∀ x v, fderiv ℝ ψ x v = fderiv ℝ θt (Φ x) (fderiv ℝ Φ x v) := by
    intro x v
    have h := ((hθts.differentiable (by simp) (Φ x)).hasFDerivAt).comp x (hΦ.hasFDerivAt x)
    have h' : fderiv ℝ ψ x = (fderiv ℝ θt (Φ x)).comp (fderiv ℝ Φ x) := h.fderiv
    rw [h']
    rfl
  have hkey : ∀ x v, fderiv ℝ θt (Φ x) (fderiv ℝ Φ x v) =
      fderiv ℝ θt (Φ x) (P v) +
        ((fderiv ℝ ρ x v : ℝ) : ℂ) * (c₀⁻¹ : ℂ) * fderiv ℝ θt (Φ x) e := by
    intro x v
    by_cases hx : x ∈ Metric.ball p r
    · rw [IsNormalChart_fderiv_apply hρ.smooth hΦ hx v]
      simp only [hPdef, map_add, map_sub, map_smul, Complex.real_smul, real_inner_comm e v]
      push_cast
      ring
    · have hnot : Φ x ∉ tsupport θt := fun h => hx (by
        obtain ⟨z, hz, hzx⟩ := hζW (hθtsupp h)
        rwa [← Φ.injective hzx])
      have hz : fderiv ℝ θt (Φ x) = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot
      simp [hz]
  have haj : ∀ (j : Fin n) (x : Cn n), dPartial j (fun y => (ρ y : ℂ)) x =
      (1 / 2 : ℂ) * (((fderiv ℝ ρ x (e1 j) : ℝ) : ℂ) -
        Complex.I * ((fderiv ℝ ρ x (eI j) : ℝ) : ℂ)) := by
    intro j x
    unfold dPartial
    rw [fderiv_ofReal_comp]
    rfl
  set B : Fin n → Cn n → ℂ := fun j y =>
    (1 / 2 : ℂ) * (fderiv ℝ θt y (P (e1 j)) - Complex.I * fderiv ℝ θt y (P (eI j))) +
      (c₀⁻¹ : ℂ) * A j y * fderiv ℝ θt y e with hBdef
  have hd : ∀ (j : Fin n) (x : Cn n), dPartial j ψ x = B j (Φ x) := by
    intro j x
    have h : dPartial j ψ x =
        (1 / 2 : ℂ) * (fderiv ℝ ψ x (e1 j) - Complex.I * fderiv ℝ ψ x (eI j)) := rfl
    rw [h, hchain, hchain, hkey, hkey]
    simp only [hBdef, hAdef, Homeomorph.symm_apply_apply, haj j x]
    ring
  have hA' : ∫ y, θt y * Tg y = ∑ j : Fin n, ∫ y, B j y * Tu j y := by
    have h := hwθ K ψ hψ
    have hl : ∫ x, frm g K x * ψ x = ∫ y, θt y * Tg y :=
      (integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)).trans
        (hΦ.integral_pull θt (frm g K))
    have hr : ∀ j : Fin n, ∫ x, cext (frm u) j K x * dPartial j ψ x = ∫ y, B j y * Tu j y :=
      fun j => (integral_congr_ae (Filter.Eventually.of_forall fun x => by
        show cext (frm u) j K x * dPartial j ψ x = B j (Φ x) * cext (frm u) j K x
        rw [hd j x, mul_comm])).trans (hΦ.integral_pull (B j) (cext (frm u) j K))
    rw [hl] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => hr j
  -- integrability of the pieces
  have hInt : ∀ (j : Fin n) (b : Cn n → ℂ), Continuous b → HasCompactSupport b →
      Integrable (fun y => b y * Tu j y) volume := fun j b hb hbs =>
    (integrable_l2_mul_cs (hTu j) hb hbs).congr
      (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hIntg : Integrable (fun y => θt y * Tg y) volume :=
    (integrable_l2_mul_cs hTg hθts.continuous hθtc).congr
      (Filter.Eventually.of_forall fun y => mul_comm _ _)
  set b1 : Fin n → Cn n → ℂ := fun j y => ζc y * A j y * Dθ e y with hb1
  set b2 : Fin n → Cn n → ℂ := fun j y => S j y * θ y with hb2
  set b3 : Fin n → Cn n → ℂ := fun j y => -(c₀ / 2 : ℂ) * ζc y * Dθ (P (e1 j)) y with hb3
  set b4 : Fin n → Cn n → ℂ :=
    fun j y => (c₀ * Complex.I / 2) * ζc y * Dθ (P (eI j)) y with hb4
  have i1 : ∀ j, Integrable (fun y => b1 j y * Tu j y) volume := fun j =>
    hInt j _ ((hζcc.mul (hAc j)).mul (hDθc e)) (hcs_of _ fun y hy => by simp [hb1, hζ0 y hy])
  have i2 : ∀ j, Integrable (fun y => b2 j y * Tu j y) volume := fun j =>
    hInt j _ ((hSc j).mul hθ.continuous) (hcs_of _ fun y hy => by
      simp [hb2, hSdef, hDζ0 _ y hy])
  have i3 : ∀ j, Integrable (fun y => b3 j y * Tu j y) volume := fun j =>
    hInt j _ ((continuous_const.mul hζcc).mul (hDθc _))
      (hcs_of _ fun y hy => by simp [hb3, hζ0 y hy])
  have i4 : ∀ j, Integrable (fun y => b4 j y * Tu j y) volume := fun j =>
    hInt j _ ((continuous_const.mul hζcc).mul (hDθc _))
      (hcs_of _ fun y hy => by simp [hb4, hζ0 y hy])
  have hpt : ∀ (j : Fin n) (y : Cn n), (c₀ : ℂ) * (B j y * Tu j y) =
      b1 j y * Tu j y + b2 j y * Tu j y - b3 j y * Tu j y - b4 j y * Tu j y := by
    intro j y
    simp only [hBdef, hFv, hb1, hb2, hb3, hb4, hSdef]
    field_simp
    ring
  have hsum : (c₀ : ℂ) * ∫ y, θt y * Tg y =
      (∑ j : Fin n, ∫ y, b1 j y * Tu j y) + (∑ j : Fin n, ∫ y, b2 j y * Tu j y) -
        (∑ j : Fin n, ∫ y, b3 j y * Tu j y) - (∑ j : Fin n, ∫ y, b4 j y * Tu j y) := by
    rw [hA', Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have i12 : Integrable (fun y => b1 j y * Tu j y + b2 j y * Tu j y) volume :=
      (i1 j).add (i2 j)
    have i123 : Integrable (fun y => b1 j y * Tu j y + b2 j y * Tu j y - b3 j y * Tu j y)
        volume := i12.sub (i3 j)
    calc (c₀ : ℂ) * ∫ y, B j y * Tu j y = ∫ y, (c₀ : ℂ) * (B j y * Tu j y) :=
          (integral_const_mul _ _).symm
      _ = ∫ y, (b1 j y * Tu j y + b2 j y * Tu j y - b3 j y * Tu j y - b4 j y * Tu j y) :=
          integral_congr_ae (Filter.Eventually.of_forall fun y => hpt j y)
      _ = _ := by
          rw [integral_sub i123 (i4 j), integral_sub i12 (i3 j), integral_add (i1 j) (i2 j)]
  have T1 : ∫ y, chartN Φ ζ (contrC ρ (frm u) K) y * fderiv ℝ θ y e =
      ∑ j : Fin n, ∫ y, b1 j y * Tu j y := by
    rw [← integral_finsetSum _ fun j _ => i1 j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hNNeq y, Finset.sum_mul, hb1, hDθdef]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have T2 : ∫ y, ((c₀ : ℂ) * (ζc y * Tg y) - ∑ j : Fin n, S j y * Tu j y) * θ y =
      (c₀ : ℂ) * (∫ y, θt y * Tg y) - ∑ j : Fin n, ∫ y, b2 j y * Tu j y := by
    have hI2 : Integrable (fun y => ∑ j : Fin n, b2 j y * Tu j y) volume :=
      integrable_finsetSum _ fun j _ => i2 j
    calc ∫ y, ((c₀ : ℂ) * (ζc y * Tg y) - ∑ j : Fin n, S j y * Tu j y) * θ y
        = ∫ y, ((c₀ : ℂ) * (θt y * Tg y) - ∑ j : Fin n, b2 j y * Tu j y) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only [hθtdef, hb2, sub_mul, Finset.sum_mul]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = _ := by
          rw [integral_sub (hIntg.const_mul _) hI2, integral_const_mul,
            integral_finsetSum _ fun j _ => i2 j]
  have T3 : ∑ i : Fin (n + n), ∫ y,
        (Fin.addCases (motive := fun _ => Cn n → ℂ) (fun j y => -(c₀ / 2 : ℂ) * ζc y * Tu j y)
          (fun j y => (c₀ * Complex.I / 2) * ζc y * Tu j y) i) y *
        fderiv ℝ θ y (Fin.addCases (motive := fun _ => Cn n) (fun j => P (e1 j))
          (fun j => P (eI j)) i) =
      (∑ j : Fin n, ∫ y, b3 j y * Tu j y) + ∑ j : Fin n, ∫ y, b4 j y * Tu j y := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hb3, hDθdef]
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hb4, hDθdef]
      ring
  rw [T1, T2, T3, hsum]
  ring

end CConvexGromov.Paper
