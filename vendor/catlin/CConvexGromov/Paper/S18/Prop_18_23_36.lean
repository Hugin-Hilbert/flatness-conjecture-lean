-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import Mathlib.Algebra.Order.Chebyshev
import CConvexGromov.Standard.Mkh.PartEChart
import CConvexGromov.Standard.Mkh.WeakLeibniz
import CConvexGromov.Standard.Mkh.PartETransfer
import CConvexGromov.Paper.S18.Lem_18_23_14
import CConvexGromov.Paper.S18.Thm_18_23_30
import CConvexGromov.Paper.S18.Lem_18_23_33
import CConvexGromov.Paper.S18.Lem_18_23_34
import CConvexGromov.Paper.S18.Lem_18_23_35

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology Set
open scoped ContDiff

/-- The collar is open. -/
private theorem isOpen_collar {n : ℕ} (ρ : Cn n → ℝ) (hρ : Continuous ρ) (L : ℝ) :
    IsOpen (collar ρ L) :=
  (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)

/-- Local form of the decay: near each boundary point, in one chart. Uses the chart (33), the
transfer lemmas (34, 35) and the flat theorem (30). -/
private theorem local_decay {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (ρ : Cn n → ℝ) (hρ : IsDefiningFunction U ρ)
    (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1)) (g : L2Form n q)
    (hu : SupportedIn U u) (hf : IsDbar U u f) (hg : IsDbarStar U u g)
    (p : Cn n) (hp : p ∈ frontier U) :
    ∃ V : Set (Cn n), IsOpen V ∧ p ∈ V ∧ ∀ K : MultiIdx n q,
      Tendsto (fun L : ℝ => L⁻¹ ^ 2 * ∫ x in collar ρ L ∩ V, ‖dPhiContract ρ u K x‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  have hp0 : ρ p = 0 := (hρ.frontier_iff p).1 hp
  obtain ⟨e, c₀, r, Φ, hΦ⟩ := lem_18_23_33 ρ hρ.smooth p hp0 (hρ.fderiv_ne p hp)
  have hc₀ := hΦ.c_pos
  set W : Set (Cn n) := Φ '' Metric.ball p r with hWdef
  have hWo : IsOpen W := Φ.isOpenMap _ Metric.isOpen_ball
  have h0W : (0 : Cn n) ∈ W := ⟨p, Metric.mem_ball_self hΦ.r_pos, hΦ.map_p⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hWo 0 h0W
  let bump : ContDiffBump (0 : Cn n) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set ζ : Cn n → ℝ := fun y => bump y with hζdef
  have hζs : ContDiff ℝ ∞ ζ := bump.contDiff
  have hζc : HasCompactSupport ζ := bump.hasCompactSupport
  have hζW : tsupport ζ ⊆ W := by
    have : tsupport ζ = Metric.closedBall 0 (ε / 2) := bump.tsupport_eq
    rw [this]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hεW
  have hζ1 : ∀ y ∈ Metric.ball (0 : Cn n) (ε / 4), ζ y = 1 := fun y hy =>
    bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hdiff : ∀ x, HasFDerivAt Φ (fderiv ℝ Φ x) x := fun x =>
    (hΦ.smooth.differentiable (by simp) x).hasFDerivAt
  refine ⟨Φ ⁻¹' Metric.ball 0 (ε / 4) ∩ Metric.ball p r,
    (Metric.isOpen_ball.preimage Φ.continuous).inter Metric.isOpen_ball,
    ⟨by simp [hΦ.map_p, hε], Metric.mem_ball_self hΦ.r_pos⟩, fun K => ?_⟩
  set V : Set (Cn n) := Φ ⁻¹' Metric.ball 0 (ε / 4) ∩ Metric.ball p r with hVdef
  have hVo : IsOpen V := (Metric.isOpen_ball.preimage Φ.continuous).inter Metric.isOpen_ball
  set N : Cn n → ℂ := contrC ρ (frm u) K with hNdef
  have hNeq : ∀ x, dPhiContract ρ u K x = N x := fun x => rfl
  set NN : Cn n → ℂ := chartN Φ ζ N with hNNdef
  obtain ⟨hNN, hN1, m, G₀, G, w, hG₀, hG, hw, hα⟩ :=
    lem_18_23_34 U hU ρ hρ p e c₀ r Φ hΦ u g hu hg ζ hζs hζc hζW K
  obtain ⟨hBs, ⟨MB, hB1, hB2⟩, hBsym, hBe⟩ := hΦ.chartB_props
  obtain ⟨M, hβ⟩ := lem_18_23_35 U hU ρ hρ p e c₀ r Φ hΦ u f g hu hf hg ζ hζs hζc hζW K
  have hN0 : ∀ᵐ y, y ∉ tsupport ζ → NN y = 0 := Filter.Eventually.of_forall fun y hy => by
    simp [hNNdef, chartN, image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨g', -, -, hlim⟩ := thm_18_23_30 e hΦ.norm_e W hWo (chartB Φ) hBs MB hB1 hB2 hBsym
    (1 / 8) (by norm_num) (fun y _ ξ => hBe y ξ) NN hNN (tsupport ζ) hζc hζW hN0 hN1
    m G₀ G w hG₀ hG hw hα M hβ
  have hNNint : Integrable (fun y => ‖NN y‖ ^ 2) volume :=
    MemLp.integrable_norm_pow (p := 2) (by exact_mod_cast hNN) (by norm_num)
  -- comparison of the collar integral with the slab integral
  have key : ∀ L : ℝ, 0 < L →
      ∫ x in collar ρ L ∩ V, ‖dPhiContract ρ u K x‖ ^ 2 ≤
        2 * ∫ y in slab e (L / c₀), ‖NN y‖ ^ 2 := by
    intro L hL
    set s : Set (Cn n) := collar ρ L ∩ V with hsdef
    have hsm : MeasurableSet s :=
      ((isOpen_collar ρ hρ.smooth.continuous L).inter hVo).measurableSet
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume hsm
      (fun x _ => (hdiff x).hasFDerivWithinAt) Φ.injective.injOn (fun y => ‖NN y‖ ^ 2)
    have hint := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hsm
      (fun x _ => (hdiff x).hasFDerivWithinAt) Φ.injective.injOn (fun y => ‖NN y‖ ^ 2)).1
      hNNint.integrableOn
    have hsub : Φ '' s ⊆ slab e (L / c₀) := by
      rintro _ ⟨x, ⟨⟨hx1, hx2⟩, -, hxr⟩, rfl⟩
      simp only [slab, mem_setOf_eq]
      rw [hΦ.normal x hxr]
      constructor
      · have h := div_lt_div_of_pos_right hx1 hc₀
        rwa [neg_div] at h
      · exact div_neg_of_neg_of_pos hx2 hc₀
    have hpt : ∀ x ∈ s, ‖dPhiContract ρ u K x‖ ^ 2 ≤
        2 * (|(fderiv ℝ Φ x).det| • ‖NN (Φ x)‖ ^ 2) := by
      rintro x ⟨-, hxε, -⟩
      have hd1 := hΦ.det_lb x
      have hd2 := hΦ.det_ub x
      have hdpos : 0 < (fderiv ℝ Φ x).det := by linarith
      have hval : NN (Φ x) = (((fderiv ℝ Φ x).det)⁻¹ : ℝ) * N x := by
        simp only [hNNdef, chartN, chartJ, Homeomorph.symm_apply_apply, hζ1 (Φ x) hxε, one_mul]
      rw [hval, hNeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hdpos,
        smul_eq_mul, mul_pow]
      have h1 : (fderiv ℝ Φ x).det * (((fderiv ℝ Φ x).det)⁻¹ ^ 2 * ‖N x‖ ^ 2) =
          ((fderiv ℝ Φ x).det)⁻¹ * ‖N x‖ ^ 2 := by
        field_simp
      rw [h1]
      have h2 : (1 / 2 : ℝ) ≤ ((fderiv ℝ Φ x).det)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hdpos hd2
      nlinarith [sq_nonneg ‖N x‖]
    calc ∫ x in s, ‖dPhiContract ρ u K x‖ ^ 2
        ≤ ∫ x in s, 2 * (|(fderiv ℝ Φ x).det| • ‖NN (Φ x)‖ ^ 2) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
            (hint.const_mul 2) ?_
          exact (ae_restrict_iff' hsm).2 (Filter.Eventually.of_forall hpt)
      _ = 2 * ∫ y in Φ '' s, ‖NN y‖ ^ 2 := by rw [integral_const_mul, hcv]
      _ ≤ 2 * ∫ y in slab e (L / c₀), ‖NN y‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact setIntegral_mono_set hNNint.integrableOn
            (Filter.Eventually.of_forall fun x => by positivity) hsub.eventuallyLE
  -- the limit
  have hdiv : Tendsto (fun L : ℝ => L / c₀) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun L : ℝ => L / c₀) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.div_const c₀).tendsto (0 : ℝ)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with L hL
      exact div_pos hL hc₀
  have hlim2 := (hlim.comp hdiv).const_mul (2 / c₀ ^ 2)
  rw [mul_zero] at hlim2
  refine squeeze_zero' ?_ ?_ hlim2
  · filter_upwards [self_mem_nhdsWithin] with L hL
    exact mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)
  · filter_upwards [self_mem_nhdsWithin] with L hL
    have hL' : (0 : ℝ) < L := hL
    have := key L hL'
    simp only [Function.comp_apply]
    have e1 : 2 / c₀ ^ 2 * ((L / c₀)⁻¹ ^ 2 * ∫ y in slab e (L / c₀), ‖NN y‖ ^ 2) =
        L⁻¹ ^ 2 * (2 * ∫ y in slab e (L / c₀), ‖NN y‖ ^ 2) := by
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left this (by positivity)

/-- `|∂ρ ⌟ u|²` is integrable on a bounded set. -/
private theorem integrableOn_contr_sq {n q : ℕ} (S : Set (Cn n)) (hS : Bornology.IsBounded S)
    (ρ : Cn n → ℝ) (hρ : ContDiff ℝ ∞ ρ) (u : L2Form n (q + 1)) (K : MultiIdx n q) :
    IntegrableOn (fun x => ‖dPhiContract ρ u K x‖ ^ 2) S volume := by
  have hcl : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (Metric.isBounded_closure_iff.2 hS)
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have ha : ∀ j : Fin n, Continuous (dPartial j (fun y => (ρ y : ℂ))) := fun j =>
    (contDiff_dPartial (contDiff_ofReal hρ) h01 j).continuous
  have hbd : ∀ j : Fin n, ∃ M : ℝ, ∀ x ∈ closure S,
      ‖dPartial j (fun y => (ρ y : ℂ)) x‖ ≤ M :=
    fun j => hcl.exists_bound_of_continuousOn (ha j).continuousOn
  choose M hM using hbd
  set M0 : ℝ := ∑ j, |M j| with hM0
  have hMle : ∀ j, M j ≤ M0 := fun j => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |M j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))
  have hc : ∀ j : Fin n, MemLp (cext (frm u) j K) 2 volume := fun j =>
    memLp_cext (fun I => Lp.memLp _) j K
  have hci : ∀ j : Fin n, Integrable (fun x => ‖cext (frm u) j K x‖ ^ 2) volume := fun j =>
    (memLp_two_iff_integrable_sq_norm (hc j).aestronglyMeasurable).1 (hc j)
  refine IntegrableOn.mono_set ?_ subset_closure
  have hg : Integrable (fun x => (n : ℝ) *
      ∑ j : Fin n, M0 ^ 2 * ‖cext (frm u) j K x‖ ^ 2) volume :=
    (integrable_finsetSum _ fun j _ => (hci j).const_mul _).const_mul _
  refine Integrable.mono' hg.integrableOn ?_ ?_
  · have hm : AEStronglyMeasurable (fun x => dPhiContract ρ u K x) volume := by
      have : (fun x => dPhiContract ρ u K x) = fun x => ∑ j : Fin n,
          dPartial j (fun y => (ρ y : ℂ)) x * cext (frm u) j K x := rfl
      rw [this]
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (ha j).aestronglyMeasurable.mul (hc j).aestronglyMeasurable
    exact (hm.norm.pow 2).restrict
  · rw [ae_restrict_iff' isClosed_closure.measurableSet]
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖dPhiContract ρ u K x‖ ≤ ∑ j : Fin n, M0 * ‖cext (frm u) j K x‖ := by
      calc ‖dPhiContract ρ u K x‖
          = ‖∑ j : Fin n, dPartial j (fun y => (ρ y : ℂ)) x * cext (frm u) j K x‖ := rfl
        _ ≤ ∑ j : Fin n, ‖dPartial j (fun y => (ρ y : ℂ)) x * cext (frm u) j K x‖ :=
            norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((hM j x hx).trans (hMle j)) (norm_nonneg _)
    calc ‖dPhiContract ρ u K x‖ ^ 2
        ≤ (∑ j : Fin n, M0 * ‖cext (frm u) j K x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) *
            ∑ j : Fin n, (M0 * ‖cext (frm u) j K x‖) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (n : ℝ) * ∑ j : Fin n, M0 ^ 2 * ‖cext (frm u) j K x‖ ^ 2 := by
          simp [mul_pow]

/-- `[prop:R-normal-decay]` Decay of the normal component: for `u ∈ Dom ∂̄ ∩ Dom ∂̄*` on a bounded
open set with smooth boundary and global defining function `ρ`,
`L⁻² ∫_{C_L} |∂ρ ⌟ u|² → 0` as `L → 0`. This is the only place where `Dom ∂̄*` is used. -/
theorem prop_18_23_36 {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hs : HasSmoothBoundary U) (ρ : Cn n → ℝ) (hρ : IsDefiningFunction U ρ)
    (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1)) (g : L2Form n q)
    (hu : SupportedIn U u) (hf : IsDbar U u f) (hg : IsDbarStar U u g) :
    Tendsto (fun L : ℝ => L⁻¹ ^ 2 *
        ∫ x in collar ρ L, ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  choose! V hVo hpV hV using fun p (hp : p ∈ frontier U) =>
    local_decay U hU ρ hρ u f g hu hf hg p hp
  have hcomp : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      ((Metric.isBounded_closure_iff.2 hb).subset frontier_subset_closure)
  obtain ⟨t, htsub, htfin, hcover⟩ := hcomp.elim_finite_subcover_image
    (b := frontier U) (c := V) hVo (fun p hp => mem_biUnion hp (hpV p hp))
  obtain ⟨L₁, hL₁, hsub⟩ := (lem_18_23_14 U hU hb ρ hρ).2.2.1 (⋃ i ∈ t, V i)
    (isOpen_biUnion fun i hi => hVo i (htsub hi)) hcover
  set T : Finset (Cn n) := htfin.toFinset with hT
  have hcollarU : ∀ L, collar ρ L ⊆ U := fun L x hx => (hρ.mem_iff x).2 hx.2
  have hInt : ∀ (S : Set (Cn n)), S ⊆ U → ∀ K : MultiIdx n q,
      IntegrableOn (fun x => ‖dPhiContract ρ u K x‖ ^ 2) S volume := fun S hS K =>
    (integrableOn_contr_sq U hb ρ hρ.smooth u K).mono_set hS
  have hco : ∀ L, MeasurableSet (collar ρ L) := fun L =>
    (isOpen_collar ρ hρ.smooth.continuous L).measurableSet
  -- the bound by the finitely many local integrals
  have bound : ∀ L : ℝ, 0 < L → L ≤ L₁ →
      ∫ x in collar ρ L, ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2 ≤
        ∑ i ∈ T, ∑ K : MultiIdx n q, ∫ x in collar ρ L ∩ V i, ‖dPhiContract ρ u K x‖ ^ 2 := by
    intro L hL hLL
    have hpt : ∀ x, (collar ρ L).indicator
          (fun x => ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) x ≤
        ∑ i ∈ T, ∑ K : MultiIdx n q,
          (collar ρ L ∩ V i).indicator (fun x => ‖dPhiContract ρ u K x‖ ^ 2) x := by
      intro x
      by_cases hx : x ∈ collar ρ L
      · rw [indicator_of_mem hx]
        have hxmem : x ∈ {x : Cn n | x ∈ closure U ∧ -L₁ ≤ ρ x} :=
          ⟨subset_closure (hcollarU L hx), by linarith [hx.1]⟩
        have hxN : x ∈ ⋃ i ∈ t, V i := hsub hxmem
        obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.1 hxN
        have hiT : i ∈ T := by simpa [hT] using hit
        calc ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2
            = ∑ K : MultiIdx n q,
                (collar ρ L ∩ V i).indicator (fun x => ‖dPhiContract ρ u K x‖ ^ 2) x := by
              refine Finset.sum_congr rfl fun K _ => ?_
              have hxm : x ∈ collar ρ L ∩ V i := ⟨hx, hxi⟩
              rw [indicator_of_mem hxm]
          _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ K : MultiIdx n q,
                (collar ρ L ∩ V i).indicator (fun x => ‖dPhiContract ρ u K x‖ ^ 2) x)
              (fun i _ => Finset.sum_nonneg fun K _ => indicator_nonneg
                (fun x _ => by positivity) x) hiT
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun K _ =>
          indicator_nonneg (fun x _ => by positivity) x
    have hmeas : ∀ i ∈ T, MeasurableSet (collar ρ L ∩ V i) := fun i hi =>
      (hco L).inter (hVo i (htsub (by simpa [hT] using hi))).measurableSet
    have hI : ∀ i ∈ T, ∀ K : MultiIdx n q, Integrable
        ((collar ρ L ∩ V i).indicator (fun x => ‖dPhiContract ρ u K x‖ ^ 2)) volume :=
      fun i hi K => (integrable_indicator_iff (hmeas i hi)).2
        (hInt _ (inter_subset_left.trans (hcollarU L)) K)
    rw [← integral_indicator (hco L)]
    calc ∫ x, (collar ρ L).indicator
            (fun x => ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) x
        ≤ ∫ x, ∑ i ∈ T, ∑ K : MultiIdx n q,
            (collar ρ L ∩ V i).indicator (fun x => ‖dPhiContract ρ u K x‖ ^ 2) x := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
            indicator_nonneg (fun x _ => Finset.sum_nonneg fun K _ => by positivity) x) ?_
            (Filter.Eventually.of_forall hpt)
          exact integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun K _ => hI i hi K
      _ = ∑ i ∈ T, ∑ K : MultiIdx n q,
            ∫ x in collar ρ L ∩ V i, ‖dPhiContract ρ u K x‖ ^ 2 := by
          rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun K _ => hI i hi K]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [integral_finsetSum _ fun K _ => hI i hi K]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [integral_indicator (hmeas i hi)]
  have hlim : Tendsto (fun L : ℝ => ∑ i ∈ T, ∑ K : MultiIdx n q,
      L⁻¹ ^ 2 * ∫ x in collar ρ L ∩ V i, ‖dPhiContract ρ u K x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun L : ℝ => ∑ i ∈ T, ∑ K : MultiIdx n q,
        L⁻¹ ^ 2 * ∫ x in collar ρ L ∩ V i, ‖dPhiContract ρ u K x‖ ^ 2) (𝓝[>] 0)
        (𝓝 (∑ i ∈ T, ∑ K : MultiIdx n q, (0 : ℝ))) :=
      tendsto_finset_sum _ fun i hi => tendsto_finset_sum _ fun K _ =>
        hV i (htsub (by simpa [hT] using hi)) K
    simpa using this
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with L hL
    exact mul_nonneg (by positivity)
      (integral_nonneg fun x => Finset.sum_nonneg fun K _ => by positivity)
  · filter_upwards [Ioc_mem_nhdsGT hL₁] with L hL
    have := bound L hL.1 hL.2
    calc L⁻¹ ^ 2 * ∫ x in collar ρ L, ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2
        ≤ L⁻¹ ^ 2 * ∑ i ∈ T, ∑ K : MultiIdx n q,
            ∫ x in collar ρ L ∩ V i, ‖dPhiContract ρ u K x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]

end CConvexGromov.Paper
