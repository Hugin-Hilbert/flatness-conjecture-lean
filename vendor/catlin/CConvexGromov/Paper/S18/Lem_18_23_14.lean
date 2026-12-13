import CConvexGromov.Standard.Mkh.Twist
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- Near a zero `p` of a `C¹` function `ρ` with `dρ(p) ≠ 0`, every point `x` with `ρ(x) < 0` small
is at distance at most `C |ρ(x)|` from the zero set of `ρ`. -/
lemma exists_zero_near_of_fderiv_ne {n : ℕ} {ρ : Cn n → ℝ} {p : Cn n}
    (hρ : ContDiff ℝ 1 ρ) (hd : fderiv ℝ ρ p ≠ 0) :
    ∃ δ ε C : ℝ, 0 < δ ∧ 0 < ε ∧ 0 ≤ C ∧ ∀ x ∈ Metric.ball p δ, -ε < ρ x → ρ x < 0 →
      ∃ p' : Cn n, ρ p' = 0 ∧ dist x p' ≤ C * |ρ x| := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, fderiv ℝ ρ p v₀ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hd (ContinuousLinearMap.ext fun w => by simpa using hcon w)
  set v : Cn n := (fderiv ℝ ρ p v₀)⁻¹ • v₀ with hv
  have hℓv : fderiv ℝ ρ p v = 1 := by
    rw [hv, map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]
  have hvne : v ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hℓv
    exact zero_ne_one hℓv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hvne
  have hstrict : HasStrictFDerivAt ρ (fderiv ℝ ρ p) p :=
    hρ.contDiffAt.hasStrictFDerivAt one_ne_zero
  have hc : 0 < 1 / (2 * ‖v‖) := by positivity
  have hev := hstrict.isLittleO.def hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, δ / (4 * ‖v‖), 2 * ‖v‖, by positivity, by positivity, by positivity, ?_⟩
  intro x hx hlo hneg
  have hxp : dist x p < δ / 2 := hx
  set s₁ : ℝ := -2 * ρ x with hs₁
  have hs₁pos : 0 < s₁ := by rw [hs₁]; linarith
  have hs₁small : s₁ * ‖v‖ < δ / 2 := by
    have h1 : -ρ x < δ / (4 * ‖v‖) := by linarith
    have h2 : -ρ x * (4 * ‖v‖) < δ := (lt_div_iff₀ (by positivity)).1 h1
    rw [hs₁]; nlinarith
  have hyp : dist (x + s₁ • v) p < δ := by
    calc dist (x + s₁ • v) p ≤ dist (x + s₁ • v) x + dist x p := dist_triangle _ _ _
      _ = s₁ * ‖v‖ + dist x p := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs₁pos.le]
      _ < δ := by linarith
  have hpair : dist ((x + s₁ • v, x) : Cn n × Cn n) (p, p) < δ := by
    rw [Prod.dist_eq]
    exact max_lt hyp (by linarith)
  have hineq := hball hpair
  simp only [add_sub_cancel_left, map_smul, hℓv, smul_eq_mul, mul_one, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs₁pos] at hineq
  have hineq' : |ρ (x + s₁ • v) - ρ x - s₁| ≤ s₁ / 2 := by
    refine hineq.trans_eq ?_
    field_simp
  have hge : 0 ≤ ρ (x + s₁ • v) := by
    have := (abs_le.1 hineq').1
    rw [hs₁] at this ⊢
    linarith
  have hcont : ContinuousOn (fun s : ℝ => ρ (x + s • v)) (Set.Icc 0 s₁) :=
    (hρ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun s : ℝ => ρ (x + s • v)) 0) ((fun s : ℝ => ρ (x + s • v)) s₁) := by
    refine ⟨?_, hge⟩
    simp only [zero_smul, add_zero]
    exact hneg.le
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hs₁pos.le hcont hmem
  refine ⟨x + s • v, hs0, ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.1,
    abs_of_neg hneg]
  calc s * ‖v‖ ≤ s₁ * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 hvpos.le
    _ = 2 * ‖v‖ * -ρ x := by rw [hs₁]; ring

/-- `[lem:R-collar]` Collars of the boundary of a bounded open set with a global defining function
`ρ`: sublevel sets `{ρ ≤ -L}` are compact; the closed collars `{x ∈ closure U : ρ ≥ -L}` are compact
and shrink to the boundary; integrals over the collars `{-L < ρ < 0}` tend to `0`; and near the
boundary the distance to the boundary is at most a multiple of `|ρ|`. -/
theorem lem_18_23_14 {n : ℕ} (U : Set (Cn n)) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (ρ : Cn n → ℝ) (hρ : IsDefiningFunction U ρ) :
    (∀ L : ℝ, 0 < L → IsCompact {x : Cn n | ρ x ≤ -L}) ∧
    (∀ L : ℝ, IsCompact {x : Cn n | x ∈ closure U ∧ -L ≤ ρ x}) ∧
    (∀ N : Set (Cn n), IsOpen N → frontier U ⊆ N →
      ∃ L : ℝ, 0 < L ∧ {x : Cn n | x ∈ closure U ∧ -L ≤ ρ x} ⊆ N) ∧
    (∀ h : Cn n → ℝ, IntegrableOn h U volume →
      Tendsto (fun L : ℝ => ∫ x in collar ρ L, |h x|) (𝓝[>] 0) (𝓝 0)) ∧
    (∃ L₀ C₀ : ℝ, 0 < L₀ ∧ 0 ≤ C₀ ∧
      ∀ x ∈ collar ρ L₀, ∃ p ∈ frontier U, dist x p ≤ C₀ * |ρ x|) := by
  have hcont : Continuous ρ := hρ.smooth.continuous
  have hclU : IsCompact (closure U) := hb.isCompact_closure
  have hshrink : ∀ N : Set (Cn n), IsOpen N → frontier U ⊆ N →
      ∃ L : ℝ, 0 < L ∧ {x : Cn n | x ∈ closure U ∧ -L ≤ ρ x} ⊆ N := by
    intro N hN hfr
    have hK : IsCompact (closure U ∩ Nᶜ) := hclU.inter_right hN.isClosed_compl
    rcases (closure U ∩ Nᶜ).eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      by_contra hxN
      have : x ∈ closure U ∩ Nᶜ := ⟨hx.1, hxN⟩
      rw [hemp] at this
      exact this
    · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
      have hx₀U : x₀ ∈ U := by
        by_contra hnot
        have : x₀ ∈ frontier U := by
          rw [frontier, hU.interior_eq]
          exact ⟨hx₀.1, hnot⟩
        exact hx₀.2 (hfr this)
      have hneg : ρ x₀ < 0 := (hρ.mem_iff x₀).1 hx₀U
      refine ⟨-ρ x₀ / 2, by linarith, fun x hx => ?_⟩
      by_contra hxN
      have hle : ρ x ≤ ρ x₀ := hmax ⟨hx.1, hxN⟩
      have := hx.2
      linarith
  refine ⟨?_, ?_, hshrink, ?_, ?_⟩
  · intro L hL
    exact hclU.of_isClosed_subset (isClosed_le hcont continuous_const)
      (fun x hx => subset_closure ((hρ.mem_iff x).2 (by
        have : ρ x ≤ -L := hx
        linarith)))
  · intro L
    exact hclU.inter_right (isClosed_le continuous_const hcont)
  · intro h hh
    have hcollar_meas : ∀ L : ℝ, MeasurableSet (collar ρ L) := fun L =>
      ((isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)).measurableSet
    have hsub : ∀ L : ℝ, collar ρ L ⊆ U := fun L x hx => (hρ.mem_iff x).2 hx.2
    have hrew : ∀ L : ℝ, (∫ x in collar ρ L, |h x|) =
        ∫ x in U, (collar ρ L).indicator (fun x => |h x|) x := by
      intro L
      rw [setIntegral_indicator (hcollar_meas L), Set.inter_eq_right.2 (hsub L)]
    simp only [hrew]
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict U) (l := 𝓝[>] (0 : ℝ))
      (F := fun L x => (collar ρ L).indicator (fun x => |h x|) x) (f := fun _ => 0)
      (fun x => ‖h x‖) ?_ ?_ hh.norm ?_
    · simpa using hlim
    · exact Eventually.of_forall fun L =>
        (hh.abs.aestronglyMeasurable).indicator (hcollar_meas L)
    · refine Eventually.of_forall fun L => Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ collar ρ L
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      have hneg : ρ x < 0 := (hρ.mem_iff x).1 hx
      refine tendsto_const_nhds.congr' ?_
      have hmem : Set.Ioo (0 : ℝ) (-ρ x) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith)
      filter_upwards [hmem] with L hL
      have hx : x ∉ collar ρ L := fun hc => by
        have := hc.1
        linarith [hL.2]
      simp [Set.indicator_of_notMem hx]
  · have hfrc : IsCompact (frontier U) :=
      hclU.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hρ1 : ContDiff ℝ 1 ρ := hρ.smooth.of_le (by norm_num)
    have hP := hfrc.induction_on
      (p := fun s : Set (Cn n) => ∃ N : Set (Cn n), IsOpen N ∧ s ⊆ N ∧ ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
        ∀ x ∈ N, -ε < ρ x → ρ x < 0 → ∃ p' ∈ frontier U, dist x p' ≤ C * |ρ x|)
      ⟨∅, isOpen_empty, subset_rfl, 1, 0, one_pos, le_rfl, fun x hx => hx.elim⟩
      (fun s t hst ⟨N, hN, htN, rest⟩ => ⟨N, hN, hst.trans htN, rest⟩)
      (fun s t ⟨N₁, hN₁, hs₁, ε₁, C₁, hε₁, hC₁, h₁⟩ ⟨N₂, hN₂, hs₂, ε₂, C₂, hε₂, hC₂, h₂⟩ => by
        refine ⟨N₁ ∪ N₂, hN₁.union hN₂, Set.union_subset_union hs₁ hs₂, min ε₁ ε₂, max C₁ C₂,
          lt_min hε₁ hε₂, hC₁.trans (le_max_left _ _), ?_⟩
        intro x hx hlo hneg
        rcases hx with hx | hx
        · obtain ⟨p', hp', hd⟩ := h₁ x hx (lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hlo) hneg
          exact ⟨p', hp', hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
        · obtain ⟨p', hp', hd⟩ := h₂ x hx (lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hlo) hneg
          exact ⟨p', hp', hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩)
      (fun p hp => by
        obtain ⟨δ, ε, C, hδ, hε, hC, hloc⟩ := exists_zero_near_of_fderiv_ne hρ1 (hρ.fderiv_ne p hp)
        refine ⟨Metric.ball p δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ),
          Metric.ball p δ, Metric.isOpen_ball, subset_rfl, ε, C, hε, hC, ?_⟩
        intro x hx hlo hneg
        obtain ⟨p', hp', hd⟩ := hloc x hx hlo hneg
        exact ⟨p', (hρ.frontier_iff p').2 hp', hd⟩)
    obtain ⟨N, hN, hfrN, ε, C, hε, hC, hloc⟩ := hP
    obtain ⟨L₂, hL₂, hsub⟩ := hshrink N hN hfrN
    refine ⟨min ε L₂, C, lt_min hε hL₂, hC, fun x hx => ?_⟩
    have hxU : x ∈ U := (hρ.mem_iff x).2 hx.2
    have hxN : x ∈ N := hsub ⟨subset_closure hxU, by
      have := hx.1
      linarith [min_le_right ε L₂]⟩
    exact hloc x hxN (by
      have := hx.1
      linarith [min_le_left ε L₂]) hx.2

end CConvexGromov.Paper
