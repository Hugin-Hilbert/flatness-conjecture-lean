import Flatness.Slice

/-! Passage from the local disc estimate to the exact maximum rule.
No strictly positive lower bound on the limiting mixture is required. -/
noncomputable section
open Filter Real MeasureTheory
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {ψ u v : Weight n}

theorem SliceEstimate.approximate (disc : SliceEstimate n)
    (hψ : LogForm ψ) (hu : LogForm u) (hv : LogForm v)
    (h : ClosedTest x (fun z => ψ z + max (u z) (v z)))
    {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ q ∈ Set.Icc (0:ℝ) 1,
      ClosedTest x (triple ψ u v a (a*(q-(N:ℝ)⁻¹)) (a*(1-q-(N:ℝ)⁻¹))) := by
  have hm : Measurable (fun z => ψ z + max (u z) (v z)) :=
    hψ.measurable.add (hu.measurable.sup hv.measurable)
  have hpass : passes x (fun z => a*(ψ z + max (u z) (v z))) := by
    have ht := (closedTest_iff hm).mp h a ha ha'
    unfold passes density
    simpa only [mul_assoc] using ht
  obtain ⟨k,H,G,hcont,hk,hG,hnear⟩ := disc.coefficient hψ hu hv hN ha ha' hpass
  let b := ‖H x‖ / 2
  have hb : 0 < b := half_pos (norm_pos_iff.mpr hk)
  have hlow : ∀ᶠ z in 𝓝 x, b < ‖H z‖ := hcont.norm.eventually
    (lt_mem_nhds (show b < ‖H x‖ by unfold b; linarith [norm_pos_iff.mpr hk]))
  obtain ⟨A,hA⟩ := hu.upper x
  obtain ⟨B,hB⟩ := hv.upper x
  let M := max A B
  let D := b^2 * exp (-loss N k.val a M)
  have hD : 0 < D := by unfold D; positivity
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let q := (k.val:ℝ) / N
  have hq : q ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
  refine ⟨q,⟨by unfold q; positivity,hq⟩,test_of_majorant (hG.smul D⁻¹) ?_⟩
  filter_upwards [hnear,hA,hB,hlow.filter_mono inf_le_left] with y hy ha₁ hb₁ hc
  have hle := (coefficient_bound (k := k.val) (p := ψ y) (show 0 < N by omega)
    ha (ha₁.trans (le_max_left A B)) (hb₁.trans (le_max_right A B)) hb hc.le).trans hy
  have hpos := mul_pos hD (exp_pos (-2 * triple ψ u v a (a*(q-(N:ℝ)⁻¹))
    (a*(1-q-(N:ℝ)⁻¹)) y))
  have hg : 0 < G y := ENNReal.ofReal_pos.mp
    ((ENNReal.ofReal_pos.mpr hpos).trans_le hle)
  exact (le_inv_mul_iff₀ hD).mpr ((ENNReal.ofReal_le_ofReal_iff hg.le).mp hle)

theorem split_of_disc (disc : SliceEstimate n) (tab : BallTables n) : TwoWeightSplit n := by
  intro x ψ u v hψ hu hv h
  let e (i : ℕ) := ((i+2 : ℕ):ℝ)⁻¹
  have he (i : ℕ) : 0 < e i := by unfold e; positivity
  have he' (i : ℕ) : e i < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < i+2 by omega))
  choose q hq ht using fun i : ℕ => disc.approximate hψ hu hv h
    (N := i+2) (by omega) (sub_pos.mpr (he' i)) (sub_lt_self _ (he i))
  obtain ⟨a,ha,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hq
  have he0 : Tendsto (e ∘ φ) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      ((tendsto_add_atTop_nat 2).comp hφ.tendsto_atTop)
  have h1 : Tendsto (fun i => 1 - e (φ i)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,sub_zero] using he0.const_sub 1
  have h₂ : Tendsto (fun i => (1-e (φ i)) * (q (φ i)-e (φ i))) atTop (𝓝 a) := by
    simpa only [Function.comp_def,sub_zero,one_mul] using h1.mul (hl.sub he0)
  have h₃ : Tendsto (fun i => (1-e (φ i)) * (1-q (φ i)-e (φ i))) atTop (𝓝 (1-a)) := by
    simpa only [Function.comp_def,sub_zero,one_mul] using h1.mul ((hl.const_sub 1).sub he0)
  have hlimit := triple_limit (x := x) tab hψ hu hv h1 h₂ h₃
    (Eventually.of_forall fun i => ht (φ i))
  refine ⟨a,ha.1,ha.2,?_⟩
  unfold triple at hlimit
  simpa only [one_mul] using hlimit
end Flatness.Local
