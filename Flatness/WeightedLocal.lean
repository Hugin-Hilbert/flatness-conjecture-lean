import Flatness.WeightedFactor
import CConvexGromov.Foundations.API.Dbar
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Two local facts for cutoff constructions. A continuous function with
finite energy vanishes at a point of nonintegrability. Conversely a
smooth cutoff around an isolated such point has finite derivative energy. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Metric CConvexGromov
open scoped Topology ContDiff ENNReal
namespace Flatness.Weighted
variable {n : ℕ} {x : Cn n} {ε : ℝ} {φ : Cn n → EReal}

lemma forced_value {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hfail : ∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ z)) = ⊤)
    {v : Cn n → ℂ} (hv : ContinuousAt v x)
    (he : (∫⁻ z in Ω, ENNReal.ofReal (‖v z‖^2 * (1+‖z‖^2)^(-ε:ℝ)) *
      EReal.exp (-φ z)) < ⊤) : v x = 0 := by
  by_contra hne
  let w : Cn n → ℝ := fun z => ‖v z‖ ^ 2 * (1+‖z‖^2)^(-ε:ℝ)
  have hw : ContinuousAt w x := (hv.norm.pow 2).mul
    (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun z : Cn n =>
      Or.inl (by positivity : (0:ℝ) < 1 + ‖z‖^2).ne').continuousAt)
  have hpos : 0 < w x := mul_pos (pow_pos (norm_pos_iff.mpr hne) _) (by positivity)
  let b := w x / 2
  have hb : 0 < b := half_pos hpos
  obtain ⟨V,hsub,hvo,hxv⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (show {z | b ≤ w z} ∈ 𝓝 x from hw.eventually (le_mem_nhds (half_lt_self hpos)))
      (hΩ.mem_nhds hx))
  have hV := hvo.mem_nhds hxv
  have hmeas : ∀ᵐ z ∂volume.restrict V, b ≤ w z :=
    ae_restrict_of_forall_mem hvo.measurableSet (fun _ hz => (hsub hz).1)
  have hl : ENNReal.ofReal b * (∫⁻ z in V, EReal.exp (-φ z)) < ⊤ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lt_of_le_of_lt ?_ ((lintegral_mono_set (show V ⊆ Ω from hsub.trans inter_subset_right)).trans_lt he)
    refine lintegral_mono_ae ?_
    filter_upwards [hmeas] with z hz
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hz) zero_le
  rw [hfail _ hV, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb).ne'] at hl
  exact lt_irrefl _ hl

lemma compact_finite {K : Set (Cn n)} (hK : IsCompact K)
    {f : Cn n → ENNReal} (h : ∀ y ∈ K, ∃ U ∈ 𝓝 y, (∫⁻ z in U, f z) < ⊤) :
    (∫⁻ z in K, f z) < ⊤ := by
  classical
  choose V hv hi using h
  obtain ⟨t,ht⟩ := hK.elim_nhds_subcover' V hv
  refine (lintegral_mono_set ht).trans_lt ?_
  clear ht
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hi a a.property,ih⟩)

lemma compact_multiplier {K : Set (Cn n)} (hK : IsCompact K)
    {f : Cn n → ENNReal} (hf : (∫⁻ z in K, f z) < ⊤)
    {g : Cn n → ℝ} (hg : Continuous g) (h0 : ∀ z ∉ K, g z = 0) :
    (∫⁻ z, ENNReal.ofReal (g z) * f z) < ⊤ := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hl : (∫⁻ z, ENNReal.ofReal (g z) * f z) ≤
      ∫⁻ z, K.indicator (fun y => ENNReal.ofReal B * f y) z := by
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB z hz))) zero_le
    · simp [indicator_of_notMem hz,h0 z hz]
  rw [lintegral_indicator hK.measurableSet,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hl
  exact hl.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

lemma dbar_constant_near {χ : Cn n → ℂ} {y : Cn n} {c : ℂ}
    (h : ∀ᶠ z in 𝓝 y, χ z = c) (j : Fin n) : dbarPartial j χ y = 0 := by
  have hdf : fderiv ℝ χ y = 0 := ((hasFDerivAt_const c y).congr_of_eventuallyEq h).fderiv
  simp [dbarPartial,hdf]

lemma exists_cutoff (hoff : ∀ᶠ y in 𝓝 x, y ≠ x → ∃ V ∈ 𝓝 y,
    (∫⁻ z in V, EReal.exp (-φ z)) < ⊤) {R : ℝ} (hR : 0 < R) (ε : ℝ) :
    ∃ χ : Cn n → ℂ, ContDiff ℝ 1 χ ∧ χ x = 1 ∧ (∀ z, R ≤ ‖z-x‖ → χ z = 0) ∧
      (∫⁻ z, ENNReal.ofReal (∑ j : Fin n, ‖dbarPartial j χ z‖ ^ 2) *
        EReal.exp (-adjusted ε φ z)) < ⊤ := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (show _ ∈ 𝓝 x from hoff) (ball_mem_nhds x hR))
  let k : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let χ : Cn n → ℂ := fun y => k y
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp (k.contDiff (n := ⊤))
  have hχ1 : ∀ y ∈ ball x (r/2), χ y = 1 := by
    intro y hy
    simp only [χ,k.one_of_mem_closedBall (ball_subset_closedBall hy),Complex.ofReal_one]
  have hχ0 : ∀ y ∉ ball x r, χ y = 0 := by
    intro y hy
    have hk : k y = 0 := by
      by_contra h
      have hmem : y ∈ Function.support k := h
      rw [k.support_eq] at hmem
      exact hy hmem
    simp [χ,hk]
  refine ⟨χ,hχ.of_le (by simp),hχ1 _ (mem_ball_self (half_pos hr)),?_,?_⟩
  · intro y hy
    exact hχ0 y fun hh => hy.not_gt
      (mem_ball_iff_norm.mp (hsub (ball_subset_closedBall hh)).2)
  let K := closedBall x r \ ball x (r/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hfinite : (∫⁻ y in K, EReal.exp (-φ y)) < ⊤ := by
    apply compact_finite hK
    intro y hy
    exact (hsub hy.1).1 (fun he => hy.2 (he.symm ▸ mem_ball_self (half_pos hr)))
  let g := fun z => (∑ j : Fin n, ‖dbarPartial j χ z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (2-ε)
  have hg : Continuous g := (continuous_finsetSum _ fun j _ =>
    ((contDiff_dbarPartial hχ (by simp : (∞:ℕ∞ω) + 1 ≤ (∞:ℕ∞ω)) j).continuous.norm.pow 2)).mul
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun z =>
      Or.inl (by positivity : (0:ℝ) < 1 + ‖z‖^2).ne')
  have h0 : ∀ z ∉ K, g z = 0 := by
    intro z hz
    have hh : ∀ j, dbarPartial j χ z = 0 := by
      by_cases ha : z ∈ closedBall x r
      · have hb : z ∈ ball x (r/2) := Classical.byContradiction fun hb => hz ⟨ha,hb⟩
        exact dbar_constant_near (Eventually.mono (isOpen_ball.mem_nhds hb) hχ1)
      · refine dbar_constant_near (c := 0) ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds ha] with y hy
        exact hχ0 y (fun hy' => hy (ball_subset_closedBall hy'))
    simp [g,hh]
  have heq (z : Cn n) :
      ENNReal.ofReal (∑ j : Fin n, ‖dbarPartial j χ z‖ ^ 2) * EReal.exp (-adjusted ε φ z) =
        ENNReal.ofReal (g z) * EReal.exp (-φ z) := by
    unfold g
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      exp_neg_adjusted, mul_assoc]
  simp_rw [heq]
  exact compact_multiplier hK hfinite hg h0

end Flatness.Weighted
