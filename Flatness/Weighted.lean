import Flatness.WeightedLimit
import Catlin.Core.Domain

/-!
The weighted estimate with arbitrarily small loss on a pseudoconvex domain.

Adapted from amardeepsarkar/Catlin, revision a16484131ef24b85ad0f112e63dedbd46e4afaa6,
Apache-2.0 (vendor/catlin/Catlin/LICENSE), to allow an arbitrary positive exponent.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open MeasureTheory Catlin Catlin.Standard.DbarTheory.Hormander
open Catlin.Standard.DbarTheory.Hormander.LimitSolve

namespace Flatness.Weighted

/-- Solve the distributional equation for an arbitrary PSH weight and a
positive exponent at most one. The right-hand side uses the weight
`(1+‖z‖²)^(2-ε) * exp (-φ z)`, by `exp_neg_adjusted`. -/
theorem hormander {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {n p q : ℕ} {Ω : Set (Cn n)}
    (hΩ : CConvexGromov.IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    (hp : p ≤ n) (hq : q < n) {f : PQForm n p (q + 1)}
    (hf_l2 : MemWeightedL2Form Ω (adjusted ε φ) f) (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm Ω u ∧
      IsDistributionalDbar Ω u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z)) ≤
        ENNReal.ofReal ε⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-adjusted ε φ z) := by
  classical
  have hf_base : MemWeightedL2Form Ω φ f := by
    refine ⟨hf_l2.1,lt_of_le_of_lt ?_ hf_l2.2⟩
    exact lintegral_mono fun z => mul_le_mul_of_nonneg_left
      (EReal.exp_le_exp_iff.mpr (EReal.neg_le_neg_iff.mpr (adjusted_le he' φ z))) zero_le
  obtain ⟨hbot_open, hprop_open, hdisj, hunion, hpc_prop, hpsh_prop, hf_bot0⟩ :=
    PshRegularization.split_ereal_psh_components hΩ hφ
  let Ω_bot : Set (Cn n) := PshRegularization.botCompSet Ω φ
  let Ω_prop : Set (Cn n) := PshRegularization.properCompSet Ω φ
  have hprop_sub : Ω_prop ⊆ Ω := fun _ hz => hz.1
  have hbot_sub : Ω_bot ⊆ Ω := fun _ hz => hz.1
  have hf_prop_l2 : MemWeightedL2Form Ω_prop (adjusted ε φ) f :=
    ⟨hf_l2.1.mono_measure (Measure.restrict_mono hprop_sub le_rfl),
      (lintegral_mono' (Measure.restrict_mono hprop_sub le_rfl) le_rfl).trans_lt hf_l2.2⟩
  have hf_prop_dbar : IsDistributionalDbar Ω_prop f 0 :=
    isDistributionalDbar_mono hprop_sub hf_dbar
  obtain ⟨u_prop, hu_prop_loc, hu_prop_dbar, hu_prop_le⟩ :=
    solve_proper he hpc_prop hpsh_prop hp hq hf_prop_l2 hf_prop_dbar
  let u : PQForm n p q := fun z => if z ∈ Ω_prop then u_prop z else 0
  have hu_bot_zero : ∀ z ∈ Ω_bot, u z = 0 := fun z hz => by
    have hnot : z ∉ Ω_prop := Set.disjoint_left.mp hdisj hz
    simp [u, hnot]
  have hu_prop_eq : ∀ z ∈ Ω_prop, u z = u_prop z := fun z hz => by
    simp [u, hz]
  have hu_loc : MemEuclidL2LocForm Ω u := by
    refine ⟨?_, ?_⟩
    · rw [← hunion, aestronglyMeasurable_union_iff]
      constructor
      · refine aestronglyMeasurable_zero.congr ?_
        filter_upwards [ae_restrict_mem hbot_open.measurableSet] with z hz
        exact (hu_bot_zero z hz).symm
      · refine hu_prop_loc.1.congr ?_
        filter_upwards [ae_restrict_mem hprop_open.measurableSet] with z hz
        exact (hu_prop_eq z hz).symm
    · intro K hK_comp hK_sub
      have hK_prop_eq : K ∩ Ω_prop = K ∩ Ω_botᶜ := by
        ext z
        constructor
        · rintro ⟨hzK, hzP⟩
          exact ⟨hzK, fun hzB => Set.disjoint_left.mp hdisj hzB hzP⟩
        · rintro ⟨hzK, hzNB⟩
          have hzΩ : z ∈ Ω := hK_sub hzK
          rcases (hunion.symm ▸ hzΩ : z ∈ Ω_bot ∪ Ω_prop) with hzB | hzP
          · exact False.elim (hzNB hzB)
          · exact ⟨hzK, hzP⟩
      have hK_prop_comp : IsCompact (K ∩ Ω_prop) := by
        rw [hK_prop_eq]
        exact hK_comp.inter_right hbot_open.isClosed_compl
      have hint_prop : IntegrableOn (fun z => ‖u z‖ ^ 2) (K ∩ Ω_prop) volume := by
        refine (hu_prop_loc.2 (K ∩ Ω_prop) hK_prop_comp Set.inter_subset_right).congr ?_
        filter_upwards [ae_restrict_mem hK_prop_comp.isClosed.measurableSet] with z hz
        rw [hu_prop_eq z hz.2]
      have hint_bot : IntegrableOn (fun z => ‖u z‖ ^ 2) (K ∩ Ω_bot) volume := by
        refine (integrableOn_zero (μ := volume) (s := K ∩ Ω_bot) :
            IntegrableOn (fun _ => (0 : ℝ)) (K ∩ Ω_bot) volume).congr ?_
        filter_upwards [ae_restrict_mem (hK_comp.isClosed.measurableSet.inter hbot_open.measurableSet)]
          with z hz
        rw [hu_bot_zero z hz.2, norm_zero, sq, mul_zero]
      have hK_eq : K = (K ∩ Ω_prop) ∪ (K ∩ Ω_bot) := by
        ext z
        constructor
        · intro hzK
          rcases (hunion.symm ▸ hK_sub hzK : z ∈ Ω_bot ∪ Ω_prop) with hzB | hzP
          · exact Or.inr ⟨hzK, hzB⟩
          · exact Or.inl ⟨hzK, hzP⟩
        · rintro (⟨hzK, _⟩ | ⟨hzK, _⟩) <;> exact hzK
      rw [hK_eq]
      exact hint_prop.union hint_bot
  have hu_dbar : IsDistributionalDbar Ω u f := by
    intro I J ψ hψ
    let ψ_prop : Cn n → ℂ := fun z => if z ∈ Ω_prop then ψ z else 0
    have hψ_prop_ev : ∀ z ∈ Ω_prop, ψ_prop =ᶠ[𝓝 z] ψ := fun z hz => by
      filter_upwards [hprop_open.mem_nhds hz] with w hw
      dsimp only [ψ_prop]
      split_ifs with h
      · rfl
      · exact False.elim (h hw)
    have hψ_prop_cd : ContDiff ℝ ∞ ψ_prop := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hzP : z ∈ Ω_prop
      · exact hψ.1.contDiffAt.congr_of_eventuallyEq (hψ_prop_ev z hzP)
      · by_cases hzB : z ∈ Ω_bot
        · have hev : ψ_prop =ᶠ[𝓝 z] 0 := by
            filter_upwards [hbot_open.mem_nhds hzB] with w hw
            have hnot : w ∉ Ω_prop := Set.disjoint_left.mp hdisj hw
            simp [ψ_prop, hnot]
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hz_not_Ω : z ∉ Ω := by
            intro hzΩ
            rcases (hunion.symm ▸ hzΩ : z ∈ Ω_bot ∪ Ω_prop) with hB | hP
            · exact hzB hB
            · exact hzP hP
          have hz_not_ts : z ∉ tsupport ψ := fun h => hz_not_Ω (hψ.2.2 h)
          have hψ0 : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz_not_ts
          have hev : ψ_prop =ᶠ[𝓝 z] 0 := by
            filter_upwards [hψ0] with w hw
            change (if w ∈ Ω_prop then ψ w else 0) = 0
            split_ifs <;> simp [hw]
          exact contDiffAt_const.congr_of_eventuallyEq hev
    have hK_ts : IsCompact (tsupport ψ ∩ Ω_botᶜ) :=
      hψ.2.1.inter_right hbot_open.isClosed_compl
    have hsupp_sub : Function.support ψ_prop ⊆ tsupport ψ ∩ Ω_botᶜ := by
      intro z hz
      rw [Function.mem_support] at hz
      by_cases hzP : z ∈ Ω_prop
      · have hψnz : ψ z ≠ 0 := by simpa [ψ_prop, hzP] using hz
        exact ⟨subset_tsupport ψ hψnz, fun hzB => Set.disjoint_left.mp hdisj hzB hzP⟩
      · exact False.elim (hz (by simp [ψ_prop, hzP]))
    have hψ_prop_cs : HasCompactSupport ψ_prop :=
      HasCompactSupport.of_support_subset_isCompact hK_ts hsupp_sub
    have hψ_prop_ts_sub : tsupport ψ_prop ⊆ Ω_prop := by
      have hts_sub : tsupport ψ_prop ⊆ tsupport ψ ∩ Ω_botᶜ :=
        closure_minimal hsupp_sub ((isClosed_tsupport ψ).inter hbot_open.isClosed_compl)
      intro z hz
      obtain ⟨hz_ts, hzNB⟩ := hts_sub hz
      rcases (hunion.symm ▸ hψ.2.2 hz_ts : z ∈ Ω_bot ∪ Ω_prop) with hzB | hzP
      · exact False.elim (hzNB hzB)
      · exact hzP
    have hψ_prop_test : CConvexGromov.IsTestFn Ω_prop ψ_prop :=
      ⟨hψ_prop_cd, hψ_prop_cs, hψ_prop_ts_sub⟩
    have hΩ_union_swap : Ω = Ω_prop ∪ Ω_bot := by rw [← hunion, Set.union_comm]
    have hLHS : (∫ z in Ω, PQForm.coeff f I J z * ψ z) =
        ∫ z in Ω_prop, PQForm.coeff f I J z * ψ_prop z := by
      rw [hΩ_union_swap]
      have heq1 : (∫ z in Ω_prop ∪ Ω_bot, PQForm.coeff f I J z * ψ z) =
          ∫ z in Ω_prop, PQForm.coeff f I J z * ψ z := by
        refine integral_union_eq_left_of_ae ?_
        filter_upwards [hf_bot0 hf_base] with z hz
        simp [PQForm.coeff, hz]
      rw [heq1]
      refine setIntegral_congr_fun hprop_open.measurableSet fun z hz => ?_
      simp [ψ_prop, hz]
    have hRHS : ∀ k : {i // i ∈ J.1},
        (∫ z in Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
          ∫ z in Ω_prop, PQForm.coeff u_prop I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ_prop z := by
      intro k
      rw [hΩ_union_swap]
      have heq1 : (∫ z in Ω_prop ∪ Ω_bot,
            PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
          ∫ z in Ω_prop, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
        refine integral_union_eq_left_of_ae ?_
        filter_upwards [ae_restrict_mem hbot_open.measurableSet] with z hz
        simp [PQForm.coeff, hu_bot_zero z hz]
      rw [heq1]
      refine setIntegral_congr_fun hprop_open.measurableSet fun z hz => ?_
      have hdz_eq : dzbar k.1 ψ_prop z = dzbar k.1 ψ z := by
        rw [dzbar_eq_dbarPartial, dzbar_eq_dbarPartial,
          CConvexGromov.dbarPartial_eq, CConvexGromov.dbarPartial_eq]
        dsimp only
        rw [(hψ_prop_ev z hz).fderiv_eq]
      have hu_c : PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z =
          PQForm.coeff u_prop I (MultiIdx.erase J k.1 k.2) z :=
        congrArg (fun v => FormFiber.coeff v I (MultiIdx.erase J k.1 k.2)) (hu_prop_eq z hz)
      rw [hu_c, hdz_eq]
    rw [hLHS]
    simp_rw [hRHS]
    exact hu_prop_dbar I J ψ_prop hψ_prop_test
  refine ⟨u, hu_loc, hu_dbar, ?_⟩
  rw [← hunion, lintegral_union hprop_open.measurableSet hdisj,
    lintegral_union hprop_open.measurableSet hdisj, mul_add]
  have hbot_le : (∫⁻ z in Ω_bot,
      ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z)) ≤
      ENNReal.ofReal ε⁻¹ * ∫⁻ z in Ω_bot, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-adjusted ε φ z) := by
    have hbot_zero : (∫⁻ z in Ω_bot,
        ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z)) = 0 := by
      have h_ae : (fun z =>
          ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z))
          =ᵐ[volume.restrict Ω_bot] 0 := by
        filter_upwards [ae_restrict_mem hbot_open.measurableSet] with z hz
        simp [hu_bot_zero z hz]
      calc (∫⁻ z in Ω_bot,
            ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z))
          = ∫⁻ _ in Ω_bot, (0 : ℝ≥0∞) := lintegral_congr_ae h_ae
        _ = 0 := lintegral_zero
    rw [hbot_zero]
    exact zero_le
  have hprop_le : (∫⁻ z in Ω_prop,
      ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z)) ≤
      ENNReal.ofReal ε⁻¹ * ∫⁻ z in Ω_prop, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-adjusted ε φ z) := by
    refine (le_of_eq ?_).trans hu_prop_le
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hprop_open.measurableSet] with z hz
    rw [hu_prop_eq z hz]
  exact add_le_add hbot_le hprop_le

/-- The Hörmander estimate with both radial factors written explicitly. -/
theorem hormander_estimate {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    {n p q : ℕ} {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    (hp : p ≤ n) (hq : q < n) {f : PQForm n p (q + 1)}
    (hm : AEStronglyMeasurable f (volume.restrict Ω))
    (hf : (∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (2 - ε)) *
      EReal.exp (-φ z)) < ⊤)
    (hd : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm Ω u ∧ IsDistributionalDbar Ω u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε)) * EReal.exp (-φ z)) ≤
        ENNReal.ofReal ε⁻¹ * ∫⁻ z in Ω,
          ENNReal.ofReal (‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (2 - ε)) * EReal.exp (-φ z) := by
  have h :
      (∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (2 - ε)) * EReal.exp (-φ z)) =
      ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-adjusted ε φ z) := by
    refine lintegral_congr fun z => ?_
    rw [exp_neg_adjusted, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  rw [h] at hf ⊢
  exact hormander he he' hΩ hφ hp hq ⟨hm,hf⟩ hd

/-- The scalar version needed for a compactly supported cutoff. -/
theorem hormander_scalar {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)} (hΩ : IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    {f : PQForm n 0 1}
    (hf_l2 : MemWeightedL2Form Ω (adjusted ε φ) f)
    (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ θ : Cn n → ℂ,
      AEStronglyMeasurable θ (volume.restrict Ω) ∧
      (∀ K : Set (Cn n), IsCompact K → K ⊆ Ω → IntegrableOn (fun z => ‖θ z‖ ^ 2) K volume) ∧
      (∀ (j : Fin n) (ψ : Cn n → ℂ), CConvexGromov.IsTestFn Ω ψ →
        (∫ z in Ω, PQForm.coeff f default ⟨{j}, Finset.card_singleton j⟩ z * ψ z) =
          -∫ z in Ω, θ z * dzbar j ψ z) ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z)) ≤
        ENNReal.ofReal ε⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-adjusted ε φ z) := by
  obtain ⟨u, hu_loc, hu_dbar, hle⟩ := hormander he he' hΩ hφ (Nat.zero_le n) hn hf_l2 hf_dbar
  let θ : Cn n → ℂ := PQForm.coeff u default default
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · have hproj : Continuous (fun v : FormFiber n 0 0 => FormFiber.coeff v default default) :=
      PiLp.continuous_apply 2 (fun _ => ℂ) (default, default)
    exact hproj.comp_aestronglyMeasurable hu_loc.1
  · intro K hK_comp hK_sub
    have hnorm : (fun z => ‖θ z‖ ^ 2) = fun z => ‖u z‖ ^ 2 := by
      ext z
      rw [norm_zero_zero_form_apply u z]
    rw [hnorm]
    exact hu_loc.2 K hK_comp hK_sub
  · intro j ψ hψ
    let J : MultiIdx n 1 := ⟨{j}, Finset.card_singleton j⟩
    have hd := hu_dbar default J ψ hψ
    have hkos : koszulSign 0 = 1 := by simp [koszulSign]
    have hJ : J.1.attach = {⟨j, Finset.mem_singleton_self j⟩} := by
      ext ⟨x, hx⟩
      simp [J] at hx ⊢
      exact hx
    have hws : wedgeSign J.1 j = 1 := by
      have hempty : ({x ∈ ({j} : Finset (Fin n)) | x < j} : Finset (Fin n)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (by simp)
      simp [wedgeSign, CConvexGromov.wedgeSign, J, hempty]
    have herase : MultiIdx.erase J j (Finset.mem_singleton_self j) = default :=
      Subsingleton.elim _ _
    rw [hd, hkos, one_mul, hJ, Finset.sum_singleton, hws, one_mul, herase]
  · refine le_trans (le_of_eq ?_) hle
    congr 1
    ext z
    rw [norm_zero_zero_form_apply u z]

end Flatness.Weighted
