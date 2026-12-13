import Flatness.WeightedSmooth
import Catlin.Standard.DbarTheory.Hormander.LimitSolve

/-!
The free-exponent solution for proper singular weights. Strictly positive radial
factors on every compact exhaustion set give the needed uniform local bounds.

Adapted from amardeepsarkar/Catlin, revision a16484131ef24b85ad0f112e63dedbd46e4afaa6,
Apache-2.0 (vendor/catlin/Catlin/LICENSE), to allow an arbitrary positive exponent.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open MeasureTheory Catlin Catlin.Standard.DbarTheory.Hormander
open Catlin.Standard.DbarTheory.Hormander.LimitSolve

namespace Flatness.Weighted

theorem solve_proper {ε : ℝ} (he : 0 < ε) {n p q : ℕ} {Ω : Set (Cn n)}
    (hΩ : CConvexGromov.IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsProperERealPshOn Ω φ)
    (hp : p ≤ n) (hq : q < n) {f : PQForm n p (q + 1)}
    (hf_l2 : MemWeightedL2Form Ω (adjusted ε φ) f) (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm Ω u ∧
      IsDistributionalDbar Ω u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z)) ≤
        ENNReal.ofReal ε⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-adjusted ε φ z) := by
  classical
  let _ := hp
  let _ := hq
  have hΩ_open : IsOpen Ω := hΩ.1
  have hφ_er : Standard.Psh.IsERealPshOn Ω φ := hφ.isERealPshOn
  let I_f_enn : ℝ≥0∞ := ENNReal.ofReal ε⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-adjusted ε φ z)
  have hIf_ne_top : I_f_enn ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_l2.2.ne
  let I_f : ℝ := I_f_enn.toReal
  have hIf_eq : ENNReal.ofReal I_f = I_f_enn := ENNReal.ofReal_toReal hIf_ne_top
  have hIf_nonneg : 0 ≤ I_f := ENNReal.toReal_nonneg
  obtain ⟨U, hU_bdd, hU_sub, hU_pc, hU_union⟩ :=
    PseudoconvexExhaustion.exists_smooth_pseudoconvex_exhaustion hΩ
  have hU_open : ∀ ν, IsOpen (U ν) := fun ν => (hU_pc ν).1.1
  have hU_mono : Monotone U :=
    monotone_nat_of_le_succ fun ν => subset_closure.trans (hU_sub ν).1
  have hU_sub_Ω : ∀ ν, U ν ⊆ Ω := fun ν => subset_closure.trans (hU_sub ν).2
  let K : ℕ → Set (Cn n) := fun j => closure (U j)
  have hK_comp : ∀ j, IsCompact (K j) := fun j =>
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded (hU_bdd j)
  have hK_mono : Monotone K := fun _ _ h => closure_mono (hU_mono h)
  have hK_sub_Ω : ∀ j, K j ⊆ Ω := fun j => (hU_sub j).2
  have hK_union : (⋃ j, K j) = Ω := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩; exact hK_sub_Ω j hj
    · intro hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU_union.symm ▸ hz)
      exact ⟨j, subset_closure hj⟩
  have hK_cov : ∀ L : Set (Cn n), IsCompact L → L ⊆ Ω → ∃ j : ℕ, L ⊆ K j := by
    intro L hL_comp hL_sub
    obtain ⟨j, hj⟩ := PseudoconvexExhaustion.exists_subset_exhaustion_of_isCompact
      hU_open hU_mono hU_union hL_comp hL_sub
    exact ⟨j, hj.trans subset_closure⟩
  have hK_sub_U : ∀ {j ν : ℕ}, j < ν → K j ⊆ U ν := fun {j ν} hjν =>
    (hU_sub j).1.trans (hU_mono hjν)
  obtain ⟨ψ, M, hψ_cd, hψ_psh, hψ_ge, hψ_bdd, hψ_lim⟩ :=
    PshRegularization.exists_smooth_psh_approx hΩ_open hφ_er hU_open hU_bdd hU_sub
  have hsolve : ∀ (k ν : ℕ), ∃ u : PQForm n p q,
      MemEuclidL2LocForm (U ν) u ∧
      IntegrableOn (fun z => ‖u z‖ ^ 2) (U ν) volume ∧
      IsDistributionalDbar (U ν) u f ∧
      (∫⁻ z in U ν, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
          EReal.exp (-(ψ k ν z : EReal))) ≤ I_f_enn := by
    intro k ν
    let θ := fun z => ψ k ν z - correction ε z
    have h_rhs_le : (∫⁻ z in U ν, ENNReal.ofReal (‖f z‖ ^ 2) *
        EReal.exp (-(θ z : EReal))) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-adjusted ε φ z) := by
      refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono (hU_sub_Ω ν) le_rfl) le_rfl)
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hU_open ν).measurableSet] with z hz
      have h1 : φ z ≤ (PshRegularization.truncEReal k (φ z) : EReal) :=
        le_truncEReal_of_lt_top_aux (hφ_er.2.1 z (hU_sub_Ω ν hz))
      have h2 : (PshRegularization.truncEReal k (φ z) : EReal) ≤ (ψ k ν z : EReal) :=
        EReal.coe_le_coe_iff.mpr (hψ_ge k ν z hz)
      have h3 : adjusted ε φ z ≤ (θ z : EReal) :=
        adjusted_mono (ψ := fun z => (ψ k ν z : EReal)) (h1.trans h2) ε
      exact mul_le_mul_of_nonneg_left
        (EReal.exp_le_exp_iff.mpr (EReal.neg_le_neg_iff.mpr h3)) zero_le
    have hf_l2_ν : MemWeightedL2Form (U ν) (fun z => (θ z : EReal)) f :=
      ⟨hf_l2.1.mono_measure (Measure.restrict_mono (hU_sub_Ω ν) le_rfl),
        h_rhs_le.trans_lt hf_l2.2⟩
    have hf_dbar_ν : IsDistributionalDbar (U ν) f 0 :=
      isDistributionalDbar_mono (hU_sub_Ω ν) hf_dbar
    have hψ : ContDiff ℝ 2 (ψ k ν) := (hψ_cd k ν).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hθ : ContDiff ℝ 2 θ := hψ.sub (correction_smooth ε n)
    have hpsh : ∀ x ∈ U ν, ∀ ξ : Cn n, 0 ≤ CConvexGromov.leviFormVec (ψ k ν) x ξ := by
      intro x hx ξ
      rw [← leviAt_cplx_re_eq_leviFormVec]
      exact (Catlin.Standard.Psh.isContinuousPSH_iff_hessian_sum_nonneg (hU_open ν)
        hψ.contDiffOn).mp (hψ_psh k ν) x hx ξ
    obtain ⟨u, hu_loc, hu_int, hu_dbar, h_en⟩ := solve_bounded (hU_bdd ν) (hU_pc ν).1
      (hU_pc ν).2 hθ he (curvature_adjusted he hψ hpsh q) hf_l2_ν hf_dbar_ν
    refine ⟨u, hu_loc, hu_int, hu_dbar, ?_⟩
    refine le_trans (le_of_eq ?_) (h_en.trans (mul_le_mul_of_nonneg_left h_rhs_le zero_le))
    exact lintegral_congr fun z => smooth_output ε z (ψ k ν z) (sq_nonneg _)
  let u_raw : ℕ → ℕ → PQForm n p q := fun k ν => Classical.choose (hsolve k ν)
  have hu_raw_loc : ∀ k ν, MemEuclidL2LocForm (U ν) (u_raw k ν) :=
    fun k ν => (Classical.choose_spec (hsolve k ν)).1
  have hu_raw_int : ∀ k ν, IntegrableOn (fun z => ‖u_raw k ν z‖ ^ 2) (U ν) volume :=
    fun k ν => (Classical.choose_spec (hsolve k ν)).2.1
  have hu_raw_dbar : ∀ k ν, IsDistributionalDbar (U ν) (u_raw k ν) f :=
    fun k ν => (Classical.choose_spec (hsolve k ν)).2.2.1
  have hu_raw_energy : ∀ k ν,
      (∫⁻ z in U ν, ENNReal.ofReal (‖u_raw k ν z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
          EReal.exp (-(ψ k ν z : EReal))) ≤ I_f_enn :=
    fun k ν => (Classical.choose_spec (hsolve k ν)).2.2.2
  have hR_ex : ∀ j : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K j, ‖z‖ ≤ R := by
    intro j
    obtain ⟨R₀, hR₀⟩ := (hK_comp j).exists_bound_of_continuousOn continuous_norm.continuousOn
    refine ⟨max R₀ 0, le_max_right _ _, fun z hz => ?_⟩
    have h1 := hR₀ z hz
    rw [Real.norm_of_nonneg (norm_nonneg z)] at h1
    exact h1.trans (le_max_left _ _)
  let R : ℕ → ℝ := fun j => Classical.choose (hR_ex j)
  have hR_nonneg : ∀ j, 0 ≤ R j := fun j => (Classical.choose_spec (hR_ex j)).1
  have hR_bound : ∀ j, ∀ z ∈ K j, ‖z‖ ≤ R j := fun j => (Classical.choose_spec (hR_ex j)).2
  let c : ℕ → ℝ := fun j => (1 + R j ^ 2) ^ (-ε : ℝ) * Real.exp (-M j)
  have hc_pos : ∀ j, 0 < c j := fun j => mul_pos (by positivity) (Real.exp_pos _)
  let C : ℕ → ℝ := fun j => Real.sqrt (I_f / c j)
  have hC_nonneg : ∀ j, 0 ≤ C j := fun j => Real.sqrt_nonneg _
  have hL2_of_energy : ∀ (j : ℕ) (v : PQForm n p q) (y : Cn n → ℝ),
      IntegrableOn (fun z => ‖v z‖ ^ 2) (K j) volume →
      (∀ z ∈ K j, y z ≤ M j) →
      (∫⁻ z in K j, ENNReal.ofReal (‖v z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
          EReal.exp (-(y z : EReal))) ≤ I_f_enn →
      (∫ z in K j, ‖v z‖ ^ 2) ≤ C j ^ 2 := by
    intro j v y hv_int hy_le h_en
    have hc_le : ENNReal.ofReal (c j) * (∫⁻ z in K j, ENNReal.ofReal (‖v z‖ ^ 2)) ≤ I_f_enn := by
      have h1 : ENNReal.ofReal (c j) * (∫⁻ z in K j, ENNReal.ofReal (‖v z‖ ^ 2)) ≤
          ∫⁻ z in K j, ENNReal.ofReal (‖v z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
            EReal.exp (-(y z : EReal)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (hK_comp j).isClosed.measurableSet] with z hz
        have h1z_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
        have hnz : 1 + ‖z‖ ^ 2 ≤ 1 + R j ^ 2 := by
          nlinarith [norm_nonneg z, hR_bound j z hz]
        have hrpow : (1 + R j ^ 2) ^ (-ε : ℝ) ≤ (1 + ‖z‖ ^ 2) ^ (-ε : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos h1z_pos hnz (by linarith)
        have hexp : Real.exp (-M j) ≤ Real.exp (-y z) :=
          Real.exp_le_exp.mpr (neg_le_neg (hy_le z hz))
        have hprod : c j ≤ (1 + ‖z‖ ^ 2) ^ (-ε : ℝ) * Real.exp (-y z) :=
          mul_le_mul hrpow hexp (Real.exp_pos _).le (by positivity)
        rw [← EReal.coe_neg, EReal.exp_coe,
          ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h1z_pos.le _)),
          ← ENNReal.ofReal_mul (hc_pos j).le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc c j * ‖v z‖ ^ 2
            = ‖v z‖ ^ 2 * c j := mul_comm _ _
          _ ≤ ‖v z‖ ^ 2 * ((1 + ‖z‖ ^ 2) ^ (-ε : ℝ) * Real.exp (-y z)) :=
              mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
          _ = ‖v z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ) * Real.exp (-y z) := by ring
      exact h1.trans h_en
    have hv_ofReal : (∫⁻ z in K j, ENNReal.ofReal (‖v z‖ ^ 2)) =
        ENNReal.ofReal (∫ z in K j, ‖v z‖ ^ 2) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hv_int
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    rw [hv_ofReal, ← ENNReal.ofReal_mul (hc_pos j).le, ← hIf_eq] at hc_le
    have hc_real : c j * ∫ z in K j, ‖v z‖ ^ 2 ≤ I_f := by
      have hv_nn : 0 ≤ ∫ z in K j, ‖v z‖ ^ 2 :=
        setIntegral_nonneg (hK_comp j).isClosed.measurableSet fun _ _ => sq_nonneg _
      exact (ENNReal.ofReal_le_ofReal_iff hIf_nonneg).mp hc_le
    have hdiv : (∫ z in K j, ‖v z‖ ^ 2) ≤ I_f / c j :=
      (le_div_iff₀ (hc_pos j)).mpr (by linarith)
    have hsq : C j ^ 2 = I_f / c j :=
      Real.sq_sqrt (div_nonneg hIf_nonneg (hc_pos j).le)
    linarith
  have hstep_k : ∀ k : ℕ, ∃ u_k : PQForm n p q,
      MemEuclidL2LocForm Ω u_k ∧
      IsDistributionalDbar Ω u_k f ∧
      ∀ j : ℕ, (∫⁻ z in K j, ENNReal.ofReal (‖u_k z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
          EReal.exp (-(PshRegularization.truncEReal k (φ z) : EReal))) ≤ I_f_enn := by
    intro k
    have hu_seq_loc : ∀ j ν, j < ν →
        AEStronglyMeasurable (u_raw k ν) (volume.restrict (K j)) ∧
        IntegrableOn (fun z => ‖u_raw k ν z‖ ^ 2) (K j) volume := fun j ν hjν =>
      ⟨(hu_raw_loc k ν).1.mono_measure (Measure.restrict_mono (hK_sub_U hjν) le_rfl),
        (hu_raw_int k ν).mono_set (hK_sub_U hjν)⟩
    have hbdd_k : ∀ j ν, j < ν → (∫ z in K j, ‖u_raw k ν z‖ ^ 2) ≤ C j ^ 2 := by
      intro j ν hjν
      refine hL2_of_energy j (u_raw k ν) (ψ k ν) (hu_seq_loc j ν hjν).2
        (fun z hz => (hψ_bdd j k ν hjν.le z hz).2) ?_
      exact (lintegral_mono' (Measure.restrict_mono (hK_sub_U hjν) le_rfl) le_rfl).trans
        (hu_raw_energy k ν)
    obtain ⟨φ_k, u_k, hu_k_loc, hφ_k_mono, hwk_k⟩ :=
      patch_weak_limits hK_comp hK_mono hK_union hK_cov (u_raw k) hu_seq_loc C hC_nonneg hbdd_k
    have hu_k_dbar : IsDistributionalDbar Ω u_k f := by
      refine isDistributionalDbar_of_weak_exhaustion hU_open hU_bdd hU_mono hU_sub hU_union
        (u_seq := fun m => u_raw k (φ_k m)) hu_k_loc ?_ ?_ ?_
      · intro j m hjm
        exact hu_seq_loc j (φ_k m) (lt_of_lt_of_le hjm (hφ_k_mono.id_le m))
      · intro m
        exact isDistributionalDbar_mono (hU_mono (hφ_k_mono.id_le m)) (hu_raw_dbar k (φ_k m))
      · intro j w
        refine (hwk_k j w).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (j + 1)] with m hm
        have hjm : j < m := hm
        have hjφ : j < φ_k m := lt_of_lt_of_le hjm (hφ_k_mono.id_le m)
        simp only [hjm, hjφ, ↓reduceDIte]
        rfl
    refine ⟨u_k, hu_k_loc, hu_k_dbar, fun j => ?_⟩
    let shift : ℕ → ℕ := fun m => φ_k (m + (j + 1))
    have hshift_gt : ∀ m : ℕ, j < shift m := fun m =>
      lt_of_lt_of_le (Nat.lt_succ_self j)
        ((Nat.le_add_left (j + 1) m).trans (hφ_k_mono.id_le (m + (j + 1))))
    let g_seq : ℕ → Cn n → ℝ := fun m z =>
      (1 + ‖z‖ ^ 2) ^ (-ε/2) * Real.exp (-ψ k (shift m) z / 2)
    let g : Cn n → ℝ := fun z =>
      (1 + ‖z‖ ^ 2) ^ (-ε/2) * Real.exp (-PshRegularization.truncEReal k (φ z) / 2)
    have hg_meas : ∀ m : ℕ, AEStronglyMeasurable (g_seq m) (volume.restrict (K j)) := fun m =>
      Flatness.Weighted.aestronglyMeasurable_weight_sqrt ε (hψ_cd k (shift m)).continuous.aestronglyMeasurable
    have hg_bdd : ∀ m : ℕ, ∀ z ∈ K j, 0 ≤ g_seq m z ∧ g_seq m z ≤ Real.exp ((k : ℝ) / 2) := by
      intro m z hz
      refine ⟨mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le, ?_⟩
      have h1 : (1 + ‖z‖ ^ 2) ^ (-ε/2) ≤ 1 := by
        exact root_weight_le_one he z
      have h2 : Real.exp (-ψ k (shift m) z / 2) ≤ Real.exp ((k : ℝ) / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hlo := (hψ_bdd j k (shift m) (hshift_gt m).le z hz).1
        linarith
      calc g_seq m z
          ≤ 1 * Real.exp (-ψ k (shift m) z / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-ψ k (shift m) z / 2) := one_mul _
        _ ≤ Real.exp ((k : ℝ) / 2) := h2
    have hg_lim : ∀ z ∈ K j, Filter.Tendsto (fun m => g_seq m z) Filter.atTop (𝓝 (g z)) := by
      intro z hz
      have hz_union : z ∈ (⋃ ν, U ν) := hU_union.symm ▸ hK_sub_Ω j hz
      have hψ_t : Filter.Tendsto (fun m => ψ k (shift m) z) Filter.atTop
          (𝓝 (PshRegularization.truncEReal k (φ z))) :=
        (hψ_lim k z hz_union).comp (hφ_k_mono.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat (j + 1)))
      have hexp_t : Filter.Tendsto (fun m => Real.exp (-ψ k (shift m) z / 2)) Filter.atTop
          (𝓝 (Real.exp (-PshRegularization.truncEReal k (φ z) / 2))) :=
        (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousAt.tendsto.comp hψ_t
      exact tendsto_const_nhds.mul hexp_t
    have hwk_shift : ∀ w : PQL2On (K j) p q,
        Filter.Tendsto
          (fun m => ⟪restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet (u_raw k (shift m))
            (hu_seq_loc j (shift m) (hshift_gt m)).2
            (hu_seq_loc j (shift m) (hshift_gt m)).1, w⟫_ℂ)
          Filter.atTop
          (𝓝 ⟪restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet u_k
            (hu_k_loc.2 (K j) (hK_comp j) (hK_sub_Ω j))
            (hu_k_loc.1.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl)), w⟫_ℂ) := by
      intro w
      have ht := (hwk_k j w).comp (Filter.tendsto_add_atTop_nat (j + 1))
      refine ht.congr fun m => ?_
      dsimp only [Function.comp_apply]
      have hgt : j < φ_k (m + (j + 1)) := hshift_gt m
      simp only [hgt, ↓reduceDIte]
      rfl
    have hnorm_shift : ∀ m : ℕ,
        (∫ z in K j, ‖u_raw k (shift m) z‖ ^ 2 * (g_seq m z) ^ 2) ≤ I_f := by
      intro m
      have hint_m : IntegrableOn (fun z => ‖u_raw k (shift m) z‖ ^ 2 * (g_seq m z) ^ 2)
          (K j) volume :=
        integrableOn_sq_mul_bounded (hK_comp j).isClosed.measurableSet
          (hu_seq_loc j (shift m) (hshift_gt m)).2 (hg_meas m) (hg_bdd m)
      have h_ofReal : ENNReal.ofReal (∫ z in K j, ‖u_raw k (shift m) z‖ ^ 2 * (g_seq m z) ^ 2) =
          ∫⁻ z in K j, ENNReal.ofReal (‖u_raw k (shift m) z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
            EReal.exp (-(ψ k (shift m) z : EReal)) := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_m
          (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        refine lintegral_congr fun z => ?_
        exact Flatness.Weighted.ennreal_weight_factor ε (sq_nonneg _) z (ψ k (shift m) z)
      have h_le_enn : ENNReal.ofReal (∫ z in K j, ‖u_raw k (shift m) z‖ ^ 2 * (g_seq m z) ^ 2) ≤
          ENNReal.ofReal I_f := by
        rw [h_ofReal, hIf_eq]
        exact (lintegral_mono' (Measure.restrict_mono (hK_sub_U (hshift_gt m)) le_rfl) le_rfl).trans
          (hu_raw_energy k (shift m))
      exact (ENNReal.ofReal_le_ofReal_iff hIf_nonneg).mp h_le_enn
    have hdct := weighted_lintegral_le_of_dct_weak_limit (hK_comp j)
      (hu_k_loc.1.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl))
      (hu_k_loc.2 (K j) (hK_comp j) (hK_sub_Ω j))
      (fun m => hu_seq_loc j (shift m) (hshift_gt m))
      hg_meas hg_bdd hg_lim hwk_shift hnorm_shift
    rw [hIf_eq] at hdct
    refine (le_of_eq ?_).trans hdct
    refine lintegral_congr fun z => ?_
    exact (Flatness.Weighted.ennreal_weight_factor ε (sq_nonneg _) z (PshRegularization.truncEReal k (φ z))).symm
  let u_k : ℕ → PQForm n p q := fun k => Classical.choose (hstep_k k)
  have hu_k_loc : ∀ k, MemEuclidL2LocForm Ω (u_k k) :=
    fun k => (Classical.choose_spec (hstep_k k)).1
  have hu_k_dbar : ∀ k, IsDistributionalDbar Ω (u_k k) f :=
    fun k => (Classical.choose_spec (hstep_k k)).2.1
  have hu_k_energy : ∀ k j,
      (∫⁻ z in K j, ENNReal.ofReal (‖u_k k z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
          EReal.exp (-(PshRegularization.truncEReal k (φ z) : EReal))) ≤ I_f_enn :=
    fun k j => (Classical.choose_spec (hstep_k k)).2.2 j
  have htrunc0_le_M : ∀ j, ∀ z ∈ K j, PshRegularization.truncEReal 0 (φ z) ≤ M j := by
    intro j z hz
    have hz_union : z ∈ (⋃ ν, U ν) := hU_union.symm ▸ hK_sub_Ω j hz
    simpa using le_of_tendsto (hψ_lim 0 z hz_union) (by
      filter_upwards [Filter.eventually_ge_atTop j] with ν hν
      exact (hψ_bdd j 0 ν hν z hz).2)
  have hu_k_seq_loc : ∀ j k, j < k →
      AEStronglyMeasurable (u_k k) (volume.restrict (K j)) ∧
      IntegrableOn (fun z => ‖u_k k z‖ ^ 2) (K j) volume := fun j k _ =>
    ⟨(hu_k_loc k).1.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl),
      (hu_k_loc k).2 (K j) (hK_comp j) (hK_sub_Ω j)⟩
  have hbdd_final : ∀ j k, j < k → (∫ z in K j, ‖u_k k z‖ ^ 2) ≤ C j ^ 2 := by
    intro j k hjk
    refine hL2_of_energy j (u_k k) (fun z => PshRegularization.truncEReal k (φ z))
      (hu_k_seq_loc j k hjk).2 ?_ (hu_k_energy k j)
    intro z hz
    exact (PshRegularization.antitone_truncEReal (φ z) (Nat.zero_le k)).trans
      (by simpa using htrunc0_le_M j z hz)
  obtain ⟨θ, u, hu_loc, hθ_mono, hwk_final⟩ :=
    patch_weak_limits hK_comp hK_mono hK_union hK_cov u_k hu_k_seq_loc C hC_nonneg hbdd_final
  have hu_dbar : IsDistributionalDbar Ω u f := by
    refine isDistributionalDbar_of_weak_exhaustion hU_open hU_bdd hU_mono hU_sub hU_union
      (u_seq := fun r => u_k (θ r)) hu_loc ?_ ?_ ?_
    · intro j m hjm
      exact hu_k_seq_loc j (θ m) (lt_of_lt_of_le hjm (hθ_mono.id_le m))
    · intro m
      exact isDistributionalDbar_mono (hU_sub_Ω m) (hu_k_dbar (θ m))
    · intro j w
      refine (hwk_final j w).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (j + 1)] with m hm
      have hjm : j < m := hm
      have hjθ : j < θ m := lt_of_lt_of_le hjm (hθ_mono.id_le m)
      simp only [hjm, hjθ, ↓reduceDIte]
      rfl
  have hu_energy_Kj_m : ∀ j m : ℕ,
      (∫⁻ z in K j, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
          EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal))) ≤ I_f_enn := by
    intro j m
    let N₀ : ℕ := max m (j + 1)
    let shift : ℕ → ℕ := fun r => θ (r + N₀)
    have hshift_gt : ∀ r : ℕ, j < shift r := fun r =>
      lt_of_lt_of_le (Nat.lt_succ_self j)
        (((le_max_right m (j + 1)).trans (Nat.le_add_left N₀ r)).trans (hθ_mono.id_le (r + N₀)))
    have hshift_ge_m : ∀ r : ℕ, m ≤ shift r := fun r =>
      (le_max_left m (j + 1)).trans ((Nat.le_add_left N₀ r).trans (hθ_mono.id_le (r + N₀)))
    let gm : Cn n → ℝ := fun z =>
      (1 + ‖z‖ ^ 2) ^ (-ε/2) * Real.exp (-PshRegularization.truncEReal m (φ z) / 2)
    have hgm_meas : AEStronglyMeasurable gm (volume.restrict (K j)) :=
      Flatness.Weighted.aestronglyMeasurable_weight_sqrt ε
        (aestronglyMeasurable_truncEReal hΩ_open (hK_comp j).isClosed.measurableSet (hK_sub_Ω j) hφ_er m)
    have hgm_bdd : ∀ z ∈ K j, 0 ≤ gm z ∧ gm z ≤ Real.exp ((m : ℝ) / 2) := by
      intro z hz
      refine ⟨mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le, ?_⟩
      have h1 : (1 + ‖z‖ ^ 2) ^ (-ε/2) ≤ 1 := by
        exact root_weight_le_one he z
      have h2 : Real.exp (-PshRegularization.truncEReal m (φ z) / 2) ≤ Real.exp ((m : ℝ) / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hlo := neg_le_truncEReal_of_lt_top_aux (k := (m : ℝ)) (hφ_er.2.1 z (hK_sub_Ω j hz))
        linarith
      calc gm z
          ≤ 1 * Real.exp (-PshRegularization.truncEReal m (φ z) / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-PshRegularization.truncEReal m (φ z) / 2) := one_mul _
        _ ≤ Real.exp ((m : ℝ) / 2) := h2
    have hwk_shift : ∀ w : PQL2On (K j) p q,
        Filter.Tendsto
          (fun r => ⟪restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet (u_k (shift r))
            (hu_k_seq_loc j (shift r) (hshift_gt r)).2
            (hu_k_seq_loc j (shift r) (hshift_gt r)).1, w⟫_ℂ)
          Filter.atTop
          (𝓝 ⟪restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet u
            (hu_loc.2 (K j) (hK_comp j) (hK_sub_Ω j))
            (hu_loc.1.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl)), w⟫_ℂ) := by
      intro w
      have ht := (hwk_final j w).comp (Filter.tendsto_add_atTop_nat N₀)
      refine ht.congr fun r => ?_
      dsimp only [Function.comp_apply]
      have hgt : j < θ (r + N₀) := hshift_gt r
      simp only [hgt, ↓reduceDIte]
      rfl
    have hnorm_shift : ∀ r : ℕ,
        (∫ z in K j, ‖u_k (shift r) z‖ ^ 2 * (gm z) ^ 2) ≤ I_f := by
      intro r
      have hint_r : IntegrableOn (fun z => ‖u_k (shift r) z‖ ^ 2 * (gm z) ^ 2) (K j) volume :=
        integrableOn_sq_mul_bounded (hK_comp j).isClosed.measurableSet
          (hu_k_seq_loc j (shift r) (hshift_gt r)).2 hgm_meas hgm_bdd
      have h_ofReal : ENNReal.ofReal (∫ z in K j, ‖u_k (shift r) z‖ ^ 2 * (gm z) ^ 2) =
          ∫⁻ z in K j, ENNReal.ofReal (‖u_k (shift r) z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
            EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal)) := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_r
          (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        refine lintegral_congr fun z => ?_
        exact Flatness.Weighted.ennreal_weight_factor ε (sq_nonneg _) z (PshRegularization.truncEReal m (φ z))
      have h_le_enn : ENNReal.ofReal (∫ z in K j, ‖u_k (shift r) z‖ ^ 2 * (gm z) ^ 2) ≤
          ENNReal.ofReal I_f := by
        rw [h_ofReal, hIf_eq]
        have hmono : (∫⁻ z in K j, ENNReal.ofReal (‖u_k (shift r) z‖ ^ 2 *
              (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
            EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal))) ≤
            ∫⁻ z in K j, ENNReal.ofReal (‖u_k (shift r) z‖ ^ 2 *
              (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
            EReal.exp (-(PshRegularization.truncEReal (shift r) (φ z) : EReal)) := by
          refine lintegral_mono fun z => ?_
          have h1 : PshRegularization.truncEReal (shift r) (φ z) ≤
              PshRegularization.truncEReal m (φ z) :=
            PshRegularization.antitone_truncEReal (φ z) (hshift_ge_m r)
          have h2 : EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal)) ≤
              EReal.exp (-(PshRegularization.truncEReal (shift r) (φ z) : EReal)) :=
            EReal.exp_le_exp_iff.mpr (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr h1))
          exact mul_le_mul_of_nonneg_left h2 zero_le
        exact hmono.trans (hu_k_energy (shift r) j)
      exact (ENNReal.ofReal_le_ofReal_iff hIf_nonneg).mp h_le_enn
    have hdct := weighted_lintegral_le_of_dct_weak_limit (hK_comp j)
      (hu_loc.1.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl))
      (hu_loc.2 (K j) (hK_comp j) (hK_sub_Ω j))
      (fun r => hu_k_seq_loc j (shift r) (hshift_gt r))
      (fun _ => hgm_meas) (fun _ => hgm_bdd) (fun _ _ => tendsto_const_nhds)
      hwk_shift hnorm_shift
    rw [hIf_eq] at hdct
    refine (le_of_eq ?_).trans hdct
    refine lintegral_congr fun z => ?_
    exact (Flatness.Weighted.ennreal_weight_factor ε (sq_nonneg _) z (PshRegularization.truncEReal m (φ z))).symm
  have hu_base_aem : AEMeasurable (fun z => ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)))
      (volume.restrict Ω) := by
    have h1 : Continuous (fun z : Cn n => (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun z =>
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
    have h2 : AEStronglyMeasurable (fun z => ‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ))
        (volume.restrict Ω) :=
      (hu_loc.1.norm.pow 2).mul h1.aestronglyMeasurable
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable h2.aemeasurable
  have hu_energy_Kj : ∀ j : ℕ,
      (∫⁻ z in K j, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z)) ≤
        I_f_enn := by
    intro j
    let F : ℕ → Cn n → ℝ≥0∞ := fun m z =>
      ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
        EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal))
    have hF_meas : ∀ m : ℕ, AEMeasurable (F m) (volume.restrict (K j)) := by
      intro m
      refine (hu_base_aem.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl)).mul ?_
      have h_eq : (fun z => EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal))) =
          fun z => ENNReal.ofReal (Real.exp (-PshRegularization.truncEReal m (φ z))) := by
        ext z; rw [← EReal.coe_neg, EReal.exp_coe]
      rw [h_eq]
      have htm := aestronglyMeasurable_truncEReal hΩ_open (hK_comp j).isClosed.measurableSet
        (hK_sub_Ω j) hφ_er m
      exact (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp continuous_neg).measurable).comp_aemeasurable htm.aemeasurable
    have hF_mono : ∀ᵐ z ∂(volume.restrict (K j)), Monotone fun m => F m z := by
      refine Filter.Eventually.of_forall fun z m₁ m₂ hm => ?_
      dsimp only [F]
      have h1 : PshRegularization.truncEReal m₂ (φ z) ≤ PshRegularization.truncEReal m₁ (φ z) :=
        PshRegularization.antitone_truncEReal (φ z) hm
      have h2 : EReal.exp (-(PshRegularization.truncEReal m₁ (φ z) : EReal)) ≤
          EReal.exp (-(PshRegularization.truncEReal m₂ (φ z) : EReal)) :=
        EReal.exp_le_exp_iff.mpr (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr h1))
      exact mul_le_mul_of_nonneg_left h2 zero_le
    have hF_sup : (fun z => ⨆ m, F m z) =ᵐ[volume.restrict (K j)]
        fun z => ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z) := by
      filter_upwards [ae_restrict_mem (hK_comp j).isClosed.measurableSet] with z hz
      dsimp only [F]
      rw [← ENNReal.mul_iSup, PshRegularization.iSup_exp_neg_truncEReal (hφ_er.2.1 z (hK_sub_Ω j hz))]
    rw [← lintegral_congr_ae hF_sup, lintegral_iSup' hF_meas hF_mono]
    exact iSup_le fun m => hu_energy_Kj_m j m
  refine ⟨u, hu_loc, hu_dbar, ?_⟩
  let G : Cn n → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-φ z)
  have hG_meas : AEMeasurable G (volume.restrict Ω) := by
    have h_sup_meas : AEMeasurable (fun z => ⨆ m : ℕ,
        ENNReal.ofReal (Real.exp (-PshRegularization.truncEReal m (φ z)))) (volume.restrict Ω) := by
      refine AEMeasurable.iSup fun m => ?_
      have htm : AEStronglyMeasurable (fun z => PshRegularization.truncEReal m (φ z))
          (volume.restrict Ω) :=
        aestronglyMeasurable_truncEReal hΩ_open hΩ_open.measurableSet Set.Subset.rfl hφ_er m
      exact (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp continuous_neg).measurable).comp_aemeasurable htm.aemeasurable
    have h_exp_eq : (fun z => EReal.exp (-φ z)) =ᵐ[volume.restrict Ω]
        fun z => ⨆ m : ℕ, ENNReal.ofReal (Real.exp (-PshRegularization.truncEReal m (φ z))) := by
      filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
      rw [← PshRegularization.iSup_exp_neg_truncEReal (hφ_er.2.1 z hz)]
      simp_rw [← EReal.coe_neg, EReal.exp_coe]
    exact hu_base_aem.mul (h_sup_meas.congr h_exp_eq.symm)
  have hKj_meas : ∀ j : ℕ, AEMeasurable ((K j).indicator G) (volume.restrict Ω) :=
    fun j => hG_meas.indicator (hK_comp j).isClosed.measurableSet
  have hKj_mono : ∀ᵐ z ∂(volume.restrict Ω), Monotone fun j => (K j).indicator G z :=
    Filter.Eventually.of_forall fun z j₁ j₂ hj =>
      Set.indicator_le_indicator_of_subset (hK_mono hj) (fun _ => zero_le) z
  have hKj_sup : (fun z => ⨆ j : ℕ, (K j).indicator G z) =ᵐ[volume.restrict Ω] G := by
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hK_union.symm ▸ hz)
    refine le_antisymm (iSup_le fun j => Set.indicator_le_self _ _ _) ?_
    refine le_iSup_of_le j₀ ?_
    rw [Set.indicator_of_mem hj₀]
  have h_eq_ind : ∀ j : ℕ, (∫⁻ z in Ω, (K j).indicator G z) = ∫⁻ z in K j, G z := by
    intro j
    rw [lintegral_indicator (hK_comp j).isClosed.measurableSet,
      Measure.restrict_restrict (hK_comp j).isClosed.measurableSet,
      Set.inter_eq_left.mpr (hK_sub_Ω j)]
  rw [← lintegral_congr_ae hKj_sup, lintegral_iSup' hKj_meas hKj_mono]
  refine iSup_le fun j => ?_
  rw [h_eq_ind j]
  exact hu_energy_Kj j

end Flatness.Weighted
