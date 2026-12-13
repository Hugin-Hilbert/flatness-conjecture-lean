import Flatness.WeightedMkh
import Catlin.Standard.DbarTheory.Hormander.SmoothPshSolve

/-!
The bounded-domain Hilbert complex estimate and its finite coefficient sum.

Adapted from amardeepsarkar/Catlin, revision a16484131ef24b85ad0f112e63dedbd46e4afaa6,
Apache-2.0 (vendor/catlin/Catlin/LICENSE), to allow an arbitrary positive exponent.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open MeasureTheory Catlin Catlin.Standard.DbarTheory.Hormander
open Catlin.Standard.DbarTheory.Hormander.SmoothPshSolve

namespace Flatness.Weighted

theorem solve_zero {n q : ℕ} {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hpc : CConvexGromov.IsPseudoconvex U)
    (hs : CConvexGromov.HasSmoothBoundary U)
    {φ : Cn n → ℝ} (hφ : ContDiff ℝ 2 φ)
    {ε : ℝ} (he : 0 < ε) (hcurv : Curvature U ε φ q)
    {g : CConvexGromov.L2Form n (q + 1)} (hg_supp : CConvexGromov.SupportedIn U g)
    (hg_dbar : CConvexGromov.IsDbar U g 0) :
    ∃ a : CConvexGromov.L2Form n q,
      CConvexGromov.SupportedIn U a ∧
      CConvexGromov.IsDbar U a g ∧
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((a.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ x)) ≤
        ε⁻¹ * ∫ x in U, (∑ J : MultiIdx n (q + 1),
          ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x) := by
  classical
  have hU : IsOpen U := hpc.1
  let ψ : Cn n → ℝ := fun z => φ z + 2 * Real.log (1 + ‖z‖ ^ 2)
  have hψ_cd : ContDiff ℝ 2 ψ := by
    refine hφ.add (contDiff_const.mul ?_)
    refine (contDiff_const.add (contDiff_norm_sq ℝ (n := 2))).log fun z => ?_
    positivity
  have hψ_cont : ContinuousOn ψ (closure U) := hψ_cd.continuous.continuousOn
  have hexp_ψ : ∀ x : Cn n, Real.exp (-ψ x) = (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ x) := by
    intro x
    have h1x : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hrpow : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) = Real.exp (-(2 * Real.log (1 + ‖x‖ ^ 2))) := by
      rw [Real.rpow_def_of_pos h1x]
      ring_nf
    rw [hrpow, ← Real.exp_add]
    dsimp only [ψ]
    ring_nf
  set C := weightedDbarHilbertComplex U hU hb hψ_cont
  let w : C.H (q + 1) := ⟨g, hg_supp⟩
  have hw_ker : w ∈ (C.T (q + 1)).ker := (mem_weightedDbar_graph_iff hU hb hψ_cont).mpr hg_dbar
  let M_g : ℝ := ∫ x in U, (∑ J : MultiIdx n (q + 1),
    ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x)
  have hM_g_nn : 0 ≤ M_g :=
    setIntegral_nonneg hU.measurableSet fun x _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  let wPos : Cn n → ℝ := fun z => 1 + ‖z‖ ^ 2
  let wNeg : Cn n → ℝ := fun z => (1 + ‖z‖ ^ 2)⁻¹
  have hwPos_cont : Continuous wPos := continuous_const.add (continuous_norm.pow 2)
  have hwNeg_cont : Continuous wNeg :=
    hwPos_cont.inv₀ fun z => (by positivity : 0 < 1 + ‖z‖ ^ 2).ne'
  let u₁ : C.H (q + 1) := scaleRealWeightedL2 U hU hb ψ hwPos_cont g
  have hu1_sq : ‖u₁‖ ^ 2 = M_g := by
    rw [weightedDbar_norm_sq_eq hU hb hψ_cont u₁]
    refine setIntegral_congr_ae hU.measurableSet ?_
    filter_upwards
      [ae_all_iff.mpr fun J => scaleRealWeightedL2_coeFn U hU hb ψ hwPos_cont g J]
      with x hx hxU
    rw [hexp_ψ x]
    have h1x_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hsq : (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_two, ← Real.rpow_add h1x_pos]
      norm_num
    have hsum : (∑ J : MultiIdx n (q + 1),
        ‖((u₁.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) =
        (1 + ‖x‖ ^ 2) ^ 2 * ∑ J : MultiIdx n (q + 1),
          ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hx J, Set.indicator_of_mem hxU, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg h1x_pos.le]
    rw [hsum]
    calc ((1 + ‖x‖ ^ 2) ^ 2 * ∑ J : MultiIdx n (q + 1),
            ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
            ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ x))
        = ((1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) *
            ((∑ J : MultiIdx n (q + 1),
              ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x)) := by
            ring
      _ = (∑ J : MultiIdx n (q + 1),
            ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x) := by
            rw [hsq, one_mul]
  have hu1_norm : ‖u₁‖ = Real.sqrt M_g := by
    rw [← Real.sqrt_sq (norm_nonneg u₁), hu1_sq]
  have key_est : ∀ (b : C.H (q + 1)) (h : C.H q), (b, h) ∈ (C.T q).adjoint.graph →
      ‖⟪w, b⟫_ℂ‖ ≤ (Real.sqrt ε⁻¹ * Real.sqrt M_g) * ‖h‖ := by
    intro b h hbh
    let K := (C.T (q + 1)).ker
    let Pb := K.starProjection b
    obtain ⟨hPb_ker, hPb_adj, _, _⟩ := C.proj_ker_mem_adjoint q hbh
    have horth : ⟪w, b - Pb⟫_ℂ = 0 :=
      (K.mem_orthogonal (b - Pb)).mp (K.sub_starProjection_mem_orthogonal b) w hw_ker
    have hw_eq : ⟪w, b⟫_ℂ = ⟪w, Pb⟫_ℂ := sub_eq_zero.mp (by rwa [← inner_sub_right])
    let u₂ : C.H (q + 1) := scaleRealWeightedL2 U hU hb ψ hwNeg_cont Pb.val
    have hinner_eq : ⟪u₁, u₂⟫_ℂ = ⟪w, Pb⟫_ℂ := by
      change WeightedMkh.weightedL2Inner U ψ u₁.val u₂.val =
        WeightedMkh.weightedL2Inner U ψ w.val Pb.val
      unfold WeightedMkh.weightedL2Inner
      refine setIntegral_congr_ae hU.measurableSet ?_
      filter_upwards
        [ae_all_iff.mpr fun J => scaleRealWeightedL2_coeFn U hU hb ψ hwPos_cont g J,
         ae_all_iff.mpr fun J => scaleRealWeightedL2_coeFn U hU hb ψ hwNeg_cont Pb.val J]
        with x hx1 hx2 hxU
      have hwPos_mul : (wPos x : ℂ) * (wNeg x : ℂ) = 1 := by
        norm_cast
        exact mul_inv_cancel₀ (by positivity : 0 < 1 + ‖x‖ ^ 2).ne'
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hx1 J, hx2 J, Set.indicator_of_mem hxU, Set.indicator_of_mem hxU]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      calc ((wPos x : ℂ) * (starRingEnd ℂ) (((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x)) *
            ((wNeg x : ℂ) * ((Pb.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x)
          = ((wPos x : ℂ) * (wNeg x : ℂ)) *
              ((starRingEnd ℂ) (((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
                ((Pb.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) := by ring
        _ = (starRingEnd ℂ) (((w.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
              ((Pb.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x := by
            rw [hwPos_mul, one_mul]
    have hu2_sq : ‖u₂‖ ^ 2 =
        ∫ x in U, (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
          (∑ J : MultiIdx n (q + 1),
            ‖((Pb.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
          Real.exp (-ψ x) := by
      rw [weightedDbar_norm_sq_eq hU hb hψ_cont u₂]
      refine setIntegral_congr_ae hU.measurableSet ?_
      filter_upwards
        [ae_all_iff.mpr fun J => scaleRealWeightedL2_coeFn U hU hb ψ hwNeg_cont Pb.val J]
        with x hx hxU
      have h1x_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
      have hrpow : ((1 + ‖x‖ ^ 2)⁻¹) ^ 2 = (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg h1x_pos.le, Real.rpow_two, inv_pow]
      have hsum : (∑ J : MultiIdx n (q + 1),
          ‖((u₂.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) =
          (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * ∑ J : MultiIdx n (q + 1),
            ‖((Pb.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [hx J, Set.indicator_of_mem hxU, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr h1x_pos.le), hrpow]
      rw [hsum]
    have hPb_dbar0 : CConvexGromov.IsDbar U Pb.val 0 :=
      (mem_weightedDbar_graph_iff hU hb hψ_cont).mp hPb_ker
    have hPb_wstar : WeightedMkh.IsWeightedDbarStar U ψ Pb.val h.val :=
      (mem_weightedDbar_adjoint_iff hU hb hψ_cont).mp hPb_adj
    have hmkh := weighted_mkh he hb hpc hs hφ hcurv
      Pb.supported hPb_dbar0 hPb_wstar
    have hdv_zero :
        (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
          ‖(((0 : CConvexGromov.L2Form n (q + 1 + 1)).ofLp J :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) = 0 := by
      have hae : ∀ J : MultiIdx n (q + 1 + 1),
          (((0 : CConvexGromov.L2Form n (q + 1 + 1)).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ)
            =ᵐ[volume] 0 := fun _ => by
        simpa using Lp.coeFn_zero (α := Cn n) ℂ 2 volume
      have hzero : (fun x => (∑ J : MultiIdx n (q + 1 + 1),
          ‖(((0 : CConvexGromov.L2Form n (q + 1 + 1)).ofLp J :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x))
          =ᵐ[volume.restrict U] 0 := by
        filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hae)] with x hx
        simp only [Pi.zero_apply]
        have hsum0 : (∑ J : MultiIdx n (q + 1 + 1),
            ‖(((0 : CConvexGromov.L2Form n (q + 1 + 1)).ofLp J :
              CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun J _ => ?_
          rw [hx J, Pi.zero_apply, norm_zero, sq, mul_zero]
        rw [hsum0, zero_mul]
      rw [integral_congr_ae hzero]
      simp
    have hh_sq :
        (∫ x in U, (∑ K : MultiIdx n q,
          ‖((h.val.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) =
          ‖h‖ ^ 2 :=
      (weightedDbar_norm_sq_eq hU hb hψ_cont h).symm
    have hmkh' :
        ε * ((q : ℝ) + 1) * ‖u₂‖ ^ 2 ≤
          (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
            ‖(((0 : CConvexGromov.L2Form n (q + 1 + 1)).ofLp J :
              CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) +
          ∫ x in U, (∑ K : MultiIdx n q,
            ‖((h.val.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x) := by
      change _ ≤ _ at hmkh
      rwa [hu2_sq]
    rw [hdv_zero, hh_sq, zero_add] at hmkh'
    have hu2_le := norm_coercive he (norm_nonneg h) hmkh'
    calc ‖⟪w, b⟫_ℂ‖
        = ‖⟪w, Pb⟫_ℂ‖ := by rw [hw_eq]
      _ = ‖⟪u₁, u₂⟫_ℂ‖ := by rw [hinner_eq]
      _ ≤ ‖u₁‖ * ‖u₂‖ := norm_inner_le_norm u₁ u₂
      _ ≤ (Real.sqrt ε⁻¹ * Real.sqrt M_g) * ‖h‖ := by
          rw [hu1_norm, mul_comm (Real.sqrt ε⁻¹), mul_assoc]
          exact mul_le_mul_of_nonneg_left hu2_le (Real.sqrt_nonneg _)
  obtain ⟨a, ha_graph, ha_norm⟩ :=
    hilbert_complex_preimage_of_ker_est C q
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) key_est
  have ha_sq : ‖a‖ ^ 2 ≤ ε⁻¹ * M_g := by
    calc ‖a‖ ^ 2
        ≤ (Real.sqrt ε⁻¹ * Real.sqrt M_g) ^ 2 := by gcongr
      _ = ε⁻¹ * M_g := by rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hM_g_nn]
  have ha_int_eq :
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((a.val.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ x)) = ‖a‖ ^ 2 := by
    rw [weightedDbar_norm_sq_eq hU hb hψ_cont a]
    refine setIntegral_congr_ae hU.measurableSet (Filter.Eventually.of_forall fun x _ => ?_)
    rw [hexp_ψ x, mul_assoc]
  have ha_dbar : CConvexGromov.IsDbar U a.val g :=
    (mem_weightedDbar_graph_iff hU hb hψ_cont).mp ha_graph
  refine ⟨a.val, a.supported, ha_dbar, ?_⟩
  rw [ha_int_eq]
  exact ha_sq

/-! ### 3. Full `(p, q + 1)` smooth bounded solver (`pf-p10-hormander-smoothSolve`) -/

/-- Hörmander weighted `L²` existence on a bounded smooth pseudoconvex domain `U ⊆ ℂⁿ` for a
global `C²` plurisubharmonic weight `φ` and arbitrary `(p, q + 1)`-form `f`. -/
theorem solve_bounded {n p q : ℕ} {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hpc : CConvexGromov.IsPseudoconvex U)
    (hs : CConvexGromov.HasSmoothBoundary U)
    {φ : Cn n → ℝ} (hφ : ContDiff ℝ 2 φ)
    {ε : ℝ} (he : 0 < ε) (hcurv : Curvature U ε φ q)
    {f : PQForm n p (q + 1)}
    (hf_l2 : MemWeightedL2Form U (fun z => (φ z : EReal)) f)
    (hf_dbar : IsDistributionalDbar U f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm U u ∧
      IntegrableOn (fun z => ‖u z‖ ^ 2) U volume ∧
      IsDistributionalDbar U u f ∧
      (∫⁻ z in U, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
          EReal.exp (-(φ z : EReal))) ≤
        ENNReal.ofReal ε⁻¹ * ∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-(φ z : EReal)) := by
  classical
  have hU : IsOpen U := hpc.1
  have hK : IsCompact (closure U) :=
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded hb
  have hExp_cont : Continuous (fun z : Cn n => Real.exp (-φ z)) :=
    Real.continuous_exp.comp hφ.continuous.neg
  obtain ⟨c₁, hc₁_pos, hc₁⟩ :=
    Catlin.Standard.Calculus.CompactBounded.exists_pos_lower_bound_of_continuousOn hK
      hExp_cont.continuousOn (fun _ _ => Real.exp_pos _)
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    Catlin.Standard.Calculus.CompactBounded.exists_pos_bound_of_continuous hK hExp_cont
  have hexp_eq : ∀ z : Cn n, EReal.exp (-(φ z : EReal)) = ENNReal.ofReal (Real.exp (-φ z)) := by
    intro z
    rw [← EReal.coe_neg, EReal.exp_coe]
  have hf_int : IntegrableOn (fun z => ‖f z‖ ^ 2) U volume := by
    have hle_lint : ENNReal.ofReal c₁ * (∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2)) ≤
        ∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-(φ z : EReal)) := by
      rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      rw [hexp_eq z, mul_comm (ENNReal.ofReal c₁)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hc₁ z (subset_closure hz)))
        zero_le
    have hlt_mul : ENNReal.ofReal c₁ * (∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2)) < ⊤ :=
      lt_of_le_of_lt hle_lint hf_l2.2
    have hlt : (∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2)) < ⊤ := by
      by_contra hnot
      have htop : (∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2)) = ⊤ := top_le_iff.mp (not_lt.mp hnot)
      have hc1_ne : ENNReal.ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₁_pos).ne'
      rw [htop, ENNReal.mul_top hc1_ne] at hlt_mul
      exact (lt_irrefl (⊤ : ℝ≥0∞)) hlt_mul
    refine ⟨hf_l2.1.norm.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm_eq : (fun z => ‖‖f z‖ ^ 2‖ₑ) = fun z => ENNReal.ofReal (‖f z‖ ^ 2) := by
      ext z
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm_eq]
    exact hlt
  have hf_euclid : PQSlice.MemEuclidL2Form U f := ⟨hf_l2.1, hf_int⟩
  let fSlices := PQSlice.pqToL2Slices U hU.measurableSet hf_euclid
  have h0_euclid : PQSlice.MemEuclidL2Form U (0 : PQForm n p (q + 1 + 1)) := by
    refine ⟨aestronglyMeasurable_zero, ?_⟩
    simp
  have hf_slice_dbar : ∀ I : MultiIdx n p,
      CConvexGromov.IsDbar U (koszulSign p • fSlices I) 0 := by
    intro I
    have hs0 := (PQSlice.distributionalDbar_pq_iff_slices hU hf_euclid h0_euclid).mp hf_dbar I
    have hsum0 : (∑ I' : MultiIdx n p,
        ‖PQSlice.pqToL2Slices U hU.measurableSet h0_euclid I'‖ ^ 2) = 0 := by
      rw [PQSlice.sum_norm_sq_pqToL2Slices U hU.measurableSet h0_euclid]
      simp
    have h0_slice : PQSlice.pqToL2Slices U hU.measurableSet h0_euclid I = 0 := by
      have hsq0 : ‖PQSlice.pqToL2Slices U hU.measurableSet h0_euclid I‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 I (Finset.mem_univ I)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [h0_slice, smul_zero] at hs0
    simpa using hs0.smul (koszulSign p)
  have hsolve : ∀ I : MultiIdx n p, ∃ a : CConvexGromov.L2Form n q,
      CConvexGromov.SupportedIn U a ∧
      CConvexGromov.IsDbar U a (koszulSign p • fSlices I) ∧
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((a.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ x)) ≤
        ε⁻¹ * ∫ x in U, (∑ J : MultiIdx n (q + 1),
          ‖(((koszulSign p • fSlices I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
          Real.exp (-φ x) := fun I =>
    solve_zero hb hpc hs hφ he hcurv
      ((PQSlice.pqToL2Slices_supportedIn U hU.measurableSet hf_euclid I).smul (koszulSign p))
      (hf_slice_dbar I)
  choose uSlices huSlices_supp huSlices_dbar huSlices_bd using hsolve
  let u : PQForm n p q := PQSlice.l2SlicesToPQ uSlices
  have hu_euclid : PQSlice.MemEuclidL2Form U u :=
    PQSlice.l2SlicesToPQ_memEuclidL2Form U uSlices
  refine ⟨u, memEuclidL2LocForm_of_integrableOn hu_euclid.1 hu_euclid.2, hu_euclid.2, ?_, ?_⟩
  · have hdbar_slices : IsDistributionalDbar U u (PQSlice.l2SlicesToPQ fSlices) :=
      PQSlice.distributionalDbar_l2SlicesToPQ hU huSlices_dbar
    have hae_f := PQSlice.l2SlicesToPQ_pqToL2Slices_ae U hU.measurableSet hf_euclid
    intro I J ψ hψ
    have hLHS : (∫ z in U, PQForm.coeff f I J z * ψ z) =
        ∫ z in U, PQForm.coeff (PQSlice.l2SlicesToPQ fSlices) I J z * ψ z := by
      refine integral_congr_ae ?_
      filter_upwards [hae_f] with z hz
      have hcoeff : PQForm.coeff f I J z = PQForm.coeff (PQSlice.l2SlicesToPQ fSlices) I J z :=
        (congrArg (fun v => FormFiber.coeff v I J) hz).symm
      rw [hcoeff]
    rw [hLHS]
    exact hdbar_slices I J ψ hψ
  · let w : Cn n → ℝ≥0∞ := fun z =>
      ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z))
    have hLHS_rew :
        (∫⁻ z in U, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
            EReal.exp (-(φ z : EReal))) =
          ∫⁻ z in U, ENNReal.ofReal (‖u z‖ ^ 2) * w z := by
      refine lintegral_congr fun z => ?_
      rw [hexp_eq z, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    rw [hLHS_rew, PQSlice.lintegral_mul_norm_sq_l2SlicesToPQ U w uSlices]
    have hwt_bd : ∀ z ∈ U, (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z) ≤ c₂ := by
      intro z hz
      have h1z : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hrpow_le : (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ h1z)
      have hexp_le : Real.exp (-φ z) ≤ c₂ := by
        have h1 := hc₂ z (subset_closure hz)
        rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      calc (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)
          ≤ 1 * Real.exp (-φ z) := mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
        _ = Real.exp (-φ z) := one_mul _
        _ ≤ c₂ := hexp_le
    have hu_slice_int : ∀ I : MultiIdx n p, IntegrableOn (fun z =>
        (∑ K : MultiIdx n q,
          ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
          (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) U volume := by
      intro I
      have hsum_int : Integrable (fun z => ∑ K : MultiIdx n q,
          ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) (volume.restrict U) := by
        refine integrable_finsetSum Finset.univ fun K _ => ?_
        exact ((memLp_two_iff_integrable_sq_norm
          (Lp.aestronglyMeasurable ((uSlices I).ofLp K))).mp
          (Lp.memLp ((uSlices I).ofLp K))).integrableOn
      have hwt_meas : AEStronglyMeasurable
          (fun z => (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) (volume.restrict U) :=
        (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun z =>
          Or.inl (by positivity : 0 < 1 + ‖z‖ ^ 2).ne').mul hExp_cont).aestronglyMeasurable
      have hmeas : AEStronglyMeasurable (fun z =>
          (∑ K : MultiIdx n q,
            ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
            (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) (volume.restrict U) :=
        (hsum_int.aestronglyMeasurable.mul hwt_meas).congr
          (Filter.Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
      refine (hsum_int.const_mul c₂).mono' hmeas ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      have hsum_nn : 0 ≤ ∑ K : MultiIdx n q,
          ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hrew : (∑ K : MultiIdx n q,
          ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
          (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z) =
          ((1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) *
            ∑ K : MultiIdx n q, ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2 := by ring
      rw [hrew, Real.norm_of_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) hsum_nn)]
      exact mul_le_mul_of_nonneg_right (hwt_bd z hz) hsum_nn
    have hLHS_ofReal :
        (∑ I : MultiIdx n p, ∫⁻ z in U,
          ENNReal.ofReal (∑ K : MultiIdx n q,
            ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) * w z) =
          ENNReal.ofReal (∑ I : MultiIdx n p, ∫ z in U,
            (∑ K : MultiIdx n q,
              ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
              (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) := by
      have hterm : ∀ I : MultiIdx n p,
          (∫⁻ z in U, ENNReal.ofReal (∑ K : MultiIdx n q,
            ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) * w z) =
            ENNReal.ofReal (∫ z in U, (∑ K : MultiIdx n q,
              ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
              (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) := by
        intro I
        have hcongr : (fun z => ENNReal.ofReal (∑ K : MultiIdx n q,
            ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) * w z) =
            fun z => ENNReal.ofReal ((∑ K : MultiIdx n q,
              ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
              (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) := by
          ext z
          rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_assoc]
        rw [hcongr]
        exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hu_slice_int I)
          (Filter.Eventually.of_forall fun z => mul_nonneg (mul_nonneg
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le)).symm
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg]
      intro I _
      exact setIntegral_nonneg hU.measurableSet fun z _ => mul_nonneg (mul_nonneg
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le
    have hrhs_slice_eq : ∀ I : MultiIdx n p,
        (∫ x in U, (∑ J : MultiIdx n (q + 1),
          ‖(((koszulSign p • fSlices I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
          Real.exp (-φ x)) =
          ∫ x in U, (∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2) * Real.exp (-φ x) := by
      intro I
      refine integral_congr_ae ?_
      have hae_smul : ∀ J : MultiIdx n (q + 1),
          (((koszulSign p • fSlices I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
            fun x => koszulSign p * ((fSlices I).ofLp J : CConvexGromov.L2Fn n) x := by
        intro J
        filter_upwards [Lp.coeFn_smul (koszulSign p) ((fSlices I).ofLp J)] with x hx
        exact hx
      have hae_J : ∀ J : MultiIdx n (q + 1),
          (((koszulSign p • fSlices I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ)
            =ᵐ[volume.restrict U] fun x => koszulSign p * PQForm.coeff f I J x := by
        intro J
        filter_upwards [ae_restrict_of_ae (hae_smul J),
          PQSlice.pqToL2Slices_coeFn_ae U hU.measurableSet hf_euclid I J] with x hx1 hx2
        rw [hx1, hx2]
      filter_upwards [ae_all_iff.mpr hae_J] with x hx
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      have hks_norm : ‖koszulSign p‖ = 1 := by simp [koszulSign]
      rw [hx J, norm_mul, hks_norm, one_mul]
    have hf_slice_int : ∀ I : MultiIdx n p, IntegrableOn (fun x =>
        (∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2) * Real.exp (-φ x)) U volume := by
      intro I
      have hsum_meas : AEStronglyMeasurable
          (fun x => ∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2)
          (volume.restrict U) := by
        have hterm : ∀ J : MultiIdx n (q + 1), AEStronglyMeasurable
            (fun x => ‖PQForm.coeff f I J x‖ ^ 2) (volume.restrict U) := fun J =>
          ((PiLp.continuous_apply 2 (fun _ => ℂ) (I, J)).comp_aestronglyMeasurable
            hf_l2.1).norm.pow 2
        exact (Finset.aestronglyMeasurable_sum Finset.univ fun J _ => hterm J).congr
          (Filter.Eventually.of_forall fun x => by simp)
      have hmeas_sum : AEStronglyMeasurable (fun x =>
          (∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2) * Real.exp (-φ x))
          (volume.restrict U) :=
        hsum_meas.mul hExp_cont.aestronglyMeasurable
      refine (hf_int.const_mul c₂).mono' hmeas_sum ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      have hsum_nn : 0 ≤ ∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp_le : Real.exp (-φ x) ≤ c₂ := by
        have h1 := hc₂ x (subset_closure hx)
        rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      rw [Real.norm_of_nonneg (mul_nonneg hsum_nn (Real.exp_pos _).le), mul_comm c₂]
      refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (sq_nonneg _)
      rw [FormFiber.norm_sq_eq (f x)]
      exact Finset.single_le_sum
        (f := fun I' : MultiIdx n p => ∑ J : MultiIdx n (q + 1), ‖FormFiber.coeff (f x) I' J‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ I)
    have hf_real_int : IntegrableOn (fun z => ‖f z‖ ^ 2 * Real.exp (-φ z)) U volume := by
      refine (hf_int.const_mul c₂).mono'
        ((hf_l2.1.norm.pow 2).mul hExp_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      have hexp_le : Real.exp (-φ x) ≤ c₂ := by
        have h1 := hc₂ x (subset_closure hx)
        rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), mul_comm c₂]
      exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
    have hsum_rhs :
        (∑ I : MultiIdx n p, ∫ x in U,
          (∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2) * Real.exp (-φ x)) =
          ∫ z in U, ‖f z‖ ^ 2 * Real.exp (-φ z) := by
      rw [← integral_finsetSum Finset.univ fun I _ => hf_slice_int I]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← Finset.sum_mul]
      congr 1
      exact (FormFiber.norm_sq_eq (f z)).symm
    have hRHS_ofReal :
        ENNReal.ofReal (∫ z in U, ‖f z‖ ^ 2 * Real.exp (-φ z)) =
          ∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-(φ z : EReal)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_real_int
        (Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), hexp_eq z]
    rw [hLHS_ofReal, ← hRHS_ofReal, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ε⁻¹)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∑ I : MultiIdx n p, ∫ z in U,
            (∑ K : MultiIdx n q,
              ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
              (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z))
        ≤ ε⁻¹ * ∑ I : MultiIdx n p, ∫ x in U,
            (∑ J : MultiIdx n (q + 1),
              ‖(((koszulSign p • fSlices I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
              Real.exp (-φ x) :=
          by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun I _ => huSlices_bd I
      _ = ε⁻¹ * ∑ I : MultiIdx n p, ∫ x in U,
            (∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2) * Real.exp (-φ x) :=
          congrArg (ε⁻¹ * ·) (Finset.sum_congr rfl fun I _ => hrhs_slice_eq I)
      _ = ε⁻¹ * ∫ z in U, ‖f z‖ ^ 2 * Real.exp (-φ z) := congrArg (ε⁻¹ * ·) hsum_rhs

end Flatness.Weighted
