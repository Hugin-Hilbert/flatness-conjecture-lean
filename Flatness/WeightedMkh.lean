import Flatness.WeightedLevi
import Catlin.Standard.DbarTheory.Hormander.WeightedMkh

/-!
The weighted Morrey–Kohn–Hörmander estimate with a free radial exponent.

Adapted from amardeepsarkar/Catlin, revision a16484131ef24b85ad0f112e63dedbd46e4afaa6,
Apache-2.0 (vendor/catlin/Catlin/LICENSE), to allow an arbitrary positive exponent.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open MeasureTheory Catlin Catlin.Standard.DbarTheory.Hormander
open Catlin.Standard.DbarTheory.Hormander.WeightedMkh

namespace Flatness.Weighted

/-- The lower bound for the Hessian after the weight change. The
attenuation by one power of the radial factor in each Cauchy–Schwarz
term is independent of ε. -/
def Curvature {n : ℕ} (U : Set (Cn n)) (ε : ℝ) (φ : Cn n → ℝ) (q : ℕ) : Prop :=
  ∀ (v : CConvexGromov.L2Form n (q + 1)) ⦃x : Cn n⦄, x ∈ U →
    ε * ((q : ℝ) + 1) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
      (∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤
      CConvexGromov.leviFormForm (fun z => φ z + 2 * Real.log (1 + ‖z‖ ^ 2)) v x

theorem curvature_adjusted {n : ℕ} {U : Set (Cn n)} {ε : ℝ} (he : 0 < ε)
    {φ : Cn n → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hpsh : ∀ x ∈ U, ∀ ξ : Cn n, 0 ≤ CConvexGromov.leviFormVec φ x ξ) (q : ℕ) :
    Curvature U ε (fun z => φ z - correction ε z) q := by
  intro v x hx
  have h₂ : ContDiff ℝ 2 (fun z => (2/ε)*φ z) := contDiff_const.mul hφ
  have hpos : ∀ z ∈ U, ∀ ξ : Cn n,
      0 ≤ CConvexGromov.leviFormVec (fun y => (2/ε)*φ y) z ξ := by
    intro z hz ξ
    rw [leviFormVec_scale]
    exact mul_nonneg (by positivity) (hpsh z hz ξ)
  have hb := leviFormForm_add_two_mul_log h₂ hpos v hx
  rw [leviFormForm_adjusted he]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hb (by positivity))

/-- The coercivity constant is ε(q+1) for the corrected input weight. -/
theorem weighted_mkh {n q : ℕ} {ε : ℝ} (he : 0 < ε) {U : Set (Cn n)} (hb : Bornology.IsBounded U)
    (hpc : CConvexGromov.IsPseudoconvex U) (hs : CConvexGromov.HasSmoothBoundary U)
    {φ₀ : Cn n → ℝ} (hφ₀ : ContDiff ℝ 2 φ₀)
    (hcurv : Curvature U ε φ₀ q)
    {v : CConvexGromov.L2Form n (q + 1)} {dv : CConvexGromov.L2Form n (q + 1 + 1)}
    {h : CConvexGromov.L2Form n q}
    (hv_supp : CConvexGromov.SupportedIn U v)
    (hdv : CConvexGromov.IsDbar U v dv)
    (hh : IsWeightedDbarStar U (fun z => φ₀ z + 2 * Real.log (1 + ‖z‖ ^ 2)) v h) :
    ε * ((q : ℝ) + 1) *
      (∫ x in U, (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        (∑ I : MultiIdx n (q + 1),
          ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        Real.exp (-(φ₀ x + 2 * Real.log (1 + ‖x‖ ^ 2)))) ≤
      (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
        ‖((dv.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        Real.exp (-(φ₀ x + 2 * Real.log (1 + ‖x‖ ^ 2)))) +
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((h.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        Real.exp (-(φ₀ x + 2 * Real.log (1 + ‖x‖ ^ 2)))) := by
  let ψ : Cn n → ℝ := fun z => φ₀ z + 2 * Real.log (1 + ‖z‖ ^ 2)
  have hψ : ContDiff ℝ 2 ψ := by
    refine hφ₀.add (contDiff_const.mul ?_)
    refine (contDiff_const.add (contDiff_norm_sq ℝ (n := 2))).log fun z => ?_
    positivity
  have hU : IsOpen U := hpc.1
  let dsu := h - dPhiContractForm U hU hb hψ v
  have hdsu : CConvexGromov.IsDbarStar U v dsu :=
    (isWeightedDbarStar_iff_isDbarStar hU hb hψ hv_supp hh.1).mp hh
  have hv_inV : CConvexGromov.InV U v := ⟨hv_supp, ⟨dv, hdv⟩, ⟨dsu, hdsu⟩⟩
  have hmkh := CConvexGromov.Cited.morreyKohnHormander U hb hpc hs ψ hψ v dv dsu hv_inV hdv hdsu
  have h_rhs2 :
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((dsu.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x +
          CConvexGromov.dPhiContract ψ v K x‖ ^ 2) * Real.exp (-ψ x)) =
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((h.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) := by
    refine setIntegral_congr_ae hU.measurableSet ?_
    have hae : ∀ K : MultiIdx n q,
        ((dsu.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
          fun x => ((h.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x -
            ((dPhiContractForm U hU hb hψ v).ofLp K : Cn n → ℂ) x := fun K =>
      Lp.coeFn_sub (h.ofLp K) ((dPhiContractForm U hU hb hψ v).ofLp K)
    have hcoe : ∀ K : MultiIdx n q,
        ((dPhiContractForm U hU hb hψ v).ofLp K : Cn n → ℂ) =ᵐ[volume]
          U.indicator (fun x => CConvexGromov.dPhiContract ψ v K x) := fun K =>
      coeFn_dPhiContractForm hU hb hψ v K
    filter_upwards [ae_all_iff.mpr hae, ae_all_iff.mpr hcoe] with x hx_sub hx_coe hxU
    congr 1
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [hx_sub K, hx_coe K, Set.indicator_of_mem hxU, sub_add_cancel]
  have hK_comp : IsCompact (closure U) :=
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded hb
  have hint_lhs : IntegrableOn (fun x =>
      ε * ((q : ℝ) + 1) * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        (∑ I : MultiIdx n (q + 1),
          ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        Real.exp (-ψ x))) U volume := by
    have hw_cont : Continuous fun x : Cn n =>
        ε * ((q : ℝ) + 1) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-ψ x) := by
      refine (continuous_const.mul ?_).mul (Real.continuous_exp.comp hψ.continuous.neg)
      exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x =>
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
    obtain ⟨Cw, _, hCw⟩ :=
      Catlin.Standard.Calculus.CompactBounded.exists_pos_bound_of_continuous hK_comp hw_cont
    have hv_int : Integrable (fun x => ∑ I : MultiIdx n (q + 1),
        ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) (volume.restrict U) := by
      refine integrable_finsetSum Finset.univ fun I _ => ?_
      exact ((memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (v.ofLp I))).mp (Lp.memLp (v.ofLp I))).integrableOn
    have hmeas : AEStronglyMeasurable (fun x =>
        ε * ((q : ℝ) + 1) * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
          (∑ I : MultiIdx n (q + 1),
            ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
          Real.exp (-ψ x))) (volume.restrict U) :=
      (hw_cont.aestronglyMeasurable.mul hv_int.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    refine (hv_int.const_mul Cw).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hxU
    have hrew : ε * ((q : ℝ) + 1) * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        (∑ I : MultiIdx n (q + 1),
          ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) =
        (ε * ((q : ℝ) + 1) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-ψ x)) *
          ∑ I : MultiIdx n (q + 1),
            ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by ring
    rw [hrew, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    have hsum_nn : 0 ≤ ∑ I : MultiIdx n (q + 1),
        ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbx : ε * ((q : ℝ) + 1) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-ψ x) ≤ Cw := by
      have h1 := hCw x (subset_closure hxU)
      rwa [Real.norm_of_nonneg (by positivity)] at h1
    exact mul_le_mul_of_nonneg_right hbx hsum_nn
  have hint_levi : IntegrableOn (fun x =>
      CConvexGromov.leviFormForm ψ v x * Real.exp (-ψ x)) U volume := by
    unfold CConvexGromov.leviFormForm
    simp_rw [Finset.sum_mul]
    refine integrable_finsetSum Finset.univ fun K _ =>
      integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ => ?_
    have hψ_c : ContDiff ℝ 2 (cplx ψ) := Complex.ofRealCLM.contDiff.comp hψ
    have hdd_cont : Continuous (CConvexGromov.ddbarTest ψ j k) :=
      (CConvexGromov.contDiff_dPartial
        (CConvexGromov.contDiff_dbarPartial hψ_c (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) k)
        (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1) j).continuous
    have he_cont : Continuous fun x : Cn n => CConvexGromov.ddbarTest ψ j k x * (Real.exp (-ψ x) : ℂ) :=
      hdd_cont.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hψ.continuous.neg))
    obtain ⟨Cd, hCd_pos, hCd⟩ :=
      Catlin.Standard.Calculus.CompactBounded.exists_pos_bound_of_continuous hK_comp he_cont
    have hcoeff_memLp : ∀ (i : Fin n), MemLp (fun x =>
        CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) i K) 2 volume := fun i => by
      by_cases hi : i ∈ K.1
      · have h0 : (fun x => CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) i K) = 0 := by
          ext x; simp [CConvexGromov.formCoeffExt_of_mem _ hi]
        rw [h0]
        exact MemLp.zero
      · have h1 : (fun x => CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) i K) =
            fun x => wedgeSign K.1 i *
              ((v.ofLp ⟨insert i K.1, by rw [Finset.card_insert_of_notMem hi, K.2]⟩ :
                CConvexGromov.L2Fn n) : Cn n → ℂ) x := by
          ext x; exact CConvexGromov.formCoeffExt_of_notMem _ hi
        rw [h1]
        exact (Lp.memLp _).const_mul _
    have hsq_int : Integrable (fun x =>
        ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K‖ ^ 2 +
        ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K‖ ^ 2)
        (volume.restrict U) :=
      ((memLp_two_iff_integrable_sq_norm (hcoeff_memLp j).aestronglyMeasurable).mp
        (hcoeff_memLp j) |>.add
        ((memLp_two_iff_integrable_sq_norm (hcoeff_memLp k).aestronglyMeasurable).mp
          (hcoeff_memLp k))).integrableOn
    have hmeas : AEStronglyMeasurable (fun x =>
        (CConvexGromov.ddbarTest ψ j k x *
          CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K *
          star (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K)).re *
          Real.exp (-ψ x)) (volume.restrict U) := by
      refine (Complex.continuous_re.comp_aestronglyMeasurable ?_).mul
        (Real.continuous_exp.comp hψ.continuous.neg).aestronglyMeasurable
      exact (hdd_cont.aestronglyMeasurable.mul
        (hcoeff_memLp j).aestronglyMeasurable.restrict).mul
        (continuous_star.comp_aestronglyMeasurable
          (hcoeff_memLp k).aestronglyMeasurable.restrict)
    refine (hsq_int.const_mul Cd).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hxU
    have hre_eq :
        (CConvexGromov.ddbarTest ψ j k x *
          CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K *
          star (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K)).re *
          Real.exp (-ψ x) =
        ((CConvexGromov.ddbarTest ψ j k x * (Real.exp (-ψ x) : ℂ)) *
          (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K *
          star (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K))).re := by
      rw [← Complex.re_mul_ofReal]
      congr 1
      ring
    rw [hre_eq, Real.norm_eq_abs]
    have hle1 : |(CConvexGromov.ddbarTest ψ j k x * (Real.exp (-ψ x) : ℂ) *
        (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K *
          star (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K))).re| ≤
        ‖CConvexGromov.ddbarTest ψ j k x * (Real.exp (-ψ x) : ℂ) *
          (CConvexGromov.formCoeffExt
              (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K *
            star (CConvexGromov.formCoeffExt
              (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K))‖ :=
      Complex.abs_re_le_norm _
    refine hle1.trans ?_
    rw [norm_mul, norm_mul (CConvexGromov.formCoeffExt _ j K), norm_star]
    have h1 := hCd x (subset_closure hxU)
    have h2 : ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K‖ *
        ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K‖ ≤
        ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K‖ ^ 2 +
        ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K‖ ^ 2 := by
      nlinarith [sq_nonneg
        (‖CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K‖ -
         ‖CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K‖)]
    exact mul_le_mul h1 h2 (by positivity) hCd_pos.le
  have hlhs_le :
      ε * ((q : ℝ) + 1) *
        (∫ x in U, (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
          (∑ I : MultiIdx n (q + 1),
            ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
          Real.exp (-ψ x)) ≤
      ∫ x in U, CConvexGromov.leviFormForm ψ v x * Real.exp (-ψ x) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_lhs hint_levi hU.measurableSet ?_
    intro x hx
    have hlevi := hcurv v hx
    have hmul := mul_le_mul_of_nonneg_right hlevi (Real.exp_pos (-ψ x)).le
    dsimp only [ψ] at hmul ⊢
    simpa only [mul_assoc] using hmul
  rw [← h_rhs2]
  exact hlhs_le.trans hmkh

end Flatness.Weighted
