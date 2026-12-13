import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.PartLCollar
import CConvexGromov.Paper.S18.Lem_18_23_14
import CConvexGromov.Paper.S18.Prop_18_23_21

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- The vector part of `[prop:R-levi-collar]`: if every point `x` of the collar `{-L₀ < ρ < 0}` has a
boundary point at distance at most `C₀ |ρ(x)|`, the Levi form of `ρ` at `x` is bounded below by
`-C₁ (|ρ(x)| |t|² + |t| |∑_j ρ_j(x) t_j|)`. -/
private theorem levi_collar_vec {n : ℕ} (U : Set (Cn n)) (hb : Bornology.IsBounded U)
    (hpc : IsPseudoconvex U) (ρ : Cn n → ℝ) (hρ : IsDefiningFunction U ρ) (L₀ C₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hnear : ∀ x ∈ collar ρ L₀, ∃ p ∈ frontier U, dist x p ≤ C₀ * |ρ x|) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x ∈ collar ρ L₀, ∀ t : Cn n,
      -C₁ * (|ρ x| * ‖t‖ ^ 2 + ‖t‖ * ‖dFormReal ρ x t‖) ≤ leviFormVec ρ x t := by
  have hρ2 : ContDiff ℝ 2 ρ := hρ.smooth.of_le (by norm_cast)
  have hρ3 : ContDiff ℝ 3 ρ := hρ.smooth.of_le (by norm_cast)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ2.fderiv_right (m := 1) (by norm_num)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ρ)) :=
    (hρ3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  obtain ⟨R, hR⟩ := hb.closure.subset_closedBall (0 : Cn n)
  obtain ⟨Λ1, hΛ1, hlip1⟩ := lipschitz_on_closedBall (fderiv ℝ ρ) hd1 R
  obtain ⟨Λ2, hΛ2, hlip2⟩ := lipschitz_on_closedBall (fderiv ℝ (fderiv ℝ ρ)) hd2 R
  obtain ⟨S', hS'⟩ := (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn
    (f := fun y => fderiv ℝ (fderiv ℝ ρ) y) hd2.continuous.continuousOn
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = max S' 0 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; exact le_max_right _ _
  have hS : ∀ y ∈ Metric.closedBall (0 : Cn n) R, ‖fderiv ℝ (fderiv ℝ ρ) y‖ ≤ S := fun y hy => by
    rw [hSdef]; exact (hS' y hy).trans (le_max_left _ _)
  obtain ⟨μ, hμ, hμle⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ p ∈ frontier U, μ ≤ ‖fderiv ℝ ρ p‖ := by
    by_cases hne : (frontier U).Nonempty
    · have hfc : IsCompact (frontier U) :=
        (hb.closure.isCompact_closure).of_isClosed_subset isClosed_frontier
          (by rw [closure_closure]; exact frontier_subset_closure)
      obtain ⟨p₀, hp₀, hmin⟩ := hfc.exists_isMinOn hne hd1.continuous.norm.continuousOn
      exact ⟨‖fderiv ℝ ρ p₀‖, norm_pos_iff.2 (hρ.fderiv_ne p₀ hp₀), fun p hp => hmin hp⟩
    · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
  have hσ : 0 ≤ S / μ := div_nonneg hS0 hμ.le
  refine ⟨4 * (S / μ) + 4 * (S / μ) * Λ1 * C₀ + Λ2 * C₀, by positivity, ?_⟩
  intro x hx t
  obtain ⟨p, hp, hxp⟩ := hnear x hx
  have hxU : x ∈ U := (hρ.mem_iff x).2 hx.2
  have hxR : x ∈ Metric.closedBall (0 : Cn n) R := hR (subset_closure hxU)
  have hpR : p ∈ Metric.closedBall (0 : Cn n) R := hR (frontier_subset_closure hp)
  obtain ⟨t', ht'0, ht'n⟩ := exists_tangent_approx ρ p t (hρ.fderiv_ne p hp)
  have hlevi' : 0 ≤ leviFormVec ρ p t' := prop_18_23_21 U hpc ρ hρ p hp t' ht'0
  have hμp := hμle p hp
  have hGpos : 0 < ‖fderiv ℝ ρ p‖ := lt_of_lt_of_le hμ hμp
  have hcp : ‖dFormReal ρ p t‖ ≤ ‖fderiv ℝ ρ p‖ * ‖t‖ := norm_dFormReal_le ρ p t
  have h1 : ‖t - t'‖ ≤ 2 * ‖t‖ := by
    have h : ‖t - t'‖ * ‖fderiv ℝ ρ p‖ ≤ (2 * ‖t‖) * ‖fderiv ℝ ρ p‖ := by
      rw [ht'n]
      have : 2 * ‖t‖ * ‖fderiv ℝ ρ p‖ = 2 * (‖fderiv ℝ ρ p‖ * ‖t‖) := by ring
      linarith
    exact le_of_mul_le_mul_right h hGpos
  have h2 : ‖t‖ + ‖t'‖ ≤ 4 * ‖t‖ := by
    have h := norm_sub_norm_le t' t
    rw [norm_sub_rev] at h
    linarith
  have h3 : ‖t - t'‖ * μ ≤ 2 * ‖dFormReal ρ p t‖ := by
    rw [← ht'n]; exact mul_le_mul_of_nonneg_left hμp (norm_nonneg _)
  have hdist : ‖x - p‖ ≤ C₀ * |ρ x| := by rw [← dist_eq_norm]; exact hxp
  have h4 : ‖dFormReal ρ p t‖ ≤ ‖dFormReal ρ x t‖ + Λ1 * (C₀ * |ρ x|) * ‖t‖ := by
    have ha := norm_dFormReal_sub_le ρ p x t
    have hb' := hlip1 p hpR x hxR
    rw [norm_sub_rev p x] at hb'
    have hc : ‖dFormReal ρ p t‖ ≤ ‖dFormReal ρ x t‖ + ‖dFormReal ρ p t - dFormReal ρ x t‖ := by
      have h := norm_add_le (dFormReal ρ x t) (dFormReal ρ p t - dFormReal ρ x t)
      rwa [add_sub_cancel] at h
    have hd : ‖fderiv ℝ ρ p - fderiv ℝ ρ x‖ * ‖t‖ ≤ Λ1 * (C₀ * |ρ x|) * ‖t‖ :=
      mul_le_mul_of_nonneg_right (hb'.trans (mul_le_mul_of_nonneg_left hdist hΛ1))
        (norm_nonneg _)
    linarith
  have h5 := (abs_le.1 (abs_leviFormVec_sub_le_of_hessian ρ x p t hρ2.contDiffAt
    hρ2.contDiffAt)).1
  have h6 := (abs_le.1 (abs_leviFormVec_sub_le_vec ρ p t t' hρ2.contDiffAt)).1
  have h7 : ‖fderiv ℝ (fderiv ℝ ρ) x - fderiv ℝ (fderiv ℝ ρ) p‖ ≤ Λ2 * (C₀ * |ρ x|) :=
    (hlip2 x hxR p hpR).trans (mul_le_mul_of_nonneg_left hdist hΛ2)
  have h8 := hS p hpR
  have hρx : 0 ≤ |ρ x| := abs_nonneg _
  have hA : (1 / 2) * ‖fderiv ℝ (fderiv ℝ ρ) x - fderiv ℝ (fderiv ℝ ρ) p‖ * ‖t‖ ^ 2 ≤
      (1 / 2) * (Λ2 * (C₀ * |ρ x|)) * ‖t‖ ^ 2 := by gcongr
  have hB : (1 / 2) * ‖fderiv ℝ (fderiv ℝ ρ) p‖ * ‖t - t'‖ * (‖t‖ + ‖t'‖) ≤
      (1 / 2) * S * ‖t - t'‖ * (4 * ‖t‖) := by gcongr
  have hC : ‖t - t'‖ ≤ 2 * ‖dFormReal ρ p t‖ / μ := by rw [le_div_iff₀ hμ]; exact h3
  have hD : (1 / 2) * S * ‖t - t'‖ * (4 * ‖t‖) ≤
      (1 / 2) * S * (2 * (‖dFormReal ρ x t‖ + Λ1 * (C₀ * |ρ x|) * ‖t‖) / μ) * (4 * ‖t‖) := by
    have hC' : ‖t - t'‖ ≤ 2 * (‖dFormReal ρ x t‖ + Λ1 * (C₀ * |ρ x|) * ‖t‖) / μ :=
      hC.trans (by gcongr)
    gcongr
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = |ρ x| * ‖t‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b : ℝ, b = ‖t‖ * ‖dFormReal ρ x t‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hbb]; positivity
  have hE : (1 / 2) * S * (2 * (‖dFormReal ρ x t‖ + Λ1 * (C₀ * |ρ x|) * ‖t‖) / μ) * (4 * ‖t‖) =
      4 * (S / μ) * b + 4 * (S / μ) * Λ1 * C₀ * a := by rw [ha, hbb]; ring
  have hF : (1 / 2) * (Λ2 * (C₀ * |ρ x|)) * ‖t‖ ^ 2 = (1 / 2) * (Λ2 * C₀ * a) := by rw [ha]; ring
  rw [← ha, ← hbb]
  have p1 : 0 ≤ S / μ * a := mul_nonneg hσ ha0
  have p2 : 0 ≤ S / μ * Λ1 * C₀ * b := by positivity
  have p3 : 0 ≤ Λ2 * C₀ * a := by positivity
  have p4 : 0 ≤ Λ2 * C₀ * b := by positivity
  have hG : -(4 * (S / μ) + 4 * (S / μ) * Λ1 * C₀ + Λ2 * C₀) * (a + b) =
      -(4 * (S / μ * a) + 4 * (S / μ) * b + 4 * (S / μ) * Λ1 * C₀ * a + 4 * (S / μ * Λ1 * C₀ * b) +
        Λ2 * C₀ * a + Λ2 * C₀ * b) := by ring
  rw [hG]
  linarith

/-- `[prop:R-levi-collar]` On a bounded pseudoconvex open set with smooth boundary and global
defining function `ρ`, the Levi form of `ρ` is bounded below in a collar by
`-C (|ρ| |t|² + |t| |∑ ρ_j t_j|)`, and the induced form on `(0,q+1)`-forms by
`-(q+1) C (|ρ| |u|² + |u| |∂ρ ⌟ u|)`. -/
theorem prop_18_23_22 {n : ℕ} (U : Set (Cn n)) (hb : Bornology.IsBounded U)
    (hpc : IsPseudoconvex U) (hs : HasSmoothBoundary U) (ρ : Cn n → ℝ)
    (hρ : IsDefiningFunction U ρ) :
    ∃ L₀ C₁ : ℝ, 0 < L₀ ∧ 0 ≤ C₁ ∧
      (∀ x ∈ collar ρ L₀, ∀ t : Cn n,
        -C₁ * (|ρ x| * ‖t‖ ^ 2 + ‖t‖ * ‖dFormReal ρ x t‖) ≤ leviFormVec ρ x t) ∧
      (∀ (q : ℕ) (u : L2Form n (q + 1)), ∀ x ∈ collar ρ L₀,
        -(((q : ℝ) + 1) * C₁) * (|ρ x| * (∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2) +
            Real.sqrt (∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2) *
              Real.sqrt (∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)) ≤
          leviFormForm ρ u x) := by
  obtain ⟨-, -, -, -, L₀, C₀, hL₀, hC₀, hnear⟩ := lem_18_23_14 U hpc.isOpen hb ρ hρ
  obtain ⟨C₁, hC₁, hvec⟩ := levi_collar_vec U hb hpc ρ hρ L₀ C₀ hC₀ hnear
  refine ⟨L₀, C₁, hL₀, hC₁, hvec, ?_⟩
  intro q u x hx
  obtain ⟨tK, htK⟩ : ∃ tK : MultiIdx n q → Cn n, tK = fun K =>
      WithLp.toLp 2 (fun j => formCoeffExt (fun I => frm u I x) j K) := ⟨_, rfl⟩
  have hlev : leviFormForm ρ u x = ∑ K : MultiIdx n q, leviFormVec ρ x (tK K) := by
    rw [htK]; exact leviFormForm_eq_sum_leviFormVec ρ u x
  have hd : ∀ K : MultiIdx n q, dFormReal ρ x (tK K) = dPhiContract ρ u K x := fun K => by
    rw [htK]; rfl
  have hn : ∀ K : MultiIdx n q,
      ‖tK K‖ ^ 2 = ∑ j : Fin n, ‖formCoeffExt (fun I => frm u I x) j K‖ ^ 2 := fun K => by
    rw [htK, EuclideanSpace.norm_sq_eq]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℝ, Dn = ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hsum : (∑ K : MultiIdx n q, ‖tK K‖ ^ 2) = ((q : ℝ) + 1) * N := by
    simp only [hn]
    rw [hN]
    exact sum_norm_sq_formCoeffExt (fun I => frm u I x)
  have hcs : (∑ K : MultiIdx n q, ‖tK K‖ * ‖dPhiContract ρ u K x‖) ≤
      Real.sqrt (∑ K : MultiIdx n q, ‖tK K‖ ^ 2) * Real.sqrt Dn := by
    rw [hDn]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hq1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
  have hsq : Real.sqrt (((q : ℝ) + 1) * N) ≤ ((q : ℝ) + 1) * Real.sqrt N := by
    rw [Real.sqrt_mul hq1]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left hq1]
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  rw [hsum] at hcs
  have hSig : (∑ K : MultiIdx n q, ‖tK K‖ * ‖dPhiContract ρ u K x‖) ≤
      ((q : ℝ) + 1) * (Real.sqrt N * Real.sqrt Dn) := by
    have h := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg Dn)
    have e : ((q : ℝ) + 1) * Real.sqrt N * Real.sqrt Dn =
        ((q : ℝ) + 1) * (Real.sqrt N * Real.sqrt Dn) := by ring
    linarith
  have hSig' := mul_le_mul_of_nonneg_left hSig hC₁
  rw [← hN, ← hDn, hlev]
  calc -(((q : ℝ) + 1) * C₁) * (|ρ x| * N + Real.sqrt N * Real.sqrt Dn)
      ≤ -C₁ * (|ρ x| * (∑ K : MultiIdx n q, ‖tK K‖ ^ 2) +
          ∑ K : MultiIdx n q, ‖tK K‖ * ‖dPhiContract ρ u K x‖) := by
        rw [hsum]
        have e1 : -(((q : ℝ) + 1) * C₁) * (|ρ x| * N + Real.sqrt N * Real.sqrt Dn) =
            -C₁ * (|ρ x| * (((q : ℝ) + 1) * N)) -
              C₁ * (((q : ℝ) + 1) * (Real.sqrt N * Real.sqrt Dn)) := by ring
        have e2 : -C₁ * (|ρ x| * (((q : ℝ) + 1) * N) +
            ∑ K : MultiIdx n q, ‖tK K‖ * ‖dPhiContract ρ u K x‖) =
            -C₁ * (|ρ x| * (((q : ℝ) + 1) * N)) -
              C₁ * ∑ K : MultiIdx n q, ‖tK K‖ * ‖dPhiContract ρ u K x‖ := by ring
        rw [e1, e2]
        linarith
    _ = ∑ K : MultiIdx n q,
          -C₁ * (|ρ x| * ‖tK K‖ ^ 2 + ‖tK K‖ * ‖dFormReal ρ x (tK K)‖) := by
        simp only [hd]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ ∑ K : MultiIdx n q, leviFormVec ρ x (tK K) :=
        Finset.sum_le_sum (fun K _ => hvec x hx (tK K))

end CConvexGromov.Paper
