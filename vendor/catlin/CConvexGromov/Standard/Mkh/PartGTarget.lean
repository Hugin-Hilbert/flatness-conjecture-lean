-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.PartBProfiles
import CConvexGromov.Standard.Mkh.PartGIntegrable

/-!
# Part G: assembly of the Morrey–Kohn–Hörmander inequality

`mkh_assembly` derives the inequality of `thm_18_23` from

* a global defining function `ρ` of `U` (node 13),
* the lower bound for the Levi form of `ρ` on forms in a collar (node 22),
* the decay of the normal component (node 36),
* the vanishing of integrals over shrinking collars (node 14),
* the twisted inequality for the twists `a_L = alpha1 (ρ/L)` (node 37),

by letting `L → 0+`. `mkh_of_le` is the degenerate case `n ≤ q`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n q : ℕ}

/-- If `n ≤ q` there is no multi-index of length `q + 1`, and the induced Hessian vanishes. -/
lemma leviFormForm_eq_zero_of_le (hq : n ≤ q) (φ : Cn n → ℝ) (u : L2Form n (q + 1)) (x : Cn n) :
    leviFormForm φ u x = 0 := by
  have hI : IsEmpty (MultiIdx n (q + 1)) := ⟨fun I => by
    have h := Finset.card_le_univ I.1
    rw [I.2, Fintype.card_fin] at h
    omega⟩
  have h0 : ∀ (η : MultiIdx n (q + 1) → ℂ) (j : Fin n) (K : MultiIdx n q),
      formCoeffExt η j K = 0 := by
    intro η j K
    unfold formCoeffExt
    split_ifs with h
    · rfl
    · exact (hI.false ⟨insert j K.1, by rw [Finset.card_insert_of_notMem h, K.2]⟩).elim
  unfold leviFormForm
  simp [h0]

/-- The degenerate case `n ≤ q` of the Morrey–Kohn–Hörmander inequality: the left-hand side is `0`
and the right-hand side is nonnegative. -/
theorem mkh_of_le (hq : n ≤ q) (U : Set (Cn n)) (φ : Cn n → ℝ) (u : L2Form n (q + 1))
    (du : L2Form n (q + 1 + 1)) (dsu : L2Form n q) :
    (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) ≤
      (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
        ‖((du.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x)) +
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ u K x‖ ^ 2) * Real.exp (-φ x)) := by
  have h0 : (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) = 0 := by
    simp [leviFormForm_eq_zero_of_le hq]
  rw [h0]
  refine add_nonneg (integral_nonneg fun x => ?_) (integral_nonneg fun x => ?_)
  · exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  · exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le

/-- `2 i |Re ∑ z_K conj w_K| ≤ i² ∑ |z_K|² + ∑ |w_K|²`. -/
lemma two_mul_abs_re_sum_le {ι : Type*} [Fintype ι] {i : ℝ} (hi : 0 ≤ i) (z w : ι → ℂ) :
    2 * i * |(∑ K, z K * star (w K)).re| ≤ i ^ 2 * (∑ K, ‖z K‖ ^ 2) + ∑ K, ‖w K‖ ^ 2 := by
  have h1 : |(∑ K, z K * star (w K)).re| ≤ ∑ K, ‖z K‖ * ‖w K‖ := by
    calc |(∑ K, z K * star (w K)).re| ≤ ‖∑ K, z K * star (w K)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ K, ‖z K * star (w K)‖ := norm_sum_le _ _
      _ = ∑ K, ‖z K‖ * ‖w K‖ := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [norm_mul, norm_star]
  calc 2 * i * |(∑ K, z K * star (w K)).re| ≤ 2 * i * ∑ K, ‖z K‖ * ‖w K‖ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ∑ K, 2 * (i * ‖z K‖) * ‖w K‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ => by ring
    _ ≤ ∑ K, (i ^ 2 * ‖z K‖ ^ 2 + ‖w K‖ ^ 2) := by
        refine Finset.sum_le_sum fun K _ => ?_
        nlinarith [sq_nonneg (i * ‖z K‖ - ‖w K‖)]
    _ = i ^ 2 * (∑ K, ‖z K‖ ^ 2) + ∑ K, ‖w K‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- The pointwise estimate of the error terms of the twisted inequality in the collar. -/
lemma twist_error_alg {i p p2 r S Nn Gs Cq Cσ Lρ B sS sN : ℝ} (hi : 0 < i) (hp : p ≤ 0)
    (hpb : -p ≤ Cσ) (hp2 : p2 ≤ Cσ) (hr : 0 ≤ r) (hir : i * r ≤ 1) (hS : 0 ≤ S) (hN : 0 ≤ Nn)
    (hG : 0 ≤ Gs) (hCq : 0 ≤ Cq) (hCσ : 0 ≤ Cσ) (hsS : sS ^ 2 = S) (hsN : sN ^ 2 = Nn)
    (hsS0 : 0 ≤ sS) (hsN0 : 0 ≤ sN) (hLρ : -Cq * (r * S + sS * sN) ≤ Lρ)
    (hB : 2 * i * |B| ≤ i ^ 2 * Nn + Gs) :
    i * p * Lρ + i * (i * p2) * Nn - 2 * (i * p * B) ≤
      (2 * Cσ * Cq + 2 * Cσ) * (S + Gs + i ^ 2 * Nn) := by
  have hiN : 0 ≤ i ^ 2 * Nn := mul_nonneg (sq_nonneg _) hN
  have hQ0 : 0 ≤ Cq * (r * S + sS * sN) :=
    mul_nonneg hCq (add_nonneg (mul_nonneg hr hS) (mul_nonneg hsS0 hsN0))
  have h1 : i * p * Lρ ≤ i * (-p) * (Cq * (r * S + sS * sN)) := by
    have h := mul_le_mul_of_nonpos_left hLρ hp
    have h' := mul_le_mul_of_nonneg_left h hi.le
    calc i * p * Lρ = i * (p * Lρ) := by ring
      _ ≤ i * (p * (-Cq * (r * S + sS * sN))) := h'
      _ = i * (-p) * (Cq * (r * S + sS * sN)) := by ring
  have h2 : i * (-p) * (Cq * (r * S + sS * sN)) ≤ Cσ * (i * (Cq * (r * S + sS * sN))) := by
    have h := mul_le_mul_of_nonneg_right hpb (mul_nonneg hi.le hQ0)
    calc i * (-p) * (Cq * (r * S + sS * sN)) = -p * (i * (Cq * (r * S + sS * sN))) := by ring
      _ ≤ Cσ * (i * (Cq * (r * S + sS * sN))) := h
  have h3a : i * r * S ≤ S := by
    have := mul_le_mul_of_nonneg_right hir hS
    linarith
  have h3b : i * sS * sN ≤ (S + i ^ 2 * Nn) / 2 := by
    rw [← hsS, ← hsN]
    nlinarith [sq_nonneg (sS - i * sN)]
  have h3 : i * (Cq * (r * S + sS * sN)) ≤ Cq * (S + (S + i ^ 2 * Nn) / 2) := by
    calc i * (Cq * (r * S + sS * sN)) = Cq * (i * r * S + i * sS * sN) := by ring
      _ ≤ Cq * (S + (S + i ^ 2 * Nn) / 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h3a h3b) hCq
  have h123 : i * p * Lρ ≤ Cσ * (Cq * (S + (S + i ^ 2 * Nn) / 2)) :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hCσ))
  have h4 : i * (i * p2) * Nn ≤ Cσ * (i ^ 2 * Nn) := by
    have h := mul_le_mul_of_nonneg_right hp2 hiN
    calc i * (i * p2) * Nn = p2 * (i ^ 2 * Nn) := by ring
      _ ≤ Cσ * (i ^ 2 * Nn) := h
  have h5 : -(2 * (i * p * B)) ≤ Cσ * (i ^ 2 * Nn + Gs) := by
    have hB0 : 0 ≤ 2 * i * |B| := by positivity
    have hp0 : 0 ≤ -p := by linarith
    calc -(2 * (i * p * B)) = -p * (2 * i * B) := by ring
      _ ≤ -p * (2 * i * |B|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_abs_self B) (by positivity)) hp0
      _ ≤ Cσ * (2 * i * |B|) := mul_le_mul_of_nonneg_right hpb hB0
      _ ≤ Cσ * (i ^ 2 * Nn + Gs) := mul_le_mul_of_nonneg_left hB hCσ
  have a1 : 0 ≤ Cσ * Cq * S := mul_nonneg (mul_nonneg hCσ hCq) hS
  have a2 : 0 ≤ Cσ * Cq * Gs := mul_nonneg (mul_nonneg hCσ hCq) hG
  have a3 : 0 ≤ Cσ * Cq * (i ^ 2 * Nn) := mul_nonneg (mul_nonneg hCσ hCq) hiN
  have a4 : 0 ≤ Cσ * S := mul_nonneg hCσ hS
  have a5 : 0 ≤ Cσ * Gs := mul_nonneg hCσ hG
  have a6 : 0 ≤ Cσ * (i ^ 2 * Nn) := mul_nonneg hCσ hiN
  nlinarith [h123, h4, h5, a1, a2, a3, a4, a5, a6]

/-- Assembly of the Morrey–Kohn–Hörmander inequality from the collar estimates and the twisted
inequality for the twists `a_L = alpha1 (ρ/L)`, by letting `L → 0+`. -/
theorem mkh_assembly (U : Set (Cn n)) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (ρ : Cn n → ℝ) (hρ : IsDefiningFunction U ρ) (φ : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ)
    (u : L2Form n (q + 1)) (du : L2Form n (q + 1 + 1)) (dsu : L2Form n q)
    (L₀ C₁ : ℝ) (hL₀ : 0 < L₀) (hC₁ : 0 ≤ C₁)
    (hlevi : ∀ x ∈ collar ρ L₀,
      -(((q : ℝ) + 1) * C₁) * (|ρ x| * (∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2) +
          Real.sqrt (∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2) *
            Real.sqrt (∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)) ≤
        leviFormForm ρ u x)
    (hdecay : Tendsto (fun L : ℝ => L⁻¹ ^ 2 *
        ∫ x in collar ρ L, ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hcollar : ∀ h : Cn n → ℝ, IntegrableOn h U volume →
      Tendsto (fun L : ℝ => ∫ x in collar ρ L, |h x|) (𝓝[>] 0) (𝓝 0))
    (key : ∀ L : ℝ, 0 < L →
      (∫ x in U, (alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x -
          leviFormForm (fun y => alpha1 (L⁻¹ * ρ y)) u x) * Real.exp (-φ x)) +
        2 * (∫ x in U, (∑ K : MultiIdx n q,
          dPhiContract (fun y => alpha1 (L⁻¹ * ρ y)) u K x *
            star (frm dsu K x + dPhiContract φ u K x)).re * Real.exp (-φ x)) ≤
      (∫ x in U, alpha1 (L⁻¹ * ρ x) *
          (∑ J : MultiIdx n (q + 1 + 1), ‖frm du J x‖ ^ 2) * Real.exp (-φ x)) +
      (∫ x in U, alpha1 (L⁻¹ * ρ x) *
          (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) *
            Real.exp (-φ x))) :
    (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) ≤
      (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
        ‖((du.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x)) +
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ u K x‖ ^ 2) * Real.exp (-φ x)) := by
  show (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) ≤
      (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1), ‖frm du J x‖ ^ 2) * Real.exp (-φ x)) +
      (∫ x in U, (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) *
        Real.exp (-φ x))
  have hUm : MeasurableSet U := hU.measurableSet
  have hρs : ContDiff ℝ ∞ ρ := hρ.smooth
  have hρd : Differentiable ℝ ρ := hρs.differentiable (by simp)
  have hρ1 : ContDiff ℝ 1 ρ := hρs.of_le (by norm_num)
  have hρ2 : ContDiff ℝ 2 ρ := hρs.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hEc : Continuous (fun x => Real.exp (-φ x)) := Real.continuous_exp.comp hφ.continuous.neg
  have hE0 : ∀ x, 0 ≤ Real.exp (-φ x) := fun x => (Real.exp_pos _).le
  obtain ⟨ME₀, hME₀⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hEc.continuousOn
  set ME : ℝ := max ME₀ 0 with hMEdef
  have hME0 : 0 ≤ ME := le_max_right _ _
  have hME : ∀ x ∈ U, Real.exp (-φ x) ≤ ME := fun x hx =>
    ((le_abs_self _).trans (hME₀ x (subset_closure hx))).trans (le_max_left _ _)
  obtain ⟨Cσ, hCσ0, hCσb⟩ := exists_bound_alpha1
  set Cq : ℝ := ((q : ℝ) + 1) * C₁ with hCqdef
  have hCq0 : 0 ≤ Cq := mul_nonneg (by positivity) hC₁
  set M₀ : ℝ := 2 * Cσ * Cq + 2 * Cσ with hM₀def
  have hM₀0 : 0 ≤ M₀ := by positivity
  -- membership in `L²(U)` and integrability
  have hgφ2 : ∀ K : MultiIdx n q,
      MemLp (fun x => frm dsu K x + dPhiContract φ u K x) 2 (volume.restrict U) := fun K =>
    (memLp_frm_restrict U dsu K).add (memLp_dPhiContract hb hUm hφ1 u K)
  have hN2 : ∀ K : MultiIdx n q, MemLp (dPhiContract ρ u K) 2 (volume.restrict U) := fun K =>
    memLp_dPhiContract hb hUm hρ1 u K
  have hS : IntegrableOn (fun x => ∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2) U volume :=
    integrableOn_sum_norm_sq fun I => memLp_frm_restrict U u I
  have hGs : IntegrableOn (fun x => ∑ K : MultiIdx n q,
      ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) U volume := integrableOn_sum_norm_sq hgφ2
  have hNn : IntegrableOn (fun x => ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) U volume :=
    integrableOn_sum_norm_sq hN2
  have hLφ : IntegrableOn (fun x => leviFormForm φ u x * Real.exp (-φ x)) U volume :=
    integrableOn_mul_cont hb hUm hEc (integrableOn_leviFormForm hb hUm hφ u)
  have hR1 : IntegrableOn (fun x => (∑ J : MultiIdx n (q + 1 + 1), ‖frm du J x‖ ^ 2) *
      Real.exp (-φ x)) U volume :=
    integrableOn_sum_norm_sq_mul hb hUm (fun J => memLp_frm_restrict U du J) hEc
  have hR2 : IntegrableOn (fun x => (∑ K : MultiIdx n q,
      ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) * Real.exp (-φ x)) U volume :=
    integrableOn_sum_norm_sq_mul hb hUm hgφ2 hEc
  -- the twists
  have haLs : ∀ L : ℝ, ContDiff ℝ ∞ (fun y => alpha1 (L⁻¹ * ρ y)) := fun L =>
    contDiff_alpha1.comp (contDiff_const.mul hρs)
  have haLc : ∀ L : ℝ, Continuous (fun y => alpha1 (L⁻¹ * ρ y)) := fun L => (haLs L).continuous
  have hαLs : ∀ L : ℝ, ContDiff ℝ ∞ (fun s : ℝ => alpha1 (L⁻¹ * s)) := fun L =>
    contDiff_alpha1.comp (contDiff_const.mul contDiff_id)
  have hd1 : ∀ L s : ℝ, deriv (fun s => alpha1 (L⁻¹ * s)) s = L⁻¹ * deriv alpha1 (L⁻¹ * s) := by
    intro L s
    have h := deriv_comp_mul_left L⁻¹ alpha1 s
    simpa using h
  have hd2 : ∀ L s : ℝ, deriv (deriv (fun s => alpha1 (L⁻¹ * s))) s =
      L⁻¹ * (L⁻¹ * deriv (deriv alpha1) (L⁻¹ * s)) := by
    intro L s
    have hfun : deriv (fun s => alpha1 (L⁻¹ * s)) = fun s => L⁻¹ * deriv alpha1 (L⁻¹ * s) :=
      funext (hd1 L)
    rw [hfun, deriv_const_mul_field]
    have h := deriv_comp_mul_left L⁻¹ (deriv alpha1) s
    rw [show deriv (fun s => deriv alpha1 (L⁻¹ * s)) s = L⁻¹ * deriv (deriv alpha1) (L⁻¹ * s) by
      simpa using h]
  -- Step A: the twisted inequality with the right-hand side of the target
  have hA : ∀ L : ℝ, 0 < L →
      (∫ x in U, (alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x -
          leviFormForm (fun y => alpha1 (L⁻¹ * ρ y)) u x) * Real.exp (-φ x)) +
        2 * (∫ x in U, (∑ K : MultiIdx n q,
          dPhiContract (fun y => alpha1 (L⁻¹ * ρ y)) u K x *
            star (frm dsu K x + dPhiContract φ u K x)).re * Real.exp (-φ x)) ≤
      (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1), ‖frm du J x‖ ^ 2) * Real.exp (-φ x)) +
      (∫ x in U, (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) *
        Real.exp (-φ x)) := by
    intro L hL
    refine (key L hL).trans (add_le_add ?_ ?_)
    · refine setIntegral_mono_on (integrableOn_weight_sum_norm_sq hb hUm
        (fun J => memLp_frm_restrict U du J) (haLc L) hEc) hR1 hUm fun x _ => ?_
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (alpha1_le_one _)) (hE0 x)
    · refine setIntegral_mono_on (integrableOn_weight_sum_norm_sq hb hUm hgφ2 (haLc L) hEc)
        hR2 hUm fun x _ => ?_
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (alpha1_le_one _)) (hE0 x)
  -- Step B: the error terms live in the collar
  have hcollar_meas : ∀ L : ℝ, MeasurableSet (collar ρ L) := fun L =>
    ((isOpen_lt continuous_const hρs.continuous).inter
      (isOpen_lt hρs.continuous continuous_const)).measurableSet
  have hcollar_sub : ∀ L : ℝ, collar ρ L ⊆ U := fun L x hx => (hρ.mem_iff x).2 hx.2
  have hB : ∀ L : ℝ, 0 < L → L < L₀ →
      (∫ x in U, alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x * Real.exp (-φ x)) ≤
        ((∫ x in U, (∑ J : MultiIdx n (q + 1 + 1), ‖frm du J x‖ ^ 2) * Real.exp (-φ x)) +
          (∫ x in U, (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) *
            Real.exp (-φ x))) +
        ME * M₀ * ((∫ x in collar ρ L, |∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2|) +
          (∫ x in collar ρ L, |∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2|) +
          L⁻¹ ^ 2 * ∫ x in collar ρ L, ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) := by
    intro L hL hLL₀
    have hLi : 0 < L⁻¹ := inv_pos.2 hL
    have haL2 : ContDiff ℝ 2 (fun y => alpha1 (L⁻¹ * ρ y)) :=
      (haLs L).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have haL1 : ContDiff ℝ 1 (fun y => alpha1 (L⁻¹ * ρ y)) := (haLs L).of_le (by norm_num)
    have hαL2 : ContDiff ℝ 2 (fun s : ℝ => alpha1 (L⁻¹ * s)) :=
      (hαLs L).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hαLd : Differentiable ℝ (fun s : ℝ => alpha1 (L⁻¹ * s)) :=
      (hαLs L).differentiable (by simp)
    -- integrability of the three pieces
    have hX1 : IntegrableOn (fun x => (alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x -
        leviFormForm (fun y => alpha1 (L⁻¹ * ρ y)) u x) * Real.exp (-φ x)) U volume :=
      integrableOn_mul_cont hb hUm hEc
        ((integrableOn_cont_mul hb hUm (haLc L) (integrableOn_leviFormForm hb hUm hφ u)).sub
          (integrableOn_leviFormForm hb hUm haL2 u))
    have hX2 : IntegrableOn (fun x => (∑ K : MultiIdx n q,
        dPhiContract (fun y => alpha1 (L⁻¹ * ρ y)) u K x *
          star (frm dsu K x + dPhiContract φ u K x)).re * Real.exp (-φ x)) U volume :=
      integrableOn_re_sum_mul_star_mul hb hUm (fun K => memLp_dPhiContract hb hUm haL1 u K)
        hgφ2 hEc
    have hX3 : IntegrableOn (fun x => alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x *
        Real.exp (-φ x)) U volume := by
      refine (integrableOn_cont_mul hb hUm (haLc L) hLφ).congr (Eventually.of_forall fun x => ?_)
      show _ * (_ * _) = _ * _ * _
      ring
    -- the dominating function of the error
    set Ind : Cn n → ℝ := (collar ρ L).indicator (fun x =>
      M₀ * (|∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2| +
        |∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2| +
        L⁻¹ ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)) with hInd
    have hIndfun : IntegrableOn (fun x =>
        M₀ * (|∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2| +
          |∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2| +
          L⁻¹ ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)) U volume :=
      ((hS.abs.add hGs.abs).add (hNn.const_mul (L⁻¹ ^ 2))).const_mul M₀
    have hIndint : IntegrableOn Ind U volume := hIndfun.indicator (hcollar_meas L)
    have hInd0 : ∀ x, 0 ≤ Ind x := by
      intro x
      rw [hInd]
      refine Set.indicator_nonneg (fun y _ => ?_) x
      have : 0 ≤ L⁻¹ ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K y‖ ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact mul_nonneg hM₀0 (by positivity)
    -- pointwise estimate of the error
    have hpw : ∀ x ∈ U,
        alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x * Real.exp (-φ x) -
          (alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x -
            leviFormForm (fun y => alpha1 (L⁻¹ * ρ y)) u x) * Real.exp (-φ x) -
          2 * ((∑ K : MultiIdx n q, dPhiContract (fun y => alpha1 (L⁻¹ * ρ y)) u K x *
            star (frm dsu K x + dPhiContract φ u K x)).re * Real.exp (-φ x)) ≤ ME * Ind x := by
      intro x hx
      have hneg : ρ x < 0 := (hρ.mem_iff x).1 hx
      have hlev := leviFormForm_comp_real (α := fun s => alpha1 (L⁻¹ * s)) hαL2 hρ2 u x
      rw [hd1 L (ρ x), hd2 L (ρ x)] at hlev
      have hcon : ∀ K : MultiIdx n q, dPhiContract (fun y => alpha1 (L⁻¹ * ρ y)) u K x =
          ((L⁻¹ * deriv alpha1 (L⁻¹ * ρ x) : ℝ) : ℂ) * dPhiContract ρ u K x := by
        intro K
        have h := dPhiContract_comp_real (α := fun s => alpha1 (L⁻¹ * s)) (ρ := ρ) (x := x)
          (hαLd _) (hρd x) u K
        rw [hd1 L (ρ x)] at h
        exact h
      have hre : (∑ K : MultiIdx n q, dPhiContract (fun y => alpha1 (L⁻¹ * ρ y)) u K x *
          star (frm dsu K x + dPhiContract φ u K x)).re =
          L⁻¹ * deriv alpha1 (L⁻¹ * ρ x) * (∑ K : MultiIdx n q, dPhiContract ρ u K x *
            star (frm dsu K x + dPhiContract φ u K x)).re := by
        simp only [hcon, mul_assoc]
        rw [← Finset.mul_sum, Complex.re_ofReal_mul]
        ring
      have hT : alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x * Real.exp (-φ x) -
          (alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x -
            leviFormForm (fun y => alpha1 (L⁻¹ * ρ y)) u x) * Real.exp (-φ x) -
          2 * ((∑ K : MultiIdx n q, dPhiContract (fun y => alpha1 (L⁻¹ * ρ y)) u K x *
            star (frm dsu K x + dPhiContract φ u K x)).re * Real.exp (-φ x)) =
          (L⁻¹ * deriv alpha1 (L⁻¹ * ρ x) * leviFormForm ρ u x +
            L⁻¹ * (L⁻¹ * deriv (deriv alpha1) (L⁻¹ * ρ x)) *
              (∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) -
            2 * (L⁻¹ * deriv alpha1 (L⁻¹ * ρ x) * (∑ K : MultiIdx n q, dPhiContract ρ u K x *
              star (frm dsu K x + dPhiContract φ u K x)).re)) * Real.exp (-φ x) := by
        rw [hre, hlev]
        ring
      rw [hT]
      by_cases hcase : ρ x ≤ -L
      · -- outside the collar the twist is constant
        have h1 : L⁻¹ * ρ x ≤ -1 := by
          have h := mul_le_mul_of_nonneg_left hcase hLi.le
          have h2 : L⁻¹ * (-L) = -1 := by field_simp
          linarith
        rw [deriv_alpha1_eq_zero (Or.inl h1), deriv_deriv_alpha1_eq_zero (Or.inl h1)]
        simp only [mul_zero, zero_mul, add_zero, sub_zero]
        exact mul_nonneg hME0 (hInd0 x)
      · have hlo : -L < ρ x := not_le.1 hcase
        have hxL : x ∈ collar ρ L := ⟨hlo, hneg⟩
        have hxL₀ : x ∈ collar ρ L₀ := ⟨by linarith, hneg⟩
        have hIndx : Ind x = M₀ * (|∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2| +
            |∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2| +
            L⁻¹ ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) := by
          rw [hInd, Set.indicator_of_mem hxL]
        have hS0 : 0 ≤ ∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hN0 : 0 ≤ ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hG0 : 0 ≤ ∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hbds := hCσb (L⁻¹ * ρ x)
        have ht1 : |L⁻¹ * ρ x| ≤ 1 := by
          rw [abs_mul, abs_of_pos hLi, abs_of_neg hneg]
          have h := mul_le_mul_of_nonneg_left (show -ρ x ≤ L by linarith) hLi.le
          have h2 : L⁻¹ * L = 1 := by field_simp
          linarith
        have hpb : -deriv alpha1 (L⁻¹ * ρ x) ≤ Cσ := by
          have h1 := hbds.2.1
          have h2 : Cσ * |L⁻¹ * ρ x| ≤ Cσ := by
            have := mul_le_mul_of_nonneg_left ht1 hCσ0
            linarith
          linarith [neg_abs_le (deriv alpha1 (L⁻¹ * ρ x)), neg_le_abs (deriv alpha1 (L⁻¹ * ρ x))]
        have hp2 : deriv (deriv alpha1) (L⁻¹ * ρ x) ≤ Cσ := (le_abs_self _).trans hbds.2.2
        have hir : L⁻¹ * |ρ x| ≤ 1 := by
          have := ht1
          rwa [abs_mul, abs_of_pos hLi] at this
        have halg := twist_error_alg (i := L⁻¹) (p := deriv alpha1 (L⁻¹ * ρ x))
          (p2 := deriv (deriv alpha1) (L⁻¹ * ρ x)) (r := |ρ x|)
          (S := ∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2)
          (Nn := ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)
          (Gs := ∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2)
          (Cq := Cq) (Cσ := Cσ) (Lρ := leviFormForm ρ u x)
          (B := (∑ K : MultiIdx n q, dPhiContract ρ u K x *
            star (frm dsu K x + dPhiContract φ u K x)).re)
          (sS := Real.sqrt (∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2))
          (sN := Real.sqrt (∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2))
          hLi (deriv_alpha1_nonpos _) hpb hp2 (abs_nonneg _) hir hS0 hN0 hG0 hCq0 hCσ0
          (Real.sq_sqrt hS0) (Real.sq_sqrt hN0) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          (hlevi x hxL₀)
          (two_mul_abs_re_sum_le hLi.le (fun K => dPhiContract ρ u K x)
            (fun K => frm dsu K x + dPhiContract φ u K x))
        rw [hIndx, abs_of_nonneg hS0, abs_of_nonneg hG0]
        have hrhs0 : 0 ≤ M₀ * ((∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2) +
            (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) +
            L⁻¹ ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) :=
          mul_nonneg hM₀0 (add_nonneg (add_nonneg hS0 hG0) (mul_nonneg (sq_nonneg _) hN0))
        calc (L⁻¹ * deriv alpha1 (L⁻¹ * ρ x) * leviFormForm ρ u x +
              L⁻¹ * (L⁻¹ * deriv (deriv alpha1) (L⁻¹ * ρ x)) *
                (∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) -
              2 * (L⁻¹ * deriv alpha1 (L⁻¹ * ρ x) * (∑ K : MultiIdx n q, dPhiContract ρ u K x *
                star (frm dsu K x + dPhiContract φ u K x)).re)) * Real.exp (-φ x)
            ≤ (M₀ * ((∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2) +
              (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) +
              L⁻¹ ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)) * Real.exp (-φ x) :=
              mul_le_mul_of_nonneg_right halg (hE0 x)
          _ ≤ (M₀ * ((∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2) +
              (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) +
              L⁻¹ ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)) * ME :=
              mul_le_mul_of_nonneg_left (hME x hx) hrhs0
          _ = ME * (M₀ * ((∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2) +
              (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) +
              L⁻¹ ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)) := mul_comm _ _
    -- integrate the pointwise estimate
    have hint := setIntegral_mono_on ((hX3.sub hX1).sub (hX2.const_mul 2))
      (hIndint.const_mul ME) hUm hpw
    have hlhs : (∫ x in U, alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x * Real.exp (-φ x) -
          (alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x -
            leviFormForm (fun y => alpha1 (L⁻¹ * ρ y)) u x) * Real.exp (-φ x) -
          2 * ((∑ K : MultiIdx n q, dPhiContract (fun y => alpha1 (L⁻¹ * ρ y)) u K x *
            star (frm dsu K x + dPhiContract φ u K x)).re * Real.exp (-φ x))) =
        (∫ x in U, alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x * Real.exp (-φ x)) -
          (∫ x in U, (alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x -
            leviFormForm (fun y => alpha1 (L⁻¹ * ρ y)) u x) * Real.exp (-φ x)) -
          2 * (∫ x in U, (∑ K : MultiIdx n q,
            dPhiContract (fun y => alpha1 (L⁻¹ * ρ y)) u K x *
              star (frm dsu K x + dPhiContract φ u K x)).re * Real.exp (-φ x)) := by
      refine (integral_sub (hX3.sub hX1) (hX2.const_mul 2)).trans ?_
      exact congrArg₂ (· - ·) (integral_sub hX3 hX1) (integral_const_mul _ _)
    have hrhs : (∫ x in U, ME * Ind x) =
        ME * M₀ * ((∫ x in collar ρ L, |∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2|) +
          (∫ x in collar ρ L, |∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2|) +
          L⁻¹ ^ 2 * ∫ x in collar ρ L, ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) := by
      have hSc : IntegrableOn (fun x => |∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2|)
          (collar ρ L) volume := IntegrableOn.mono_set hS.abs (hcollar_sub L)
      have hGc : IntegrableOn (fun x =>
          |∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2|)
          (collar ρ L) volume := IntegrableOn.mono_set hGs.abs (hcollar_sub L)
      have hNc : IntegrableOn (fun x => ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)
          (collar ρ L) volume := IntegrableOn.mono_set hNn (hcollar_sub L)
      have hSGc : IntegrableOn (fun x => |∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2| +
          |∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2|)
          (collar ρ L) volume := hSc.add hGc
      have hNc' : IntegrableOn (fun x =>
          L⁻¹ ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2)
          (collar ρ L) volume := hNc.const_mul _
      rw [integral_const_mul, hInd, setIntegral_indicator (hcollar_meas L),
        Set.inter_eq_right.2 (hcollar_sub L), integral_const_mul,
        integral_add hSGc hNc', integral_add hSc hGc, integral_const_mul]
      ring
    have hint2 := (hlhs.symm.le.trans hint).trans hrhs.le
    have hAL := hA L hL
    linarith
  -- Step C: the left-hand side converges
  have hC : Tendsto (fun L : ℝ => ∫ x in U, alpha1 (L⁻¹ * ρ x) * leviFormForm φ u x *
        Real.exp (-φ x)) (𝓝[>] 0) (𝓝 (∫ x in U, leviFormForm φ u x * Real.exp (-φ x))) := by
    refine tendsto_setIntegral_of_eventually_eq hUm one_pos
      (G := fun x => |leviFormForm φ u x * Real.exp (-φ x)|) ?_ hLφ.abs ?_ ?_
    · intro L _ _
      refine (integrableOn_cont_mul hb hUm (haLc L) hLφ).aestronglyMeasurable.congr
        (Eventually.of_forall fun x => ?_)
      show _ * (_ * _) = _ * _ * _
      ring
    · intro L _ _ x _
      show |alpha1 (L⁻¹ * ρ x) * _ * _| ≤ |_ * _|
      rw [mul_assoc, abs_mul, abs_of_nonneg (alpha1_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (alpha1_le_one _)
    · intro x hx
      have hneg : ρ x < 0 := (hρ.mem_iff x).1 hx
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < -ρ x by linarith)] with L hL
      have h1 : L⁻¹ * ρ x ≤ -1 := by
        have hLi : 0 < L⁻¹ := inv_pos.2 hL.1
        have h := mul_le_mul_of_nonneg_left (show ρ x ≤ -L by linarith [hL.2]) hLi.le
        have h2 : L⁻¹ * (-L) = -1 := by
          have := hL.1.ne'
          field_simp
        linarith
      show alpha1 (L⁻¹ * ρ x) * _ * _ = _ * _
      rw [alpha1_eq_one h1, one_mul]
  -- Step D: the error tends to zero
  have hD : Tendsto (fun L : ℝ =>
        ((∫ x in U, (∑ J : MultiIdx n (q + 1 + 1), ‖frm du J x‖ ^ 2) * Real.exp (-φ x)) +
          (∫ x in U, (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) *
            Real.exp (-φ x))) +
        ME * M₀ * ((∫ x in collar ρ L, |∑ I : MultiIdx n (q + 1), ‖frm u I x‖ ^ 2|) +
          (∫ x in collar ρ L, |∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2|) +
          L⁻¹ ^ 2 * ∫ x in collar ρ L, ∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2))
      (𝓝[>] 0)
      (𝓝 ((∫ x in U, (∑ J : MultiIdx n (q + 1 + 1), ‖frm du J x‖ ^ 2) * Real.exp (-φ x)) +
          (∫ x in U, (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) *
            Real.exp (-φ x)))) := by
    have h := (((hcollar _ hS).add (hcollar _ hGs)).add hdecay).const_mul (ME * M₀)
    have h' := (tendsto_const_nhds (x := (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
      ‖frm du J x‖ ^ 2) * Real.exp (-φ x)) +
      (∫ x in U, (∑ K : MultiIdx n q, ‖frm dsu K x + dPhiContract φ u K x‖ ^ 2) *
        Real.exp (-φ x)))).add h
    simpa using h'
  refine le_of_tendsto_of_tendsto hC hD ?_
  filter_upwards [Ioo_mem_nhdsGT hL₀] with L hL
  exact hB L hL.1 hL.2

end CConvexGromov.Standard.Mkh
