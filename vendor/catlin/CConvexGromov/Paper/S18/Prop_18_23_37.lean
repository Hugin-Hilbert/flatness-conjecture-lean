-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.PartBProfiles
import CConvexGromov.Standard.Mkh.PartGIntegrable
import CConvexGromov.Paper.S18.Prop_18_23_10
import CConvexGromov.Paper.S18.Lem_18_23_14

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

section Pointwise

variable {ι : Type*} [Fintype ι]

/-- One term of the cross term of the twisted inequality for `χu`: with `∂a ⌟ u = p N`,
`∂χ ⌟ u = t N` and `χ = c`. -/
lemma re_cut_term (c t p : ℝ) (z w : ℂ) :
    ((c : ℂ) * ((p : ℂ) * z) * star ((c : ℂ) * w - (t : ℂ) * z)).re =
      c ^ 2 * (((p : ℂ) * z) * star w).re - c * t * p * ‖z‖ ^ 2 := by
  have hz : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  rw [hz]
  simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma abs_cut_cross_le {c t p e B : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he : 0 ≤ e)
    (hB : |p| * |t| ≤ B) (N G : ι → ℂ) :
    |(∑ K, (c : ℂ) * ((p : ℂ) * N K) * star ((c : ℂ) * G K - (t : ℂ) * N K)).re * e| ≤
      |(∑ K, ((p : ℂ) * N K) * star (G K)).re * e| + B * ((∑ K, ‖N K‖ ^ 2) * e) := by
  have hsum : (∑ K, (c : ℂ) * ((p : ℂ) * N K) * star ((c : ℂ) * G K - (t : ℂ) * N K)).re =
      c ^ 2 * (∑ K, ((p : ℂ) * N K) * star (G K)).re - c * t * p * ∑ K, ‖N K‖ ^ 2 := by
    rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun K _ => re_cut_term c t p (N K) (G K)
  rw [hsum]
  set X := (∑ K, ((p : ℂ) * N K) * star (G K)).re with hX
  set S := ∑ K, ‖N K‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSe : 0 ≤ S * e := mul_nonneg hS0 he
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have h1 : |c ^ 2 * X * e| ≤ |X * e| := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg c)]
    exact mul_le_of_le_one_left (abs_nonneg _) hc2
  have h2 : |c * t * p * S * e| ≤ B * (S * e) := by
    have h : |c * t * p * S * e| = c * (|p| * |t|) * (S * e) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hS0,
        abs_of_nonneg he]
      ring
    rw [h]
    have hpt : 0 ≤ |p| * |t| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc c * (|p| * |t|) * (S * e) ≤ 1 * B * (S * e) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc1 hB hpt zero_le_one) hSe
      _ = B * (S * e) := by ring
  calc |(c ^ 2 * X - c * t * p * S) * e| = |c ^ 2 * X * e - c * t * p * S * e| := by ring_nf
    _ ≤ |c ^ 2 * X * e| + |c * t * p * S * e| := abs_sub _ _
    _ ≤ |X * e| + B * (S * e) := add_le_add h1 h2

lemma norm_sq_cut_add_le {c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (F W : ℂ) :
    ‖(c : ℂ) * F + (t : ℂ) * W‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 + 2 * (t ^ 2 * ‖W‖ ^ 2) := by
  have h1 : ‖(c : ℂ) * F + (t : ℂ) * W‖ ≤ ‖F‖ + |t| * ‖W‖ := by
    calc ‖(c : ℂ) * F + (t : ℂ) * W‖ ≤ ‖(c : ℂ) * F‖ + ‖(t : ℂ) * W‖ := norm_add_le _ _
      _ = c * ‖F‖ + |t| * ‖W‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg hc0]
      _ ≤ ‖F‖ + |t| * ‖W‖ := by nlinarith [norm_nonneg F]
  have h2 : ‖(c : ℂ) * F + (t : ℂ) * W‖ ^ 2 ≤ (‖F‖ + |t| * ‖W‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (|t| * ‖W‖) ^ 2 = t ^ 2 * ‖W‖ ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (‖F‖ - |t| * ‖W‖)]

lemma abs_cut_sq_le {c t aa e B : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 ≤ aa) (he : 0 ≤ e)
    (hB : aa * t ^ 2 ≤ B) (F W : ι → ℂ) :
    |aa * (∑ J, ‖(c : ℂ) * F J + (t : ℂ) * W J‖ ^ 2) * e| ≤
      2 * (aa * (∑ J, ‖F J‖ ^ 2) * e) + 2 * B * ((∑ J, ‖W J‖ ^ 2) * e) := by
  have hnn : 0 ≤ aa * (∑ J, ‖(c : ℂ) * F J + (t : ℂ) * W J‖ ^ 2) * e :=
    mul_nonneg (mul_nonneg ha (Finset.sum_nonneg fun _ _ => sq_nonneg _)) he
  rw [abs_of_nonneg hnn]
  have hsum : (∑ J, ‖(c : ℂ) * F J + (t : ℂ) * W J‖ ^ 2) ≤
      2 * (∑ J, ‖F J‖ ^ 2) + 2 * (t ^ 2 * ∑ J, ‖W J‖ ^ 2) := by
    calc (∑ J, ‖(c : ℂ) * F J + (t : ℂ) * W J‖ ^ 2)
        ≤ ∑ J, (2 * ‖F J‖ ^ 2 + 2 * (t ^ 2 * ‖W J‖ ^ 2)) :=
          Finset.sum_le_sum fun J _ => norm_sq_cut_add_le hc0 hc1 (F J) (W J)
      _ = 2 * (∑ J, ‖F J‖ ^ 2) + 2 * (t ^ 2 * ∑ J, ‖W J‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  set SF := ∑ J, ‖F J‖ ^ 2 with hSF
  set SW := ∑ J, ‖W J‖ ^ 2 with hSW
  have hSW0 : 0 ≤ SW := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSWe : 0 ≤ SW * e := mul_nonneg hSW0 he
  calc aa * (∑ J, ‖(c : ℂ) * F J + (t : ℂ) * W J‖ ^ 2) * e
      ≤ aa * (2 * SF + 2 * (t ^ 2 * SW)) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum ha) he
    _ = 2 * (aa * SF * e) + 2 * (aa * t ^ 2) * (SW * e) := by ring
    _ ≤ 2 * (aa * SF * e) + 2 * B * (SW * e) := by
        have := mul_le_mul_of_nonneg_right hB hSWe
        linarith

lemma abs_cut_sq_sub_le {c t aa e B : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 ≤ aa) (he : 0 ≤ e)
    (hB : aa * t ^ 2 ≤ B) (G N : ι → ℂ) :
    |aa * (∑ K, ‖(c : ℂ) * G K - (t : ℂ) * N K‖ ^ 2) * e| ≤
      2 * (aa * (∑ K, ‖G K‖ ^ 2) * e) + 2 * B * ((∑ K, ‖N K‖ ^ 2) * e) := by
  have h := abs_cut_sq_le (t := -t) (B := B) hc0 hc1 ha he (by rw [neg_sq]; exact hB) G N
  have hrw : ∀ K, (c : ℂ) * G K - (t : ℂ) * N K = (c : ℂ) * G K + ((-t : ℝ) : ℂ) * N K :=
    fun K => by push_cast; ring
  simp only [hrw]
  exact h

end Pointwise

/-- Dominated convergence for the cut-off integrals: integrands vanishing outside `U`, dominated on
`U`, and eventually constant in `δ` at each point of `U`. -/
lemma tendsto_integral_cutoff {n : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U)
    {F : ℝ → Cn n → ℝ} {Flim G : Cn n → ℝ}
    (h0 : ∀ δ, 0 < δ → δ < 1 → ∀ x, x ∉ U → F δ x = 0)
    (hm : ∀ δ, 0 < δ → δ < 1 → AEStronglyMeasurable (F δ) (volume.restrict U))
    (hG : IntegrableOn G U volume)
    (hbd : ∀ δ, 0 < δ → δ < 1 → ∀ x ∈ U, |F δ x| ≤ G x)
    (hlim : ∀ x ∈ U, ∀ᶠ δ in 𝓝[>] (0 : ℝ), F δ x = Flim x) :
    Tendsto (fun δ => ∫ x, F δ x) (𝓝[>] 0) (𝓝 (∫ x in U, Flim x)) := by
  refine (tendsto_setIntegral_of_eventually_eq hU one_pos hm hG hbd hlim).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with δ hδ
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (h0 δ hδ.1 hδ.2)

/-- `[prop:R-twisted-domain]` The twisted inequality on `U` for a twist `a = α ∘ ρ` vanishing to
second order on the boundary (`|α(s)| ≤ C s²`, `|α'(s)| ≤ C |s|` on `[-1,0]`), for `u` with
`∂̄u = f` and `ϑu = g` weakly on `U`. No boundary condition is assumed and no boundary integral
appears. Here `g_φ = g + ∂φ ⌟ u`. -/
theorem prop_18_23_37 {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (ρ : Cn n → ℝ) (hρ : IsDefiningFunction U ρ) (φ : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ)
    (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1)) (g : L2Form n q)
    (hu : SupportedIn U u) (hf : IsDbar U u f) (hg : IsWeakTheta U u g)
    (α : ℝ → ℝ) (hα : ContDiff ℝ ∞ α) (hα0 : ∀ s, 0 ≤ α s) (C : ℝ)
    (hα1 : ∀ s ∈ Set.Icc (-1 : ℝ) 0, |α s| ≤ C * s ^ 2)
    (hα2 : ∀ s ∈ Set.Icc (-1 : ℝ) 0, |deriv α s| ≤ C * |s|) :
    (∫ x in U, (α (ρ x) * leviFormForm φ u x - leviFormForm (fun y => α (ρ y)) u x) *
        Real.exp (-φ x)) +
      2 * (∫ x in U, (∑ K : MultiIdx n q, dPhiContract (fun y => α (ρ y)) u K x *
          star (frm g K x + dPhiContract φ u K x)).re * Real.exp (-φ x)) ≤
    (∫ x in U, α (ρ x) * (∑ J : MultiIdx n (q + 1 + 1), ‖frm f J x‖ ^ 2) * Real.exp (-φ x)) +
    (∫ x in U, α (ρ x) * (∑ K : MultiIdx n q, ‖frm g K x + dPhiContract φ u K x‖ ^ 2) *
        Real.exp (-φ x)) := by
  have hUm : MeasurableSet U := hU.measurableSet
  have hρs : ContDiff ℝ ∞ ρ := hρ.smooth
  have hρd : Differentiable ℝ ρ := hρs.differentiable (by simp)
  have hρ1 : ContDiff ℝ 1 ρ := hρs.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hαd : Differentiable ℝ α := hα.differentiable (by simp)
  have ha : ContDiff ℝ ∞ (fun y => α (ρ y)) := hα.comp hρs
  have ha2 : ContDiff ℝ 2 (fun y => α (ρ y)) :=
    ha.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have ha1 : ContDiff ℝ 1 (fun y => α (ρ y)) := ha.of_le (by norm_num)
  have hC0 : 0 ≤ C := by
    have h := hα1 (-1) ⟨le_rfl, by norm_num⟩
    have h' : |α (-1)| ≤ C := by simpa using h
    exact (abs_nonneg _).trans h'
  obtain ⟨Cσ, hCσ0, hCσ⟩ := exists_bound_deriv_cutTheta
  have hEc : Continuous (fun x => Real.exp (-φ x)) := Real.continuous_exp.comp hφ.continuous.neg
  have hE0 : ∀ x, 0 ≤ Real.exp (-φ x) := fun x => (Real.exp_pos _).le
  have hac : Continuous (fun x => α (ρ x)) := ha.continuous
  -- membership in `L²(U)`
  have hgφ2 : ∀ K : MultiIdx n q,
      MemLp (fun x => frm g K x + dPhiContract φ u K x) 2 (volume.restrict U) := fun K =>
    (memLp_frm_restrict U g K).add (memLp_dPhiContract hb hUm hφ1 u K)
  have hN2 : ∀ K : MultiIdx n q, MemLp (dPhiContract ρ u K) 2 (volume.restrict U) := fun K =>
    memLp_dPhiContract hb hUm hρ1 u K
  have hW2 : ∀ J : MultiIdx n (q + 1 + 1), MemLp (wedgeC ρ (frm u) J) 2 (volume.restrict U) :=
    fun J => memLp_wedgeC hb hUm hρ1 u J
  have hf2 : ∀ J : MultiIdx n (q + 1 + 1), MemLp (frm f J) 2 (volume.restrict U) := fun J =>
    memLp_frm_restrict U f J
  have hda2 : ∀ K : MultiIdx n q,
      MemLp (dPhiContract (fun y => α (ρ y)) u K) 2 (volume.restrict U) := fun K =>
    memLp_dPhiContract hb hUm ha1 u K
  -- integrability of the limit integrands and of the bounds
  have hI1 : IntegrableOn (fun x => (α (ρ x) * leviFormForm φ u x -
      leviFormForm (fun y => α (ρ y)) u x) * Real.exp (-φ x)) U volume :=
    integrableOn_mul_cont hb hUm hEc
      ((integrableOn_cont_mul hb hUm hac (integrableOn_leviFormForm hb hUm hφ u)).sub
        (integrableOn_leviFormForm hb hUm ha2 u))
  have hI2 : IntegrableOn (fun x => (∑ K : MultiIdx n q, dPhiContract (fun y => α (ρ y)) u K x *
      star (frm g K x + dPhiContract φ u K x)).re * Real.exp (-φ x)) U volume :=
    integrableOn_re_sum_mul_star_mul hb hUm hda2 hgφ2 hEc
  have hI3 : IntegrableOn (fun x => α (ρ x) * (∑ J : MultiIdx n (q + 1 + 1), ‖frm f J x‖ ^ 2) *
      Real.exp (-φ x)) U volume :=
    integrableOn_weight_sum_norm_sq hb hUm hf2 hac hEc
  have hI4 : IntegrableOn (fun x => α (ρ x) *
      (∑ K : MultiIdx n q, ‖frm g K x + dPhiContract φ u K x‖ ^ 2) * Real.exp (-φ x)) U volume :=
    integrableOn_weight_sum_norm_sq hb hUm hgφ2 hac hEc
  have hBN : IntegrableOn (fun x => (∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) *
      Real.exp (-φ x)) U volume :=
    integrableOn_sum_norm_sq_mul hb hUm hN2 hEc
  have hBW : IntegrableOn (fun x => (∑ J : MultiIdx n (q + 1 + 1), ‖wedgeC ρ (frm u) J x‖ ^ 2) *
      Real.exp (-φ x)) U volume :=
    integrableOn_sum_norm_sq_mul hb hUm hW2 hEc
  -- the cut-off `χ_δ = cutTheta (ρ/δ)`
  have hcomp : ∀ L : ℝ, 0 < L → IsCompact {x : Cn n | ρ x ≤ -L} := (lem_18_23_14 U hU hb ρ hρ).1
  have hχs : ∀ δ : ℝ, ContDiff ℝ ∞ (fun x => cutTheta (δ⁻¹ * ρ x)) := fun δ =>
    contDiff_cutTheta.comp (contDiff_const.mul hρs)
  have hχ1 : ∀ δ : ℝ, ContDiff ℝ 1 (fun x => cutTheta (δ⁻¹ * ρ x)) := fun δ =>
    (hχs δ).of_le (by norm_num)
  have hχc : ∀ δ : ℝ, Continuous (fun x => cutTheta (δ⁻¹ * ρ x)) := fun δ => (hχs δ).continuous
  have hreg1 : ∀ δ : ℝ, 0 < δ → ∀ x, ρ x ≤ -δ →
      cutTheta (δ⁻¹ * ρ x) = 1 ∧ deriv cutTheta (δ⁻¹ * ρ x) = 0 := by
    intro δ hδ x hx
    have h1 : δ⁻¹ * ρ x ≤ δ⁻¹ * (-δ) := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hδ.le)
    have h2 : δ⁻¹ * (-δ) = -1 := by field_simp
    have h3 : δ⁻¹ * ρ x ≤ -1 := by linarith
    exact ⟨cutTheta_eq_one h3, deriv_cutTheta_eq_zero (Or.inl h3)⟩
  have hreg0 : ∀ δ : ℝ, 0 < δ → ∀ x, -(δ / 2) ≤ ρ x →
      cutTheta (δ⁻¹ * ρ x) = 0 ∧ deriv cutTheta (δ⁻¹ * ρ x) = 0 := by
    intro δ hδ x hx
    have h1 : δ⁻¹ * (-(δ / 2)) ≤ δ⁻¹ * ρ x := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hδ.le)
    have h2 : δ⁻¹ * (-(δ / 2)) = -(1 / 2) := by field_simp
    have h3 : -(1 / 2 : ℝ) ≤ δ⁻¹ * ρ x := by linarith
    exact ⟨cutTheta_eq_zero h3, deriv_cutTheta_eq_zero (Or.inr h3)⟩
  have hout : ∀ δ : ℝ, 0 < δ → ∀ x, x ∉ U → -(δ / 2) ≤ ρ x := by
    intro δ hδ x hx
    have : ¬ ρ x < 0 := fun h => hx ((hρ.mem_iff x).2 h)
    linarith [not_lt.1 this]
  have htest : ∀ δ : ℝ, 0 < δ → IsTestFn U (fun x => ((cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ)) := by
    intro δ hδ
    have hzero : ∀ x, x ∉ {x : Cn n | ρ x ≤ -(δ / 2)} → cutTheta (δ⁻¹ * ρ x) = 0 := by
      intro x hx
      have hx' : -(δ / 2) < ρ x := not_le.1 hx
      exact (hreg0 δ hδ x hx'.le).1
    have hK := hcomp (δ / 2) (by positivity)
    have hcs : HasCompactSupport (fun x => cutTheta (δ⁻¹ * ρ x)) :=
      HasCompactSupport.intro hK hzero
    refine isTestFn_ofReal_comp (hχs δ) hcs ?_
    have hsub : tsupport (fun x => cutTheta (δ⁻¹ * ρ x)) ⊆ {x : Cn n | ρ x ≤ -(δ / 2)} :=
      closure_minimal (fun x hx => by_contra fun h => hx (hzero x h)) hK.isClosed
    exact hsub.trans fun x hx => (hρ.mem_iff x).2 (by
      have : ρ x ≤ -(δ / 2) := hx
      linarith)
  have hderiv : ∀ δ s : ℝ, deriv (fun s => cutTheta (δ⁻¹ * s)) s =
      δ⁻¹ * deriv cutTheta (δ⁻¹ * s) := by
    intro δ s
    have h := deriv_comp_mul_left δ⁻¹ cutTheta s
    simpa using h
  have hdiffcut : ∀ δ s : ℝ, DifferentiableAt ℝ (fun s => cutTheta (δ⁻¹ * s)) s := fun δ s =>
    ((contDiff_cutTheta.comp (contDiff_const.mul contDiff_id)).differentiable (by simp)) s
  have hdχ : ∀ (δ : ℝ) (x : Cn n) (K : MultiIdx n q),
      dPhiContract (fun y => cutTheta (δ⁻¹ * ρ y)) u K x =
        ((δ⁻¹ * deriv cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ) * dPhiContract ρ u K x := by
    intro δ x K
    have h := dPhiContract_comp_real (α := fun s => cutTheta (δ⁻¹ * s)) (ρ := ρ) (x := x)
      (hdiffcut δ _) (hρd x) u K
    rw [hderiv δ (ρ x)] at h
    exact h
  have hwχ : ∀ (δ : ℝ) (x : Cn n) (J : MultiIdx n (q + 1 + 1)),
      wedgeC (fun y => cutTheta (δ⁻¹ * ρ y)) (frm u) J x =
        ((δ⁻¹ * deriv cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ) * wedgeC ρ (frm u) J x := by
    intro δ x J
    have h := wedgeC_comp_real (α := fun s => cutTheta (δ⁻¹ * s)) (ρ := ρ) (x := x)
      (hdiffcut δ _) (hρd x) (frm u) J
    rw [hderiv δ (ρ x)] at h
    exact h
  have hadc : ∀ (x : Cn n) (K : MultiIdx n q), dPhiContract (fun y => α (ρ y)) u K x =
      ((deriv α (ρ x) : ℝ) : ℂ) * dPhiContract ρ u K x := fun x K =>
    dPhiContract_comp_real (hαd _) (hρd x) u K
  -- the two scalar bounds on the support of `∇χ_δ`
  have hB : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ x : Cn n,
      α (ρ x) * (δ⁻¹ * deriv cutTheta (δ⁻¹ * ρ x)) ^ 2 ≤ C * Cσ ^ 2 ∧
      |deriv α (ρ x)| * |δ⁻¹ * deriv cutTheta (δ⁻¹ * ρ x)| ≤ C * Cσ := by
    intro δ hδ hδ1 x
    by_cases hreg : ρ x ≤ -δ ∨ -(δ / 2) ≤ ρ x
    · have hd0 : deriv cutTheta (δ⁻¹ * ρ x) = 0 := by
        rcases hreg with h | h
        · exact (hreg1 δ hδ x h).2
        · exact (hreg0 δ hδ x h).2
      rw [hd0]
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · rw [not_or, not_le, not_le] at hreg
      obtain ⟨hlo, hhi⟩ := hreg
      have hmem : ρ x ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
      have habs : |ρ x| ≤ δ := by rw [abs_of_neg (by linarith)]; linarith
      have hδi : 0 < δ⁻¹ := inv_pos.2 hδ
      have ht : |δ⁻¹ * deriv cutTheta (δ⁻¹ * ρ x)| ≤ δ⁻¹ * Cσ := by
        rw [abs_mul, abs_of_pos hδi]
        exact mul_le_mul_of_nonneg_left (hCσ _) hδi.le
      have ht2 : (δ⁻¹ * deriv cutTheta (δ⁻¹ * ρ x)) ^ 2 ≤ (δ⁻¹ * Cσ) ^ 2 := by
        rw [← sq_abs (δ⁻¹ * deriv cutTheta (δ⁻¹ * ρ x))]
        exact pow_le_pow_left₀ (abs_nonneg _) ht 2
      have hαb : α (ρ x) ≤ C * δ ^ 2 := by
        have h1 := hα1 (ρ x) hmem
        have h2 : ρ x ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs (ρ x)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc α (ρ x) ≤ |α (ρ x)| := le_abs_self _
          _ ≤ C * ρ x ^ 2 := h1
          _ ≤ C * δ ^ 2 := mul_le_mul_of_nonneg_left h2 hC0
      have hα'b : |deriv α (ρ x)| ≤ C * δ :=
        (hα2 (ρ x) hmem).trans (mul_le_mul_of_nonneg_left habs hC0)
      constructor
      · calc α (ρ x) * (δ⁻¹ * deriv cutTheta (δ⁻¹ * ρ x)) ^ 2
            ≤ C * δ ^ 2 * (δ⁻¹ * Cσ) ^ 2 :=
              mul_le_mul hαb ht2 (sq_nonneg _) (by positivity)
          _ = C * Cσ ^ 2 := by field_simp
      · calc |deriv α (ρ x)| * |δ⁻¹ * deriv cutTheta (δ⁻¹ * ρ x)|
            ≤ C * δ * (δ⁻¹ * Cσ) := mul_le_mul hα'b ht (abs_nonneg _) (by positivity)
          _ = C * Cσ := by field_simp
  -- the four limits `δ → 0+`
  have h1 : Tendsto (fun δ : ℝ => ∫ x, cutTheta (δ⁻¹ * ρ x) ^ 2 *
        (α (ρ x) * leviFormForm φ u x - leviFormForm (fun y => α (ρ y)) u x) * Real.exp (-φ x))
      (𝓝[>] 0) (𝓝 (∫ x in U, (α (ρ x) * leviFormForm φ u x -
        leviFormForm (fun y => α (ρ y)) u x) * Real.exp (-φ x))) := by
    refine tendsto_integral_cutoff hUm (G := fun x => |(α (ρ x) * leviFormForm φ u x -
      leviFormForm (fun y => α (ρ y)) u x) * Real.exp (-φ x)|) ?_ ?_ hI1.abs ?_ ?_
    · intro δ hδ _ x hx
      show cutTheta (δ⁻¹ * ρ x) ^ 2 * _ * _ = 0
      rw [(hreg0 δ hδ x (hout δ hδ x hx)).1]
      ring
    · intro δ hδ _
      have h := integrableOn_cont_mul hb hUm ((hχc δ).pow 2) hI1
      refine h.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.pow_apply]
      ring
    · intro δ hδ _ x _
      have hc0 := cutTheta_nonneg (δ⁻¹ * ρ x)
      have hc1 := cutTheta_le_one (δ⁻¹ * ρ x)
      show |cutTheta (δ⁻¹ * ρ x) ^ 2 * _ * _| ≤ |_ * _|
      rw [mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)
    · intro x hx
      have hneg : ρ x < 0 := (hρ.mem_iff x).1 hx
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < -ρ x by linarith)] with δ hδ
      show cutTheta (δ⁻¹ * ρ x) ^ 2 * _ * _ = _ * _
      rw [(hreg1 δ hδ.1 x (by linarith [hδ.2])).1]
      ring
  have h2 : Tendsto (fun δ : ℝ => ∫ x, (∑ K : MultiIdx n q,
        ((cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ) * dPhiContract (fun y => α (ρ y)) u K x *
          star (((cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ) * (frm g K x + dPhiContract φ u K x) -
            dPhiContract (fun y => cutTheta (δ⁻¹ * ρ y)) u K x)).re * Real.exp (-φ x))
      (𝓝[>] 0) (𝓝 (∫ x in U, (∑ K : MultiIdx n q, dPhiContract (fun y => α (ρ y)) u K x *
          star (frm g K x + dPhiContract φ u K x)).re * Real.exp (-φ x))) := by
    refine tendsto_integral_cutoff hUm (G := fun x =>
      |(∑ K : MultiIdx n q, dPhiContract (fun y => α (ρ y)) u K x *
          star (frm g K x + dPhiContract φ u K x)).re * Real.exp (-φ x)| +
        C * Cσ * ((∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) * Real.exp (-φ x)))
      ?_ ?_ (by exact hI2.abs.add (hBN.const_mul (C * Cσ))) ?_ ?_
    · intro δ hδ _ x hx
      simp only [(hreg0 δ hδ x (hout δ hδ x hx)).1]
      simp
    · intro δ hδ _
      exact (integrableOn_re_sum_mul_star_mul hb hUm
        (A := fun K x => ((cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ) *
          dPhiContract (fun y => α (ρ y)) u K x)
        (B := fun K x => ((cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ) *
          (frm g K x + dPhiContract φ u K x) -
            dPhiContract (fun y => cutTheta (δ⁻¹ * ρ y)) u K x)
        (fun K => memLp_ofReal_mul hb hUm (hχc δ) (hda2 K))
        (fun K => (memLp_ofReal_mul hb hUm (hχc δ) (hgφ2 K)).sub
          (memLp_dPhiContract hb hUm (hχ1 δ) u K)) hEc).aestronglyMeasurable
    · intro δ hδ hδ1 x _
      simp only [hadc x, hdχ δ x]
      exact abs_cut_cross_le (cutTheta_nonneg _) (cutTheta_le_one _) (hE0 x) (hB δ hδ hδ1 x).2
        (fun K => dPhiContract ρ u K x) (fun K => frm g K x + dPhiContract φ u K x)
    · intro x hx
      have hneg : ρ x < 0 := (hρ.mem_iff x).1 hx
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < -ρ x by linarith)] with δ hδ
      have hr := hreg1 δ hδ.1 x (by linarith [hδ.2])
      simp only [hdχ δ x, hr.1, hr.2]
      simp
  have h3 : Tendsto (fun δ : ℝ => ∫ x, α (ρ x) * (∑ J : MultiIdx n (q + 1 + 1),
        ‖((cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ) * frm f J x +
          wedgeC (fun y => cutTheta (δ⁻¹ * ρ y)) (frm u) J x‖ ^ 2) * Real.exp (-φ x))
      (𝓝[>] 0) (𝓝 (∫ x in U, α (ρ x) * (∑ J : MultiIdx n (q + 1 + 1), ‖frm f J x‖ ^ 2) *
        Real.exp (-φ x))) := by
    refine tendsto_integral_cutoff hUm (G := fun x =>
      2 * (α (ρ x) * (∑ J : MultiIdx n (q + 1 + 1), ‖frm f J x‖ ^ 2) * Real.exp (-φ x)) +
        2 * (C * Cσ ^ 2) * ((∑ J : MultiIdx n (q + 1 + 1), ‖wedgeC ρ (frm u) J x‖ ^ 2) *
          Real.exp (-φ x)))
      ?_ ?_ (by exact (hI3.const_mul 2).add (hBW.const_mul (2 * (C * Cσ ^ 2)))) ?_ ?_
    · intro δ hδ _ x hx
      have hr := hreg0 δ hδ x (hout δ hδ x hx)
      simp only [hwχ δ x, hr.1, hr.2]
      simp
    · intro δ hδ _
      exact (integrableOn_weight_sum_norm_sq hb hUm
        (F := fun J x => ((cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ) * frm f J x +
          wedgeC (fun y => cutTheta (δ⁻¹ * ρ y)) (frm u) J x)
        (fun J => (memLp_ofReal_mul hb hUm (hχc δ) (hf2 J)).add
          (memLp_wedgeC hb hUm (hχ1 δ) u J)) hac hEc).aestronglyMeasurable
    · intro δ hδ hδ1 x _
      simp only [hwχ δ x]
      exact abs_cut_sq_le (cutTheta_nonneg _) (cutTheta_le_one _) (hα0 _) (hE0 x)
        (hB δ hδ hδ1 x).1 (fun J => frm f J x) (fun J => wedgeC ρ (frm u) J x)
    · intro x hx
      have hneg : ρ x < 0 := (hρ.mem_iff x).1 hx
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < -ρ x by linarith)] with δ hδ
      have hr := hreg1 δ hδ.1 x (by linarith [hδ.2])
      simp only [hwχ δ x, hr.1, hr.2]
      simp
  have h4 : Tendsto (fun δ : ℝ => ∫ x, α (ρ x) * (∑ K : MultiIdx n q,
        ‖((cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ) * (frm g K x + dPhiContract φ u K x) -
          dPhiContract (fun y => cutTheta (δ⁻¹ * ρ y)) u K x‖ ^ 2) * Real.exp (-φ x))
      (𝓝[>] 0) (𝓝 (∫ x in U, α (ρ x) *
        (∑ K : MultiIdx n q, ‖frm g K x + dPhiContract φ u K x‖ ^ 2) * Real.exp (-φ x))) := by
    refine tendsto_integral_cutoff hUm (G := fun x =>
      2 * (α (ρ x) * (∑ K : MultiIdx n q, ‖frm g K x + dPhiContract φ u K x‖ ^ 2) *
          Real.exp (-φ x)) +
        2 * (C * Cσ ^ 2) * ((∑ K : MultiIdx n q, ‖dPhiContract ρ u K x‖ ^ 2) *
          Real.exp (-φ x)))
      ?_ ?_ (by exact (hI4.const_mul 2).add (hBN.const_mul (2 * (C * Cσ ^ 2)))) ?_ ?_
    · intro δ hδ _ x hx
      have hr := hreg0 δ hδ x (hout δ hδ x hx)
      simp only [hdχ δ x, hr.1, hr.2]
      simp
    · intro δ hδ _
      exact (integrableOn_weight_sum_norm_sq hb hUm
        (F := fun K x => ((cutTheta (δ⁻¹ * ρ x) : ℝ) : ℂ) *
          (frm g K x + dPhiContract φ u K x) -
            dPhiContract (fun y => cutTheta (δ⁻¹ * ρ y)) u K x)
        (fun K => (memLp_ofReal_mul hb hUm (hχc δ) (hgφ2 K)).sub
          (memLp_dPhiContract hb hUm (hχ1 δ) u K)) hac hEc).aestronglyMeasurable
    · intro δ hδ hδ1 x _
      simp only [hdχ δ x]
      exact abs_cut_sq_sub_le (cutTheta_nonneg _) (cutTheta_le_one _) (hα0 _) (hE0 x)
        (hB δ hδ hδ1 x).1 (fun K => frm g K x + dPhiContract φ u K x)
        (fun K => dPhiContract ρ u K x)
    · intro x hx
      have hneg : ρ x < 0 := (hρ.mem_iff x).1 hx
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < -ρ x by linarith)] with δ hδ
      have hr := hreg1 δ hδ.1 x (by linarith [hδ.2])
      simp only [hdχ δ x, hr.1, hr.2]
      simp
  -- pass to the limit in the inequality of `prop_18_23_10`
  refine le_of_tendsto_of_tendsto (h1.add (h2.const_mul 2)) (h3.add h4) ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with δ hδ
  exact prop_18_23_10 U hU φ (fun y => α (ρ y)) hφ ha2 (fun x => hα0 _) u f g hu hf hg
    (fun x => cutTheta (δ⁻¹ * ρ x)) (htest δ hδ.1)

end CConvexGromov.Paper
