-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.PartEChart
import CConvexGromov.Standard.Mkh.PartEField
import CConvexGromov.Standard.Mkh.PartETransfer
import CConvexGromov.Standard.Mkh.PartEGrad
import CConvexGromov.Standard.Mkh.PartELaplace
import CConvexGromov.Standard.Mkh.PartLHessian
import CConvexGromov.Standard.Mkh.Wirtinger
import CConvexGromov.Paper.S18.Lem_18_23_19
import CConvexGromov.Paper.S18.Lem_18_23_32

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- The real frame `e_j, i e_j` of `ℂⁿ`. -/
private noncomputable def frameC {n : ℕ} : Fin n ⊕ Fin n → Cn n :=
  Sum.elim (fun j => EuclideanSpace.single j (1 : ℂ)) (fun j => EuclideanSpace.single j Complex.I)

/-- The frame `e_j, i e_j` resolves the identity for the real inner product. -/
private theorem resolution_frameC {n : ℕ} (v : Cn n) :
    ∑ k : Fin n ⊕ Fin n, inner ℝ (frameC k) v • frameC k = v := by
  rw [Fintype.sum_sum_type]
  simp only [frameC, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∀ j : Fin n, inner ℝ (EuclideanSpace.single j (1 : ℂ)) v = (v.ofLp j).re := fun j => by
    have h : inner ℝ (EuclideanSpace.single j (1 : ℂ)) v =
        (inner ℂ (EuclideanSpace.single j (1 : ℂ)) v).re := rfl
    rw [h, EuclideanSpace.inner_single_left]
    simp
  have h2 : ∀ j : Fin n, inner ℝ (EuclideanSpace.single j Complex.I) v = (v.ofLp j).im :=
    fun j => by
      have h : inner ℝ (EuclideanSpace.single j Complex.I) v =
          (inner ℂ (EuclideanSpace.single j Complex.I) v).re := rfl
      rw [h, EuclideanSpace.inner_single_left]
      simp
  simp_rw [h1, h2]
  rw [← Finset.sum_add_distrib]
  exact (cn_eq_sum_single v).symm

/-- The Laplacian in the standard orthonormal basis is `4 □`. -/
private theorem laplace_eq_four_box {n : ℕ} (w : Cn n → ℂ) (hw : ContDiff ℝ ∞ w) (x : Cn n) :
    ∑ i, fderiv ℝ (fun z => fderiv ℝ w z (stdOrthonormalBasis ℝ (Cn n) i)) x
        (stdOrthonormalBasis ℝ (Cn n) i) =
      4 * ∑ l : Fin n, dPartial l (dbarPartial l w) x := by
  classical
  have h19 := (lem_18_23_19 w x (hw.contDiffAt.of_le Lem32.two_le_infty)).2
  have hdiff : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  set β : Cn n →L[ℝ] Cn n →L[ℝ] ℂ := (fderiv ℝ (fderiv ℝ w) x).flip with hβdef
  have hβ : ∀ v w' : Cn n, fderiv ℝ (fun z => fderiv ℝ w z v) x w' = β v w' := fun v w' => by
    rw [fderiv_fderiv_apply hdiff]
    rfl
  have htr := sum_bilin_eq_of_resolution (stdOrthonormalBasis ℝ (Cn n)) frameC
    resolution_frameC β
  rw [Fintype.sum_sum_type] at htr
  simp only [frameC, Sum.elim_inl, Sum.elim_inr] at htr
  simp only [hβ] at h19 ⊢
  rw [← htr, h19, Finset.sum_add_distrib]
  ring

/-- `[lem:R-transfer-laplace]` Hypothesis `(β)` of `thm_18_23_30` in the chart: for the
transferred function `𝖭 = chartN Φ ζ N_K`, `N_K = (∂ρ ⌟ u)_K`, with `∂̄u = f`, `∂̄*u = g` on `U`,
`|∫ 𝖭 div(B∇ψ)| ≤ M (‖∇ψ‖ + ‖ψ‖)` for all test functions `ψ` supported in
`{⟨y, e⟩ < 0} ∩ Φ(B(p, r))`, where `B = chartB Φ`. (The properties of the field `B` required by
`thm_18_23_30` are `IsNormalChart.chartB_props` in `Standard/Mkh/PartEField.lean`.) -/
theorem lem_18_23_35 {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U) (ρ : Cn n → ℝ)
    (hρ : IsDefiningFunction U ρ) (p e : Cn n) (c₀ r : ℝ) (Φ : Cn n ≃ₜ Cn n)
    (hΦ : IsNormalChart ρ p e c₀ r Φ)
    (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1)) (g : L2Form n q)
    (hu : SupportedIn U u) (hf : IsDbar U u f) (hg : IsDbarStar U u g)
    (ζ : Cn n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζW : tsupport ζ ⊆ Φ '' Metric.ball p r) (K : MultiIdx n q) :
    ∃ M : ℝ, ∀ ψ : Cn n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ {y | inner ℝ y e < 0} ∩ Φ '' Metric.ball p r →
      ‖∫ y, chartN Φ ζ (contrC ρ (frm u) K) y * divB (chartB Φ) ψ y‖ ≤
        M * (gradL2 ψ + Real.sqrt (∫ y, ‖ψ y‖ ^ 2)) := by
  classical
  have hc₀ := hΦ.c_pos
  have h01 : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have has : ∀ j : Fin n, ContDiff ℝ ∞ (dPartial j (fun y => (ρ y : ℂ))) := fun j =>
    contDiff_dPartial (contDiff_ofReal hρ.smooth) h01 j
  have hmults : ContDiff ℝ ∞ fun x => ((ζ (Φ x) * chartJ Φ (Φ x) : ℝ) : ℂ) :=
    contDiff_ofReal ((hζ.comp hΦ.smooth).mul (hΦ.contDiff_chartJ.comp hΦ.smooth))
  have hmultc : HasCompactSupport fun x => ((ζ (Φ x) * chartJ Φ (Φ x) : ℝ) : ℂ) :=
    (hζc.comp_homeomorph Φ).mono' fun x hx => by_contra fun h => hx (by
      have h0 : (ζ ∘ Φ) x = 0 := image_eq_zero_of_notMem_tsupport h
      simp only [Function.comp_apply] at h0
      simp [h0])
  obtain ⟨M₀, hM₀, h32⟩ := lem_18_23_32 U hU u f g hf hg
    (fun j x => ((ζ (Φ x) * chartJ Φ (Φ x) : ℝ) : ℂ) * dPartial j (fun y => (ρ y : ℂ)) x)
    (fun j => hmults.mul (has j)) (fun j => hmultc.mul_right) K
  have hd0 : (0 : ℝ) ≤ Module.finrank ℝ (Cn n) := Nat.cast_nonneg _
  refine ⟨4 * M₀ * (8 * (Module.finrank ℝ (Cn n) : ℝ) + 1 + 2), fun ψ hψ hψc hψs => ?_⟩
  set w : Cn n → ℂ := fun x => ψ (Φ x) with hwdef
  have hws : ContDiff ℝ ∞ w := hψ.comp hΦ.smooth
  have hwc : HasCompactSupport w := hψc.comp_homeomorph Φ
  have hwU : tsupport w ⊆ U := by
    have h : tsupport w = Φ ⁻¹' tsupport ψ := tsupport_comp_eq_preimage ψ Φ
    rw [h]
    intro x hx
    obtain ⟨hneg, z, hz, hzx⟩ := hψs hx
    have hxz : z = x := Φ.injective hzx
    subst hxz
    have hneg' : inner ℝ (Φ z) e < 0 := hneg
    rw [hΦ.normal z hz] at hneg'
    refine (hρ.mem_iff z).2 ?_
    by_contra hn
    push_neg at hn
    exact absurd (div_nonneg hn hc₀.le) (not_le.2 hneg')
  have h32w := h32 w ⟨hws, hwc, hwU⟩
  have hmain : ∫ y, chartN Φ ζ (contrC ρ (frm u) K) y * divB (chartB Φ) ψ y =
      4 * ∫ x, (∑ j : Fin n, ((ζ (Φ x) * chartJ Φ (Φ x) : ℝ) : ℂ) *
        dPartial j (fun y => (ρ y : ℂ)) x * cext (frm u) j K x) *
          (∑ l : Fin n, dPartial l (dbarPartial l w) x) := by
    rw [hΦ.integral_comp (fun y => chartN Φ ζ (contrC ρ (frm u) K) y * divB (chartB Φ) ψ y),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hΦ.laplace_comp ψ hψ hψc] with x hx
    have hx' : ∑ i, fderiv ℝ (fun z => fderiv ℝ w z (stdOrthonormalBasis ℝ (Cn n) i)) x
        (stdOrthonormalBasis ℝ (Cn n) i) =
      (((fderiv ℝ Φ x).det : ℝ) : ℂ) * divB (chartB Φ) ψ (Φ x) := hx
    have h4 := laplace_eq_four_box w hws x
    rw [hx'] at h4
    have hsum : ∑ j : Fin n, ((ζ (Φ x) * chartJ Φ (Φ x) : ℝ) : ℂ) *
          dPartial j (fun y => (ρ y : ℂ)) x * cext (frm u) j K x =
        ((ζ (Φ x) * chartJ Φ (Φ x) : ℝ) : ℂ) *
          ∑ j : Fin n, dPartial j (fun y => (ρ y : ℂ)) x * cext (frm u) j K x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    simp only [chartN, contrC, Homeomorph.symm_apply_apply, Complex.real_smul]
    calc (((fderiv ℝ Φ x).det : ℝ) : ℂ) * (((ζ (Φ x) * chartJ Φ (Φ x) : ℝ) : ℂ) *
            (∑ j : Fin n, dPartial j (fun y => (ρ y : ℂ)) x * cext (frm u) j K x) *
              divB (chartB Φ) ψ (Φ x))
        = ((ζ (Φ x) * chartJ Φ (Φ x) : ℝ) : ℂ) *
            (∑ j : Fin n, dPartial j (fun y => (ρ y : ℂ)) x * cext (frm u) j K x) *
              ((((fderiv ℝ Φ x).det : ℝ) : ℂ) * divB (chartB Φ) ψ (Φ x)) := by ring
      _ = _ := by rw [h4]; ring
  rw [hmain, norm_mul]
  have hg := hΦ.gradL2_comp_le ψ hψ hψc
  have hs := hΦ.sqrt_integral_comp_le ψ hψ.continuous hψc
  have hG0 : 0 ≤ gradL2 ψ := Real.sqrt_nonneg _
  have hS0 : 0 ≤ Real.sqrt (∫ y, ‖ψ y‖ ^ 2) := Real.sqrt_nonneg _
  have h4n : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4n]
  have key : gradL2 w + Real.sqrt (∫ x, ‖w x‖ ^ 2) ≤
      (8 * (Module.finrank ℝ (Cn n) : ℝ) + 1 + 2) *
        (gradL2 ψ + Real.sqrt (∫ y, ‖ψ y‖ ^ 2)) := by
    have h1 : gradL2 w ≤ (8 * (Module.finrank ℝ (Cn n) : ℝ) + 1) * gradL2 ψ := hg
    have h2 : Real.sqrt (∫ x, ‖w x‖ ^ 2) ≤ 2 * Real.sqrt (∫ y, ‖ψ y‖ ^ 2) := hs
    nlinarith [mul_nonneg hd0 hS0, mul_nonneg hd0 hG0]
  calc 4 * ‖∫ x, (∑ j : Fin n, ((ζ (Φ x) * chartJ Φ (Φ x) : ℝ) : ℂ) *
        dPartial j (fun y => (ρ y : ℂ)) x * cext (frm u) j K x) *
          (∑ l : Fin n, dPartial l (dbarPartial l w) x)‖
      ≤ 4 * (M₀ * (gradL2 w + Real.sqrt (∫ x, ‖w x‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left h32w (by norm_num)
    _ ≤ 4 * (M₀ * ((8 * (Module.finrank ℝ (Cn n) : ℝ) + 1 + 2) *
          (gradL2 ψ + Real.sqrt (∫ y, ‖ψ y‖ ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hM₀) (by norm_num)
    _ = _ := by ring

end CConvexGromov.Paper
