-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Foundations.DbarComplex
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Proved API for `DbarComplex.lean` and the Abstract Hilbert-Complex Interface

This file provides:
1. Smooth test-function and Wirtinger derivative lemmas, Clairaut's symmetry of mixed derivatives,
 and integration by parts on `ℂⁿ`.
2. Algebraic, topological (closedness), top-degree, complex (`∂̄ ∘ ∂̄ = 0`), and **functionality**
 theorems for `IsDbar`, `IsDbarClosed`, and `IsHarmonicOn`.
3. The classical `∂̄` sanity check on smooth compactly supported test forms, `C¹` characterization
 on open sets, and density of test forms in `L²_{(0,q)}(D)` for open `D`.
4. Functionality and closedness of `IsDbarStar`, vector-space closure of `InV`, subdomain
 zero-extension of `IsDbarStar`, and the quadratic form theorem
 `Qform D u = ‖f‖ ^ 2 + ‖g‖ ^ 2` on open `D`.
5. The abstract Hilbert-complex interface (`ClosedDenseOp`, von Neumann's `T** = T`,
 `HilbertComplex`, abstract Hörmander duality) and its concrete `∂̄` instance `dbarHilbertComplex`.
-/

namespace CConvexGromov

open MeasureTheory Filter Set Topology
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

/-! ## Section 1: Test functions, Wirtinger derivatives, Clairaut's theorem, integration by parts -/

lemma IsTestFn.contDiff {D : Set (Cn n)} {φ : Cn n → ℂ} (h : IsTestFn D φ) :
    ContDiff ℝ (∞ : ℕ∞ω) φ := h.1

lemma IsTestFn.hasCompactSupport {D : Set (Cn n)} {φ : Cn n → ℂ} (h : IsTestFn D φ) :
    HasCompactSupport φ := h.2.1

lemma IsTestFn.tsupport_subset {D : Set (Cn n)} {φ : Cn n → ℂ} (h : IsTestFn D φ) :
    tsupport φ ⊆ D := h.2.2

lemma isTestFn_zero (D : Set (Cn n)) : IsTestFn D (0 : Cn n → ℂ) := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
  simp [tsupport]

lemma IsTestFn.mono {D₁ D₂ : Set (Cn n)} {φ : Cn n → ℂ} (hsub : D₁ ⊆ D₂) (h : IsTestFn D₁ φ) :
    IsTestFn D₂ φ :=
  ⟨h.1, h.2.1, h.2.2.trans hsub⟩

lemma IsTestFn.add {D : Set (Cn n)} {φ ψ : Cn n → ℂ} (hφ : IsTestFn D φ) (hψ : IsTestFn D ψ) :
    IsTestFn D (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
    (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

lemma IsTestFn.smul {D : Set (Cn n)} {φ : Cn n → ℂ} (c : ℂ) (hφ : IsTestFn D φ) :
    IsTestFn D (c • φ) :=
  ⟨contDiff_const.smul hφ.1, hφ.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ : Cn n => c) φ).trans hφ.2.2⟩

lemma isTestFn_ofReal_comp {D : Set (Cn n)} {χ : Cn n → ℝ}
    (hχ : ContDiff ℝ (∞ : ℕ∞ω) χ) (hc : HasCompactSupport χ) (ht : tsupport χ ⊆ D) :
    IsTestFn D (fun x => (χ x : ℂ)) := by
  have hsupp : Function.support (fun x => (χ x : ℂ)) = Function.support χ := by
    ext x
    simp
  have htsupp : tsupport (fun x => (χ x : ℂ)) = tsupport χ := by
    simp [tsupport, hsupp]
  refine ⟨Complex.ofRealCLM.contDiff.comp hχ, ?_, ?_⟩
  · rw [HasCompactSupport, htsupp]
    exact hc
  · rw [htsupp]
    exact ht

/-- Applying a directional Fréchet derivative preserves smoothness, compact support,
and support inclusion. -/
lemma contDiff_fderiv_apply {φ : Cn n → ℂ} {k m : ℕ∞ω}
    (hφ : ContDiff ℝ k φ) (hm : m + 1 ≤ k) (v : Cn n) :
    ContDiff ℝ m (fun x => fderiv ℝ φ x v) :=
  ((ContinuousLinearMap.apply ℝ ℂ v).contDiff).comp (hφ.fderiv_right hm)

lemma tsupport_fderiv_apply_subset (φ : Cn n → ℂ) (v : Cn n) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hdf : fderiv ℝ φ x = 0 := ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hzero).fderiv
  exact hx (by simp [hdf])

lemma hasCompactSupport_fderiv_apply {φ : Cn n → ℂ} (hc : HasCompactSupport φ) (v : Cn n) :
    HasCompactSupport (fun x => fderiv ℝ φ x v) :=
  HasCompactSupport.of_support_subset_isCompact hc
    ((subset_tsupport _).trans (tsupport_fderiv_apply_subset φ v))

lemma contDiff_dbarPartial {φ : Cn n → ℂ} {k m : ℕ∞ω}
    (hφ : ContDiff ℝ k φ) (hm : m + 1 ≤ k) (j : Fin n) :
    ContDiff ℝ m (dbarPartial j φ) := by
  unfold dbarPartial
  exact contDiff_const.mul
    ((contDiff_fderiv_apply hφ hm _).add (contDiff_const.mul (contDiff_fderiv_apply hφ hm _)))

lemma contDiff_dPartial {φ : Cn n → ℂ} {k m : ℕ∞ω}
    (hφ : ContDiff ℝ k φ) (hm : m + 1 ≤ k) (j : Fin n) :
    ContDiff ℝ m (dPartial j φ) := by
  unfold dPartial
  exact contDiff_const.mul
    ((contDiff_fderiv_apply hφ hm _).sub (contDiff_const.mul (contDiff_fderiv_apply hφ hm _)))

lemma tsupport_dbarPartial_subset (j : Fin n) (φ : Cn n → ℂ) :
    tsupport (dbarPartial j φ) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hdf : fderiv ℝ φ x = 0 := ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hzero).fderiv
  exact hx (by simp [dbarPartial, hdf])

lemma tsupport_dPartial_subset (j : Fin n) (φ : Cn n → ℂ) :
    tsupport (dPartial j φ) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hdf : fderiv ℝ φ x = 0 := ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hzero).fderiv
  exact hx (by simp [dPartial, hdf])

lemma IsTestFn.dbarPartial {D : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn D φ) (j : Fin n) :
    IsTestFn D (CConvexGromov.dbarPartial j φ) := by
  have hm : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  refine ⟨contDiff_dbarPartial hφ.1 hm j, ?_, (tsupport_dbarPartial_subset j φ).trans hφ.2.2⟩
  exact HasCompactSupport.of_support_subset_isCompact hφ.2.1
    ((subset_tsupport _).trans (tsupport_dbarPartial_subset j φ))

lemma IsTestFn.dPartial {D : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn D φ) (j : Fin n) :
    IsTestFn D (CConvexGromov.dPartial j φ) := by
  have hm : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  refine ⟨contDiff_dPartial hφ.1 hm j, ?_, (tsupport_dPartial_subset j φ).trans hφ.2.2⟩
  exact HasCompactSupport.of_support_subset_isCompact hφ.2.1
    ((subset_tsupport _).trans (tsupport_dPartial_subset j φ))

/-- Clairaut's theorem (symmetry of mixed directional Fréchet derivatives) for `C²` maps,
proved directly from the 1D Mean Value Theorem. -/
theorem fderiv_swap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F}
    (hφ : ContDiff ℝ 2 φ) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by decide)
  have key : ∀ (a b : E), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ‖(φ (x + t • a + t • b) - φ (x + t • b) - φ (x + t • a) + φ x) -
        (t ^ 2) • fderiv ℝ (fun y => fderiv ℝ φ y a) x b‖ ≤ ε * t ^ 2 := by
    intro a b ε hε
    let ψ : E → F := fun y => fderiv ℝ φ y a
    have hψ_c1 : ContDiff ℝ 1 ψ :=
      ((ContinuousLinearMap.apply ℝ F a).contDiff).comp (hφ.fderiv_right h12)
    have hψ_diff : Differentiable ℝ ψ := hψ_c1.differentiable one_ne_zero
    have hψ'_cont : Continuous (fun y => fderiv ℝ ψ y b) :=
      ((ContinuousLinearMap.apply ℝ F b).continuous).comp (hψ_c1.continuous_fderiv one_ne_zero)
    obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.continuousAt_iff.mp hψ'_cont.continuousAt ε hε
    let δ : ℝ := δ₀ / (‖a‖ + ‖b‖ + 1)
    have hdenom : 0 < ‖a‖ + ‖b‖ + 1 := by positivity
    refine ⟨δ, div_pos hδ₀ hdenom, fun t ht_pos ht_lt => ?_⟩
    have h_inner : ∀ u ∈ Icc (0 : ℝ) t,
        ‖(ψ (x + u • a + t • b) - ψ (x + u • a)) - t • fderiv ℝ ψ x b‖ ≤ ε * t := by
      intro u hu
      let h : ℝ → F := fun s => ψ (x + u • a + s • b) - s • fderiv ℝ ψ x b
      have hh_deriv : ∀ s ∈ Icc (0 : ℝ) t,
          HasDerivAt h (fderiv ℝ ψ (x + u • a + s • b) b - fderiv ℝ ψ x b) s := by
        intro s _
        have hpath : HasDerivAt (fun s : ℝ => x + u • a + s • b) b s := by
          simpa [one_smul] using ((hasDerivAt_id' s).smul_const b).const_add (x + u • a)
        have hlin : HasDerivAt (fun s : ℝ => s • fderiv ℝ ψ x b) (fderiv ℝ ψ x b) s := by
          simpa [one_smul] using (hasDerivAt_id' s).smul_const (fderiv ℝ ψ x b)
        exact ((hψ_diff (x + u • a + s • b)).hasFDerivAt.comp_hasDerivAt s hpath).sub hlin
      have hh_bound : ∀ s ∈ Icc (0 : ℝ) t,
          ‖fderiv ℝ ψ (x + u • a + s • b) b - fderiv ℝ ψ x b‖ ≤ ε := by
        intro s hs
        have hdist : dist (x + u • a + s • b) x < δ₀ := by
          rw [dist_eq_norm]
          have h1 : ‖x + u • a + s • b - x‖ = ‖u • a + s • b‖ := by congr 1; abel
          rw [h1]
          calc ‖u • a + s • b‖
              ≤ ‖u • a‖ + ‖s • b‖ := norm_add_le _ _
            _ = |u| * ‖a‖ + |s| * ‖b‖ := by simp [norm_smul]
            _ ≤ t * ‖a‖ + t * ‖b‖ := by
                gcongr
                · rw [abs_of_nonneg hu.1]; exact hu.2
                · rw [abs_of_nonneg hs.1]; exact hs.2
            _ ≤ t * (‖a‖ + ‖b‖ + 1) := by linarith
            _ < δ * (‖a‖ + ‖b‖ + 1) := by gcongr
            _ = δ₀ := div_mul_cancel₀ δ₀ hdenom.ne'
        rw [← dist_eq_norm]
        exact (hnear hdist).le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => (hh_deriv s hs).hasDerivWithinAt) hh_bound (convex_Icc 0 t)
        (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le)
      have hht : h t - h 0 = (ψ (x + u • a + t • b) - ψ (x + u • a)) - t • fderiv ℝ ψ x b := by
        simp only [h, zero_smul, add_zero, sub_zero]
        abel
      rw [hht, sub_zero, Real.norm_of_nonneg ht_pos.le] at hmvt
      exact hmvt
    let g : ℝ → F := fun u => φ (x + u • a + t • b) - φ (x + u • a) - u • (t • fderiv ℝ ψ x b)
    have hg_deriv : ∀ u ∈ Icc (0 : ℝ) t,
        HasDerivAt g ((ψ (x + u • a + t • b) - ψ (x + u • a)) - t • fderiv ℝ ψ x b) u := by
      intro u _
      have hp1 : HasDerivAt (fun u : ℝ => x + u • a + t • b) a u := by
        simpa [one_smul] using (((hasDerivAt_id' u).smul_const a).const_add x).add_const (t • b)
      have hp2 : HasDerivAt (fun u : ℝ => x + u • a) a u := by
        simpa [one_smul] using ((hasDerivAt_id' u).smul_const a).const_add x
      have hp3 : HasDerivAt (fun u : ℝ => u • (t • fderiv ℝ ψ x b)) (t • fderiv ℝ ψ x b) u := by
        simpa [one_smul] using (hasDerivAt_id' u).smul_const (t • fderiv ℝ ψ x b)
      exact (((hφ_diff _).hasFDerivAt.comp_hasDerivAt u hp1).sub
        ((hφ_diff _).hasFDerivAt.comp_hasDerivAt u hp2)).sub hp3
    have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hg_deriv u hu).hasDerivWithinAt) h_inner (convex_Icc 0 t)
      (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le)
    have hgt : g t - g 0 =
        (φ (x + t • a + t • b) - φ (x + t • b) - φ (x + t • a) + φ x) -
          (t ^ 2) • fderiv ℝ ψ x b := by
      simp only [g, zero_smul, add_zero, sub_zero, smul_smul, zero_mul, sq]
      abel
    rw [hgt, sub_zero, Real.norm_of_nonneg ht_pos.le] at hmvt2
    linarith [hmvt2]
  by_contra hne
  set A := fderiv ℝ (fun y => fderiv ℝ φ y v) x w
  set B := fderiv ℝ (fun y => fderiv ℝ φ y w) x v
  have hpos : 0 < ‖A - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := key v w (‖A - B‖ / 4) (by linarith)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := key w v (‖A - B‖ / 4) (by linarith)
  let t : ℝ := min δ₁ δ₂ / 2
  have ht_pos : 0 < t := half_pos (lt_min hδ₁ hδ₂)
  have ht₁ : t < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have ht₂ : t < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  have h1 := hb₁ t ht_pos ht₁
  have h2 := hb₂ t ht_pos ht₂
  have hcomm : x + t • w + t • v = x + t • v + t • w := by abel
  rw [hcomm] at h2
  have hdiff : (t ^ 2) * ‖A - B‖ ≤ ‖A - B‖ / 2 * t ^ 2 := by
    have hnorm : ‖(t ^ 2) • (A - B)‖ = t ^ 2 * ‖A - B‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
    rw [← hnorm]
    let Δ := φ (x + t • v + t • w) - φ (x + t • w) - φ (x + t • v) + φ x
    have hsplit : (t ^ 2) • (A - B) = (Δ - (t ^ 2) • B) - (Δ - (t ^ 2) • A) := by
      simp only [smul_sub]
      abel
    have hΔ2 : ‖Δ - (t ^ 2) • B‖ ≤ ‖A - B‖ / 4 * t ^ 2 := by
      have heq : φ (x + t • v + t • w) - φ (x + t • v) - φ (x + t • w) + φ x = Δ := by
        dsimp [Δ]; abel
      rw [← heq]
      exact h2
    calc ‖(t ^ 2) • (A - B)‖
        = ‖(Δ - (t ^ 2) • B) - (Δ - (t ^ 2) • A)‖ := by rw [hsplit]
      _ ≤ ‖Δ - (t ^ 2) • B‖ + ‖Δ - (t ^ 2) • A‖ := norm_sub_le _ _
      _ ≤ ‖A - B‖ / 4 * t ^ 2 + ‖A - B‖ / 4 * t ^ 2 := add_le_add hΔ2 h1
      _ = ‖A - B‖ / 2 * t ^ 2 := by ring
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  nlinarith

lemma fderiv_const_mul_apply {φ : Cn n → ℂ} {x : Cn n} (c : ℂ) (hφ : DifferentiableAt ℝ φ x) (v : Cn n) :
    fderiv ℝ (fun y => c * φ y) x v = c * fderiv ℝ φ x v := by
  have h : HasFDerivAt (fun y => c * φ y) (c • fderiv ℝ φ x) x := hφ.hasFDerivAt.const_mul c
  simp [h.fderiv]

lemma dbarPartial_eq (j : Fin n) (φ : Cn n → ℂ) :
    dbarPartial j φ = fun y => (1 / 2 : ℂ) * (fderiv ℝ φ y (EuclideanSpace.single j 1) +
      Complex.I * fderiv ℝ φ y (EuclideanSpace.single j Complex.I)) := rfl

lemma dPartial_eq (j : Fin n) (φ : Cn n → ℂ) :
    dPartial j φ = fun y => (1 / 2 : ℂ) * (fderiv ℝ φ y (EuclideanSpace.single j 1) -
      Complex.I * fderiv ℝ φ y (EuclideanSpace.single j Complex.I)) := rfl

/-- Wirtinger derivatives `∂/∂z̄_j` and `∂/∂z̄_k` commute on `C²` functions. -/
theorem dbarPartial_comm {φ : Cn n → ℂ} (hφ : ContDiff ℝ 2 φ) (j k : Fin n) (x : Cn n) :
    dbarPartial j (dbarPartial k φ) x = dbarPartial k (dbarPartial j φ) x := by
  have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hdf : ∀ v : Cn n, Differentiable ℝ (fun y => fderiv ℝ φ y v) := fun v =>
    (contDiff_fderiv_apply hφ h12 v).differentiable one_ne_zero
  simp only [dbarPartial_eq]
  have expand : ∀ (m : Fin n) (w : Cn n),
      fderiv ℝ (fun y => (1 / 2 : ℂ) * (fderiv ℝ φ y (EuclideanSpace.single m 1) +
        Complex.I * fderiv ℝ φ y (EuclideanSpace.single m Complex.I))) x w =
      (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single m 1)) x w +
        Complex.I * fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single m Complex.I)) x w) := by
    intro m w
    have hd1 := (hdf (EuclideanSpace.single m 1) x).hasFDerivAt
    have hd2 := (hdf (EuclideanSpace.single m Complex.I) x).hasFDerivAt
    have hcomb := (hd1.add (hd2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
    have hval := congrArg (fun L : Cn n →L[ℝ] ℂ => L w) hcomb.fderiv
    simpa [mul_add] using hval
  rw [expand k (EuclideanSpace.single j 1), expand k (EuclideanSpace.single j Complex.I),
    expand j (EuclideanSpace.single k 1), expand j (EuclideanSpace.single k Complex.I),
    fderiv_swap hφ x (EuclideanSpace.single k 1) (EuclideanSpace.single j 1),
    fderiv_swap hφ x (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j 1),
    fderiv_swap hφ x (EuclideanSpace.single k 1) (EuclideanSpace.single j Complex.I),
    fderiv_swap hφ x (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j Complex.I)]
  ring

/-- `∂/∂z_j` and `∂/∂z̄_k` commute on `C²` functions. -/
theorem dPartial_dbarPartial_comm {φ : Cn n → ℂ} (hφ : ContDiff ℝ 2 φ) (j k : Fin n) (x : Cn n) :
    dPartial j (dbarPartial k φ) x = dbarPartial k (dPartial j φ) x := by
  have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hdf : ∀ v : Cn n, Differentiable ℝ (fun y => fderiv ℝ φ y v) := fun v =>
    (contDiff_fderiv_apply hφ h12 v).differentiable one_ne_zero
  simp only [dPartial_eq, dbarPartial_eq]
  have expand_add : ∀ (m : Fin n) (w : Cn n),
      fderiv ℝ (fun y => (1 / 2 : ℂ) * (fderiv ℝ φ y (EuclideanSpace.single m 1) +
        Complex.I * fderiv ℝ φ y (EuclideanSpace.single m Complex.I))) x w =
      (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single m 1)) x w +
        Complex.I * fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single m Complex.I)) x w) := by
    intro m w
    have hd1 := (hdf (EuclideanSpace.single m 1) x).hasFDerivAt
    have hd2 := (hdf (EuclideanSpace.single m Complex.I) x).hasFDerivAt
    have hcomb := (hd1.add (hd2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
    have hval := congrArg (fun L : Cn n →L[ℝ] ℂ => L w) hcomb.fderiv
    simpa [mul_add] using hval
  have expand_sub : ∀ (m : Fin n) (w : Cn n),
      fderiv ℝ (fun y => (1 / 2 : ℂ) * (fderiv ℝ φ y (EuclideanSpace.single m 1) -
        Complex.I * fderiv ℝ φ y (EuclideanSpace.single m Complex.I))) x w =
      (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single m 1)) x w -
        Complex.I * fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single m Complex.I)) x w) := by
    intro m w
    have hd1 := (hdf (EuclideanSpace.single m 1) x).hasFDerivAt
    have hd2 := (hdf (EuclideanSpace.single m Complex.I) x).hasFDerivAt
    have hcomb := (hd1.sub (hd2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
    have hval := congrArg (fun L : Cn n →L[ℝ] ℂ => L w) hcomb.fderiv
    simpa [mul_sub] using hval
  rw [expand_add k (EuclideanSpace.single j 1), expand_add k (EuclideanSpace.single j Complex.I),
    expand_sub j (EuclideanSpace.single k 1), expand_sub j (EuclideanSpace.single k Complex.I),
    fderiv_swap hφ x (EuclideanSpace.single k 1) (EuclideanSpace.single j 1),
    fderiv_swap hφ x (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j 1),
    fderiv_swap hφ x (EuclideanSpace.single k 1) (EuclideanSpace.single j Complex.I),
    fderiv_swap hφ x (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j Complex.I)]
  ring

/-- Integral of a directional derivative of a `C¹` compactly supported function vanishes,
proved via translation invariance of Lebesgue measure and Dominated Convergence. -/
theorem integral_fderiv_eq_zero {F : Cn n → ℂ}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (v : Cn n) :
    ∫ x, fderiv ℝ F x v = 0 := by
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hF_int : Integrable F volume := hF.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Cn n)
  let K : Set (Cn n) := Metric.closedBall 0 (|R| + ‖v‖ + 1)
  have hK_compact : IsCompact K := isCompact_closedBall 0 (|R| + ‖v‖ + 1)
  have hdf_cont : Continuous (fun y => ‖fderiv ℝ F y‖) :=
    (hF.continuous_fderiv one_ne_zero).norm
  have hdf_cs : HasCompactSupport (fun y => ‖fderiv ℝ F y‖) := by
    refine HasCompactSupport.of_support_subset_isCompact hc ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hzero : F =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hdf0 : fderiv ℝ F x = 0 := ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hzero).fderiv
    exact hx (by simp [hdf0])
  obtain ⟨M, hM_raw⟩ := hdf_cont.bounded_above_of_compact_support hdf_cs
  have hM : ∀ y, ‖fderiv ℝ F y‖ ≤ M := fun y => by simpa using hM_raw y
  let g : ℕ → Cn n → ℂ := fun m x =>
    ((m : ℝ) + 1) • (F (x + ((m : ℝ) + 1)⁻¹ • v) - F x)
  let bound : Cn n → ℝ := K.indicator (fun _ => M * ‖v‖)
  have h_meas : ∀ m, AEStronglyMeasurable (g m) volume := fun m => by
    have hc_m : Continuous (g m) := by
      dsimp only [g]
      fun_prop
    exact hc_m.aestronglyMeasurable
  have h_bound_int : Integrable bound volume := by
    rw [integrable_indicator_iff hK_compact.measurableSet]
    exact integrableOn_const hK_compact.measure_lt_top.ne
  have h_dom : ∀ m, ∀ᵐ x ∂volume, ‖g m x‖ ≤ bound x := by
    intro m
    filter_upwards with x
    let tm : ℝ := ((m : ℝ) + 1)⁻¹
    have htm_pos : 0 < tm := inv_pos.mpr (by positivity)
    have htm_le : tm ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    dsimp only [bound]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      have hmvt : ‖F (x + tm • v) - F x‖ ≤ M * ‖(x + tm • v) - x‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hF_diff y)
          (fun y _ => hM y) convex_univ (mem_univ _) (mem_univ _)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htm_pos.le] at hmvt
      have hgm : ‖g m x‖ = ((m : ℝ) + 1) * ‖F (x + tm • v) - F x‖ := by
        dsimp only [g, tm]
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      rw [hgm]
      calc ((m : ℝ) + 1) * ‖F (x + tm • v) - F x‖
          ≤ ((m : ℝ) + 1) * (M * (tm * ‖v‖)) := by gcongr
        _ = M * ‖v‖ := by
            dsimp [tm]
            have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hne]
    · rw [indicator_of_notMem hxK]
      have hx_norm : |R| + ‖v‖ + 1 < ‖x‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hxK
      have hx_out : x ∉ tsupport F := by
        intro hmem
        have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        linarith [le_abs_self R, norm_nonneg v]
      have hxt_out : x + tm • v ∉ tsupport F := by
        intro hmem
        have hle : ‖x + tm • v‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have htv : ‖tm • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg htm_pos.le]
          exact mul_le_of_le_one_left (norm_nonneg v) htm_le
        have htri : ‖x‖ ≤ ‖x + tm • v‖ + ‖tm • v‖ := by
          simpa using norm_sub_le (x + tm • v) (tm • v)
        linarith [le_abs_self R, norm_nonneg v]
      have hFx : F x = 0 := image_eq_zero_of_notMem_tsupport hx_out
      have hFxt : F (x + tm • v) = 0 := image_eq_zero_of_notMem_tsupport hxt_out
      simp [g, tm, hFx, hFxt]
  have h_lim : ∀ᵐ x ∂volume, Tendsto (fun m => g m x) atTop (𝓝 (fderiv ℝ F x v)) := by
    filter_upwards with x
    by_cases hv : v = 0
    · simp [g, hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hf0 := hasFDerivAt_iff_tendsto.mp (hF_diff x).hasFDerivAt
      let xseq : ℕ → Cn n := fun m => x + ((m : ℝ) + 1)⁻¹ • v
      have ht0 : Tendsto (fun m : ℕ => (((m : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hxseq : Tendsto xseq atTop (𝓝 x) := by
        simpa [xseq] using tendsto_const_nhds.add (ht0.smul_const v)
      have hquot : Tendsto (fun m => ‖v‖ * (‖xseq m - x‖⁻¹ *
          ‖F (xseq m) - F x - (fderiv ℝ F x) (xseq m - x)‖)) atTop (𝓝 0) := by
        simpa using (hf0.comp hxseq).const_mul ‖v‖
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine hquot.congr fun m => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm_ne : ((m : ℝ) + 1) ≠ 0 := hm_pos.ne'
      have htm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr hm_pos
      have hsub_x : xseq m - x = ((m : ℝ) + 1)⁻¹ • v := add_sub_cancel_left _ _
      have hnorm_x : ‖xseq m - x‖ = ((m : ℝ) + 1)⁻¹ * ‖v‖ := by
        rw [hsub_x, norm_smul, Real.norm_of_nonneg htm_pos.le]
      have hdiff_g : g m x - fderiv ℝ F x v =
          ((m : ℝ) + 1) • (F (xseq m) - F x - (fderiv ℝ F x) (xseq m - x)) := by
        symm
        dsimp only [g, xseq]
        rw [hsub_x, ContinuousLinearMap.map_smul,
          smul_sub ((m : ℝ) + 1) (F (x + ((m : ℝ) + 1)⁻¹ • v) - F x),
          smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
      rw [hdiff_g, norm_smul, Real.norm_of_nonneg hm_pos.le, hnorm_x]
      have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
      field_simp [hm_ne, hv_ne]
  have h_tendsto := tendsto_integral_of_dominated_convergence bound h_meas h_bound_int h_dom h_lim
  have h_zero : ∀ m, ∫ x, g m x = 0 := by
    intro m
    let c : Cn n := ((m : ℝ) + 1)⁻¹ • v
    have hsub : ∫ x, (F (x + c) - F x) = (∫ x, F (x + c)) - ∫ x, F x :=
      integral_sub (hF_int.comp_add_right c) hF_int
    simp only [g]
    rw [integral_smul, hsub, integral_add_right_eq_self F c, sub_self, smul_zero]
  exact tendsto_nhds_unique h_tendsto (by simp [h_zero])

/-- Smooth product localization: if `ψ` is `C¹` on an open set `D` and `φ` is a test function
supported in `D`, then `ψ * φ` is globally `C¹` with compact support and satisfies the Leibniz
rule everywhere on `ℂⁿ`. -/
lemma contDiff_mul_isTestFn {D : Set (Cn n)} (hD : IsOpen D) {ψ φ : Cn n → ℂ}
    (hψ : ContDiffOn ℝ 1 ψ D) (hφ : IsTestFn D φ) :
    ContDiff ℝ 1 (fun x => ψ x * φ x) ∧ HasCompactSupport (fun x => ψ x * φ x) ∧
      ∀ (x v : Cn n), fderiv ℝ (fun y => ψ y * φ y) x v =
        fderiv ℝ ψ x v * φ x + ψ x * fderiv ℝ φ x v := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hc : HasCompactSupport (fun x => ψ x * φ x) := hφ.2.1.mul_left
  have hcd : ContDiff ℝ 1 (fun x => ψ x * φ x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxD : x ∈ D
    · exact (hψ.contDiffAt (hD.mem_nhds hxD)).mul hφ1.contDiffAt
    · have hxnot : x ∉ tsupport φ := fun hm => hxD (hφ.2.2 hm)
      have hzero : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxnot
      have hprod_zero : (fun y => ψ y * φ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hzero] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq hprod_zero
  refine ⟨hcd, hc, fun x v => ?_⟩
  by_cases hxD : x ∈ D
  · have hdψ : DifferentiableAt ℝ ψ x :=
      (hψ.contDiffAt (hD.mem_nhds hxD)).differentiableAt one_ne_zero
    have hdφ : DifferentiableAt ℝ φ x := hφ1.differentiable one_ne_zero x
    have hmul : HasFDerivAt (fun y => ψ y * φ y)
        (ψ x • fderiv ℝ φ x + φ x • fderiv ℝ ψ x) x := hdψ.hasFDerivAt.mul hdφ.hasFDerivAt
    have hval := congrArg (fun L : Cn n →L[ℝ] ℂ => L v) hmul.fderiv
    simpa [mul_comm, add_comm] using hval
  · have hxnot : x ∉ tsupport φ := fun hm => hxD (hφ.2.2 hm)
    have hzero : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxnot
    have hprod_zero : (fun y => ψ y * φ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hzero] with y hy; simp [hy]
    have hφx : φ x = 0 := hzero.eq_of_nhds
    have hdfφ : fderiv ℝ φ x = 0 :=
      ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hzero).fderiv
    have hdfprod : fderiv ℝ (fun y => ψ y * φ y) x = 0 :=
      ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hprod_zero).fderiv
    simp [hφx, hdfφ, hdfprod]

lemma cont_fderiv_apply_of_c1 {F : Cn n → ℂ} (hF : ContDiff ℝ 1 F) (v : Cn n) :
    Continuous (fun x => fderiv ℝ F x v) :=
  ((ContinuousLinearMap.apply ℝ ℂ v).continuous).comp (hF.continuous_fderiv one_ne_zero)

/-- Integration by parts on an open set `D ⊆ ℂⁿ` against a test function `φ`. -/
theorem integral_fderiv_mul_eq_neg {D : Set (Cn n)} (hD : IsOpen D) {ψ φ : Cn n → ℂ}
    (hψ : ContDiffOn ℝ 1 ψ D) (hφ : IsTestFn D φ) (v : Cn n) :
    (∫ x, fderiv ℝ ψ x v * φ x) = -∫ x, ψ x * fderiv ℝ φ x v := by
  obtain ⟨hcd, hc, hleib⟩ := contDiff_mul_isTestFn hD hψ hφ
  have hzero := integral_fderiv_eq_zero hcd hc v
  have hi_tot : Integrable (fun x => fderiv ℝ (fun y => ψ y * φ y) x v) volume :=
    (cont_fderiv_apply_of_c1 hcd v).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hc v)
  have hi2 : Integrable (fun x => ψ x * fderiv ℝ φ x v) volume := by
    have hsupp : tsupport (fun x => fderiv ℝ φ x v) ⊆ D :=
      (tsupport_fderiv_apply_subset φ v).trans hφ.2.2
    have hcd2 := contDiff_mul_isTestFn hD hψ
      ⟨contDiff_fderiv_apply hφ.1 (by simp) v, hasCompactSupport_fderiv_apply hφ.2.1 v, hsupp⟩
    exact hcd2.1.continuous.integrable_of_hasCompactSupport hcd2.2.1
  have hi1 : Integrable (fun x => fderiv ℝ ψ x v * φ x) volume := by
    have h_eq : (fun x => fderiv ℝ ψ x v * φ x) =
        fun x => fderiv ℝ (fun y => ψ y * φ y) x v - ψ x * fderiv ℝ φ x v := by
      ext x; rw [hleib x v]; ring
    rw [h_eq]
    exact hi_tot.sub hi2
  have hsum : (∫ x, fderiv ℝ ψ x v * φ x) + (∫ x, ψ x * fderiv ℝ φ x v) = 0 := by
    rw [← integral_add hi1 hi2]
    simpa [hleib] using hzero
  exact eq_neg_of_add_eq_zero_left hsum

/-- Integration by parts for `dbarPartial` on an open set `D ⊆ ℂⁿ`. -/
theorem integral_dbarPartial_mul_eq_neg {D : Set (Cn n)} (hD : IsOpen D) {ψ φ : Cn n → ℂ}
    (hψ : ContDiffOn ℝ 1 ψ D) (hφ : IsTestFn D φ) (j : Fin n) :
    (∫ x, dbarPartial j ψ x * φ x) = -∫ x, ψ x * dbarPartial j φ x := by
  have hi_rhs : ∀ v : Cn n, Integrable (fun x => ψ x * fderiv ℝ φ x v) volume := by
    intro v
    have hsupp : tsupport (fun x => fderiv ℝ φ x v) ⊆ D :=
      (tsupport_fderiv_apply_subset φ v).trans hφ.2.2
    have hcd2 := contDiff_mul_isTestFn hD hψ
      ⟨contDiff_fderiv_apply hφ.1 (by simp) v, hasCompactSupport_fderiv_apply hφ.2.1 v, hsupp⟩
    exact hcd2.1.continuous.integrable_of_hasCompactSupport hcd2.2.1
  have hi_fderiv : ∀ v : Cn n, Integrable (fun x => fderiv ℝ ψ x v * φ x) volume := by
    intro v
    obtain ⟨hcd, hc, hleib⟩ := contDiff_mul_isTestFn hD hψ hφ
    have hi_tot : Integrable (fun x => fderiv ℝ (fun y => ψ y * φ y) x v) volume :=
      (cont_fderiv_apply_of_c1 hcd v).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hc v)
    have h_eq : (fun x => fderiv ℝ ψ x v * φ x) =
        fun x => fderiv ℝ (fun y => ψ y * φ y) x v - ψ x * fderiv ℝ φ x v := by
      ext x; rw [hleib x v]; ring
    rw [h_eq]; exact hi_tot.sub (hi_rhs v)
  let e₁ : Cn n := EuclideanSpace.single j 1
  let e₂ : Cn n := EuclideanSpace.single j Complex.I
  have h_lhs : (fun x => dbarPartial j ψ x * φ x) =
      fun x => (1 / 2 : ℂ) * (fderiv ℝ ψ x e₁ * φ x + Complex.I * (fderiv ℝ ψ x e₂ * φ x)) := by
    ext x; unfold dbarPartial; ring
  have h_rhs : (fun x => ψ x * dbarPartial j φ x) =
      fun x => (1 / 2 : ℂ) * (ψ x * fderiv ℝ φ x e₁ + Complex.I * (ψ x * fderiv ℝ φ x e₂)) := by
    ext x; unfold dbarPartial; ring
  rw [h_lhs, h_rhs, integral_const_mul, integral_const_mul,
    integral_add (hi_fderiv e₁) ((hi_fderiv e₂).const_mul Complex.I),
    integral_add (hi_rhs e₁) ((hi_rhs e₂).const_mul Complex.I),
    integral_const_mul, integral_const_mul,
    integral_fderiv_mul_eq_neg hD hψ hφ e₁,
    integral_fderiv_mul_eq_neg hD hψ hφ e₂]
  ring

/-- Integration by parts for `dPartial` on an open set `D ⊆ ℂⁿ`. -/
theorem integral_dPartial_mul_eq_neg {D : Set (Cn n)} (hD : IsOpen D) {ψ φ : Cn n → ℂ}
    (hψ : ContDiffOn ℝ 1 ψ D) (hφ : IsTestFn D φ) (j : Fin n) :
    (∫ x, dPartial j ψ x * φ x) = -∫ x, ψ x * dPartial j φ x := by
  have hi_rhs : ∀ v : Cn n, Integrable (fun x => ψ x * fderiv ℝ φ x v) volume := by
    intro v
    have hsupp : tsupport (fun x => fderiv ℝ φ x v) ⊆ D :=
      (tsupport_fderiv_apply_subset φ v).trans hφ.2.2
    have hcd2 := contDiff_mul_isTestFn hD hψ
      ⟨contDiff_fderiv_apply hφ.1 (by simp) v, hasCompactSupport_fderiv_apply hφ.2.1 v, hsupp⟩
    exact hcd2.1.continuous.integrable_of_hasCompactSupport hcd2.2.1
  have hi_fderiv : ∀ v : Cn n, Integrable (fun x => fderiv ℝ ψ x v * φ x) volume := by
    intro v
    obtain ⟨hcd, hc, hleib⟩ := contDiff_mul_isTestFn hD hψ hφ
    have hi_tot : Integrable (fun x => fderiv ℝ (fun y => ψ y * φ y) x v) volume :=
      (cont_fderiv_apply_of_c1 hcd v).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hc v)
    have h_eq : (fun x => fderiv ℝ ψ x v * φ x) =
        fun x => fderiv ℝ (fun y => ψ y * φ y) x v - ψ x * fderiv ℝ φ x v := by
      ext x; rw [hleib x v]; ring
    rw [h_eq]; exact hi_tot.sub (hi_rhs v)
  let e₁ : Cn n := EuclideanSpace.single j 1
  let e₂ : Cn n := EuclideanSpace.single j Complex.I
  have h_lhs : (fun x => dPartial j ψ x * φ x) =
      fun x => (1 / 2 : ℂ) * (fderiv ℝ ψ x e₁ * φ x - Complex.I * (fderiv ℝ ψ x e₂ * φ x)) := by
    ext x; unfold dPartial; ring
  have h_rhs : (fun x => ψ x * dPartial j φ x) =
      fun x => (1 / 2 : ℂ) * (ψ x * fderiv ℝ φ x e₁ - Complex.I * (ψ x * fderiv ℝ φ x e₂)) := by
    ext x; unfold dPartial; ring
  rw [h_lhs, h_rhs, integral_const_mul, integral_const_mul,
    integral_sub (hi_fderiv e₁) ((hi_fderiv e₂).const_mul Complex.I),
    integral_sub (hi_rhs e₁) ((hi_rhs e₂).const_mul Complex.I),
    integral_const_mul, integral_const_mul,
    integral_fderiv_mul_eq_neg hD hψ hφ e₁,
    integral_fderiv_mul_eq_neg hD hψ hφ e₂]
  ring

/-! ## Section 2: `SupportedIn`, `IsDbar`, `IsDbarClosed`, `IsHarmonicOn` -/

lemma l2Fn_coeFn_zero : (((0 : L2Fn n) : Cn n → ℂ)) =ᵐ[volume] 0 := by
  have h0 : (0 : ℂ) • (0 : L2Fn n) = 0 := zero_smul ℂ _
  filter_upwards [Lp.coeFn_smul (0 : ℂ) (0 : L2Fn n)] with x hx
  change (((0 : L2Fn n) : Cn n → ℂ) x) = 0
  rw [← h0]
  exact (hx.trans (by simp)).trans rfl

lemma ae_mono_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : μ ≤ ν) :
    ae μ ≤ ae ν :=
  fun s hs => mem_ae_iff.mpr (nonpos_iff_eq_zero.mp ((h sᶜ).trans (mem_ae_iff.mp hs).le))

lemma supportedIn_zero (D : Set (Cn n)) {q : ℕ} : SupportedIn D (0 : L2Form n q) := by
  intro I
  exact ae_restrict_of_ae l2Fn_coeFn_zero

private lemma SupportedIn.add {D : Set (Cn n)} {q : ℕ} {u v : L2Form n q}
    (hu : SupportedIn D u) (hv : SupportedIn D v) : SupportedIn D (u + v) := by
  intro I
  have hcoe : ((u.ofLp I + v.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ]
      ((u.ofLp I : L2Fn n) : Cn n → ℂ) + ((v.ofLp I : L2Fn n) : Cn n → ℂ) :=
    ae_restrict_of_ae (Lp.coeFn_add (u.ofLp I) (v.ofLp I))
  filter_upwards [hcoe, hu I, hv I] with x hx hux hvx
  change ((u.ofLp I + v.ofLp I : L2Fn n) : Cn n → ℂ) x = 0
  rw [hx, Pi.add_apply, hux, hvx, Pi.zero_apply, add_zero]

private lemma SupportedIn.neg {D : Set (Cn n)} {q : ℕ} {u : L2Form n q}
    (hu : SupportedIn D u) : SupportedIn D (-u) := by
  intro I
  have hcoe : ((-u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ]
      -((u.ofLp I : L2Fn n) : Cn n → ℂ) :=
    ae_restrict_of_ae (Lp.coeFn_neg (u.ofLp I))
  filter_upwards [hcoe, hu I] with x hx hux
  change ((-u.ofLp I : L2Fn n) : Cn n → ℂ) x = 0
  rw [hx, Pi.neg_apply, hux, Pi.zero_apply, neg_zero]

private lemma SupportedIn.sub {D : Set (Cn n)} {q : ℕ} {u v : L2Form n q}
    (hu : SupportedIn D u) (hv : SupportedIn D v) : SupportedIn D (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

private lemma SupportedIn.smul {D : Set (Cn n)} {q : ℕ} (c : ℂ) {u : L2Form n q}
    (hu : SupportedIn D u) : SupportedIn D (c • u) := by
  intro I
  have hcoe : ((c • u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ]
      c • ((u.ofLp I : L2Fn n) : Cn n → ℂ) :=
    ae_restrict_of_ae (Lp.coeFn_smul c (u.ofLp I))
  filter_upwards [hcoe, hu I] with x hx hux
  change ((c • u.ofLp I : L2Fn n) : Cn n → ℂ) x = 0
  rw [hx, Pi.smul_apply, hux, Pi.zero_apply, smul_zero]

private lemma SupportedIn.mono {D₁ D₂ : Set (Cn n)} {q : ℕ} (hsub : D₁ ⊆ D₂) {u : L2Form n q}
    (hu : SupportedIn D₁ u) : SupportedIn D₂ u := by
  intro I
  have hle : volume.restrict D₂ᶜ ≤ volume.restrict D₁ᶜ :=
    Measure.restrict_mono (compl_subset_compl.mpr hsub) le_rfl
  exact (hu I).filter_mono (ae_mono_le hle)

/-- `SupportedIn D` cuts out a closed subset of `L2Form n q` for every `D : Set (Cn n)`. -/
theorem isClosed_supportedIn (D : Set (Cn n)) (q : ℕ) :
    IsClosed {u : L2Form n q | SupportedIn D u} := by
  rw [← isSeqClosed_iff_isClosed]
  intro useq u hmem hlim I
  have hlimI : Tendsto (fun m => (useq m).ofLp I) atTop (𝓝 (u.ofLp I)) :=
    ((PiLp.continuous_apply 2 _ I).tendsto u).comp hlim
  have hinmeas : TendstoInMeasure volume
      (fun m => (((useq m).ofLp I : L2Fn n) : Cn n → ℂ)) atTop
      (((u.ofLp I : L2Fn n) : Cn n → ℂ)) :=
    tendstoInMeasure_of_tendsto_Lp (p := 2) hlimI
  obtain ⟨ns, _, hns_ae⟩ := hinmeas.exists_seq_tendsto_ae
  have hns_restr : ∀ᵐ x ∂(volume.restrict Dᶜ),
      Tendsto (fun k => (((useq (ns k)).ofLp I : L2Fn n) : Cn n → ℂ) x) atTop
        (𝓝 (((u.ofLp I : L2Fn n) : Cn n → ℂ) x)) :=
    ae_restrict_of_ae hns_ae
  have hzero_all : ∀ᵐ x ∂(volume.restrict Dᶜ),
      ∀ k, (((useq (ns k)).ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
    ae_all_iff.mpr fun k => hmem (ns k) I
  filter_upwards [hns_restr, hzero_all] with x htx hzx
  exact tendsto_nhds_unique htx (by simp [hzx])

/-- Closed `ℂ`-submodule of `(0,q)`-forms supported in `D`. -/
def supportedInSubmodule (D : Set (Cn n)) (q : ℕ) : Submodule ℂ (L2Form n q) where
  carrier := {u : L2Form n q | SupportedIn D u}
  zero_mem' := supportedIn_zero D
  add_mem' := SupportedIn.add
  smul_mem' c _ hu := hu.smul c

instance instCompleteSpaceSupportedIn (D : Set (Cn n)) (q : ℕ) :
    CompleteSpace (supportedInSubmodule D q) :=
  (isClosed_supportedIn D q).completeSpace_coe

/-- Every `L²` function multiplied by a continuous compactly supported function is integrable,
and the pairing is continuous in the `L²` factor. -/
lemma integrable_l2Fn_mul_compactSupport (f : L2Fn n) {φ : Cn n → ℂ}
    (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    Integrable (fun x => (f : Cn n → ℂ) x * φ x) volume := by
  have hloc : LocallyIntegrable (f : Cn n → ℂ) volume :=
    (Lp.memLp f).locallyIntegrable one_le_two
  have hint := hloc.integrable_smul_left_of_hasCompactSupport hφ_cont hφ_cs
  simpa [mul_comm] using hint

lemma tendsto_integral_l2Fn_mul_compactSupport {useq : ℕ → L2Fn n} {u : L2Fn n}
    (hlim : Tendsto useq atTop (𝓝 u)) {φ : Cn n → ℂ}
    (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    Tendsto (fun m => ∫ x, (useq m : Cn n → ℂ) x * φ x) atTop
      (𝓝 (∫ x, (u : Cn n → ℂ) x * φ x)) := by
  have hstar_cs : HasCompactSupport (fun x => star (φ x)) :=
    hφ_cs.comp_left (by simp : star (0 : ℂ) = 0)
  let ψ_lp : L2Fn n :=
    ((continuous_star.comp hφ_cont).memLp_of_hasCompactSupport
      (μ := volume) (p := 2) hstar_cs).toLp (fun x => star (φ x))
  have hψ_ae : (ψ_lp : Cn n → ℂ) =ᵐ[volume] fun x => star (φ x) := MemLp.coeFn_toLp _
  have heq : ∀ g : L2Fn n, (∫ x, (g : Cn n → ℂ) x * φ x) = ⟪ψ_lp, g⟫_ℂ := by
    intro g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_ae] with x hx
    simp [RCLike.inner_apply, hx, mul_comm]
  simp_rw [heq]
  exact ((continuous_const.inner continuous_id).tendsto u).comp hlim

lemma integral_zero_l2Fn_mul (φ : Cn n → ℂ) :
    (∫ x, (((0 : L2Fn n) : Cn n → ℂ) x) * φ x) = 0 := by
  have hcongr : (fun x => (((0 : L2Fn n) : Cn n → ℂ) x) * φ x) =ᵐ[volume]
      fun _ : Cn n => (0 : ℂ) := by
    filter_upwards [l2Fn_coeFn_zero] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae hcongr]
  simp

lemma isDbar_zero (D : Set (Cn n)) {q : ℕ} :
    IsDbar D (0 : L2Form n q) (0 : L2Form n (q + 1)) := by
  refine ⟨supportedIn_zero D, fun J φ _ => ?_⟩
  simp only [WithLp.ofLp_zero, Pi.zero_apply, integral_zero_l2Fn_mul, mul_zero,
    Finset.sum_const_zero, neg_zero]

lemma IsDbar.add {D : Set (Cn n)} {q : ℕ} {u₁ u₂ : L2Form n q} {f₁ f₂ : L2Form n (q + 1)}
    (h₁ : IsDbar D u₁ f₁) (h₂ : IsDbar D u₂ f₂) :
    IsDbar D (u₁ + u₂) (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, fun J φ hφ => ?_⟩
  have hlhs : (∫ x, (((f₁ + f₂).ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) =
      (∫ x, ((f₁.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) +
        (∫ x, ((f₂.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) := by
    rw [← integral_add (integrable_l2Fn_mul_compactSupport _ hφ.1.continuous hφ.2.1)
      (integrable_l2Fn_mul_compactSupport _ hφ.1.continuous hφ.2.1)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (f₁.ofLp J) (f₂.ofLp J)] with x hx
    change ((f₁.ofLp J + f₂.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x = _
    rw [hx, Pi.add_apply, add_mul]
  have hrhs : ∀ j : {i // i ∈ J.1},
      (∫ x, (((u₁ + u₂).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
          dbarPartial j.1 φ x) =
        (∫ x, ((u₁.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x) +
          (∫ x, ((u₂.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x) := by
    intro j
    have hφj := hφ.dbarPartial j.1
    rw [← integral_add (integrable_l2Fn_mul_compactSupport _ hφj.1.continuous hφj.2.1)
      (integrable_l2Fn_mul_compactSupport _ hφj.1.continuous hφj.2.1)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (u₁.ofLp (J.erase j.1 j.2)) (u₂.ofLp (J.erase j.1 j.2))] with x hx
    change ((u₁.ofLp (J.erase j.1 j.2) + u₂.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
      dbarPartial j.1 φ x = _
    rw [hx, Pi.add_apply, add_mul]
  rw [hlhs, h₁.2 J φ hφ, h₂.2 J φ hφ]
  simp only [hrhs, mul_add, Finset.sum_add_distrib]
  ring

lemma IsDbar.smul {D : Set (Cn n)} {q : ℕ} (c : ℂ) {u : L2Form n q} {f : L2Form n (q + 1)}
    (h : IsDbar D u f) : IsDbar D (c • u) (c • f) := by
  refine ⟨h.1.smul c, fun J φ hφ => ?_⟩
  have hlhs : (∫ x, (((c • f).ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) =
      c * ∫ x, ((f.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (f.ofLp J)] with x hx
    change ((c • f.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x = _
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hrhs : ∀ j : {i // i ∈ J.1},
      (∫ x, (((c • u).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
          dbarPartial j.1 φ x) =
        c * ∫ x, ((u.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x := by
    intro j
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (u.ofLp (J.erase j.1 j.2))] with x hx
    change ((c • u.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x = _
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hlhs, h.2 J φ hφ]
  simp only [hrhs]
  have hpull : (∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
      (c * ∫ x, ((u.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x)) =
      c * ∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, ((u.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hpull]
  ring

lemma IsDbar.neg {D : Set (Cn n)} {q : ℕ} {u : L2Form n q} {f : L2Form n (q + 1)}
    (h : IsDbar D u f) : IsDbar D (-u) (-f) := by
  simpa using h.smul (-1 : ℂ)

lemma IsDbar.sub {D : Set (Cn n)} {q : ℕ} {u₁ u₂ : L2Form n q} {f₁ f₂ : L2Form n (q + 1)}
    (h₁ : IsDbar D u₁ f₁) (h₂ : IsDbar D u₂ f₂) :
    IsDbar D (u₁ - u₂) (f₁ - f₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- `IsDbar D` has closed graph in `L2Form n q × L2Form n (q + 1)`. -/
theorem isClosed_isDbar (D : Set (Cn n)) (q : ℕ) :
    IsClosed {p : L2Form n q × L2Form n (q + 1) | IsDbar D p.1 p.2} := by
  rw [← isSeqClosed_iff_isClosed]
  intro pseq p hmem hlim
  have hlim1 : Tendsto (fun m => (pseq m).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hlim2 : Tendsto (fun m => (pseq m).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hsupp : SupportedIn D p.2 :=
    (isClosed_supportedIn D (q + 1)).isSeqClosed (fun m => (hmem m).1) hlim2
  refine ⟨hsupp, fun J φ hφ => ?_⟩
  have hlhs_tend := tendsto_integral_l2Fn_mul_compactSupport
    (((PiLp.continuous_apply 2 _ J).tendsto p.2).comp hlim2) hφ.1.continuous hφ.2.1
  have hrhs_tend : Tendsto
      (fun m => -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, (((pseq m).1.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x)
      atTop
      (𝓝 (-∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, ((p.1.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x)) := by
    refine Filter.Tendsto.neg (tendsto_finsetSum _ fun j _ => ?_)
    have hφj := hφ.dbarPartial j.1
    exact Filter.Tendsto.const_mul _ (tendsto_integral_l2Fn_mul_compactSupport
      (((PiLp.continuous_apply 2 _ (J.erase j.1 j.2)).tendsto p.1).comp hlim1)
      hφj.1.continuous hφj.2.1)
  exact tendsto_nhds_unique hlhs_tend
    (hrhs_tend.congr fun m => ((hmem m).2 J φ hφ).symm)

/-- In degrees exceeding `n`, `MultiIdx n q` is empty and `L2Form n q` is a subsingleton (`{0}`). -/
private lemma isEmpty_multiIdx_of_lt {q : ℕ} (hq : n < q) : IsEmpty (MultiIdx n q) :=
  ⟨fun J => by
    have hle : J.1.card ≤ n := by simpa using J.1.card_le_univ
    omega⟩

lemma subsingleton_l2Form_of_lt {q : ℕ} (hq : n < q) : Subsingleton (L2Form n q) := by
  have := isEmpty_multiIdx_of_lt (n := n) hq
  exact ⟨fun u v => by ext J : 1; exact isEmptyElim J⟩

/-- Paper convention `T_n = 0`: for `n ≤ q`, every `u : L2Form n q` satisfies `IsDbar D u 0`. -/
theorem isDbar_zero_of_le (D : Set (Cn n)) {q : ℕ} (hq : n ≤ q) (u : L2Form n q) :
    IsDbar D u 0 := by
  have := isEmpty_multiIdx_of_lt (n := n) (q := q + 1) (by omega)
  exact ⟨supportedIn_zero D, fun J => isEmptyElim J⟩

/-- **Functionality of `IsDbar`**: on any open set `D ⊆ ℂⁿ`, weak `∂̄`-derivatives are unique in
`L2Form n (q + 1)`. -/
theorem IsDbar.unique {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {u : L2Form n q} {f₁ f₂ : L2Form n (q + 1)}
    (h₁ : IsDbar D u f₁) (h₂ : IsDbar D u f₂) : f₁ = f₂ := by
  have hd : IsDbar D 0 (f₁ - f₂) := by simpa using h₁.sub h₂
  suffices hzero : f₁ - f₂ = 0 from sub_eq_zero.mp hzero
  ext J : 1
  rw [Lp.ext_iff]
  have h_compl : ∀ᵐ x ∂volume, x ∉ D →
      ((((f₁ - f₂).ofLp J : L2Fn n) : Cn n → ℂ) x) = 0 := by
    have hr : ∀ᵐ x ∂(volume.restrict Dᶜ),
        ((((f₁ - f₂).ofLp J : L2Fn n) : Cn n → ℂ) x) = 0 :=
      (hd.1 J).mono fun _ hx => hx
    rwa [ae_restrict_iff' hD.measurableSet.compl] at hr
  have h_loc : LocallyIntegrableOn
      ((((f₁ - f₂).ofLp J : L2Fn n) : Cn n → ℂ)) D volume :=
    ((Lp.memLp ((f₁ - f₂).ofLp J)).locallyIntegrable one_le_two).locallyIntegrableOn D
  have h_in : ∀ᵐ x ∂volume, x ∈ D →
      ((((f₁ - f₂).ofLp J : L2Fn n) : Cn n → ℂ) x) = 0 := by
    refine hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero h_loc fun χ hχ hχc hχsub => ?_
    have htest : IsTestFn D (fun x => (χ x : ℂ)) := isTestFn_ofReal_comp hχ hχc hχsub
    have heq := hd.2 J (fun x => (χ x : ℂ)) htest
    have hrhs0 : (-∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, (((0 : L2Form n q).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
          dbarPartial j.1 (fun x => (χ x : ℂ)) x) = 0 := by
      simp only [WithLp.ofLp_zero, Pi.zero_apply, integral_zero_l2Fn_mul, mul_zero,
        Finset.sum_const_zero, neg_zero]
    rw [hrhs0] at heq
    have hsmul : (fun x => χ x • (((f₁ - f₂).ofLp J : L2Fn n) : Cn n → ℂ) x) =
        fun x => (((f₁ - f₂).ofLp J : L2Fn n) : Cn n → ℂ) x * (χ x : ℂ) := by
      ext x
      rw [Complex.real_smul, mul_comm]
    rw [hsmul]
    exact heq
  filter_upwards [h_in, h_compl, l2Fn_coeFn_zero] with x hxin hxout hz
  change (((f₁ - f₂).ofLp J : L2Fn n) : Cn n → ℂ) x = (((0 : L2Fn n) : Cn n → ℂ) x)
  rw [hz, Pi.zero_apply]
  by_cases hx : x ∈ D
  · exact hxin hx
  · exact hxout hx

/-- Combinatorial sign identity for `∂̄ ∘ ∂̄ = 0`: for `j < k` in `K`, removing `k` then `j`
produces the opposite shuffle sign to removing `j` then `k`. -/
lemma wedgeSign_erase_swap {K : Finset (Fin n)} {j k : Fin n}
    (hj : j ∈ K) (_hk : k ∈ K) (hjk : j < k) :
    wedgeSign K k * wedgeSign (K.erase k) j =
      -(wedgeSign K j * wedgeSign (K.erase j) k) := by
  unfold wedgeSign
  have hf1 : (K.erase k).filter (· < j) = K.filter (· < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hiK⟩, hij⟩ => ⟨hiK, hij⟩,
      fun ⟨hiK, hij⟩ => ⟨⟨(lt_trans hij hjk).ne, hiK⟩, hij⟩⟩
  have hf2 : K.filter (· < k) = insert j ((K.erase j).filter (· < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hiK, hik⟩
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr ⟨⟨hij, hiK⟩, hik⟩
    · rintro (rfl | ⟨⟨_, hiK⟩, hik⟩)
      · exact ⟨hj, hjk⟩
      · exact ⟨hiK, hik⟩
  have hjnot : j ∉ (K.erase j).filter (· < k) := by simp
  rw [hf1, hf2, Finset.card_insert_of_notMem hjnot, pow_succ]
  ring

/-- **Complex property `∂̄ ∘ ∂̄ = 0`**: if `f = ∂̄u` weakly on `D`, then `∂̄f = 0` weakly on `D`. -/
theorem IsDbar.comp_zero {D : Set (Cn n)} {q : ℕ} {u : L2Form n q} {f : L2Form n (q + 1)}
    (hf : IsDbar D u f) : IsDbar D f 0 := by
  refine ⟨supportedIn_zero D, fun K φ hφ => ?_⟩
  have hlhs : (∫ x, (((0 : L2Form n (q + 1 + 1)).ofLp K : L2Fn n) : Cn n → ℂ) x * φ x) = 0 :=
    integral_zero_l2Fn_mul φ
  rw [hlhs]
  symm
  rw [neg_eq_zero]
  let term : {i // i ∈ K.1} → {i // i ∈ K.1} → ℂ := fun k j =>
    if h : j.1 = k.1 then 0
    else
      have hcard : ((K.1.erase k.1).erase j.1).card = q := by
        have hj_mem : j.1 ∈ K.1.erase k.1 := Finset.mem_erase.mpr ⟨h, j.2⟩
        rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem k.2, K.2]
        omega
      wedgeSign K.1 k.1 * wedgeSign (K.1.erase k.1) j.1 *
        ∫ x, ((u.ofLp ⟨(K.1.erase k.1).erase j.1, hcard⟩ : L2Fn n) : Cn n → ℂ) x *
          dbarPartial j.1 (dbarPartial k.1 φ) x
  have hexpand : (∑ k ∈ K.1.attach, wedgeSign K.1 k.1 *
      ∫ x, ((f.ofLp (K.erase k.1 k.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial k.1 φ x) =
      -∑ k ∈ K.1.attach, ∑ j ∈ K.1.attach, term k j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf.2 (K.erase k.1 k.2) (dbarPartial k.1 φ) (hφ.dbarPartial k.1)]
    rw [mul_neg, ← neg_eq_iff_eq_neg, neg_neg, Finset.mul_sum]
    symm
    have hfilt : (∑ j ∈ K.1.attach, term k j) =
        ∑ j ∈ K.1.attach.filter (fun j => j.1 ≠ k.1), term k j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      have heq : j.1 = k.1 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
      dsimp only [term]
      simp only [heq, ↓reduceDIte]
    rw [hfilt]
    refine Finset.sum_bij
      (fun j hj => (⟨j.1, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩⟩ :
        {i // i ∈ (K.erase k.1 k.2).1}))
      ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_attach _ _
    · intro j₁ _ j₂ _ h
      exact Subtype.ext (congrArg (Subtype.val : {i // i ∈ (K.erase k.1 k.2).1} → Fin n) h)
    · intro j' _
      have hj'ne : j'.1 ≠ k.1 := (Finset.mem_erase.mp j'.2).1
      have hj'K : j'.1 ∈ K.1 := (Finset.mem_erase.mp j'.2).2
      exact ⟨⟨j'.1, hj'K⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hj'ne⟩, Subtype.ext rfl⟩
    · intro j hj
      have hjne : j.1 ≠ k.1 := (Finset.mem_filter.mp hj).2
      dsimp only [term]
      simp only [hjne, ↓reduceDIte]
      rw [mul_assoc]
      rfl
  rw [hexpand, neg_eq_zero]
  have hskew_lt : ∀ (k j : {i // i ∈ K.1}), j.1 < k.1 → term k j = -term j k := by
    intro k j hjk
    have hjne : j.1 ≠ k.1 := hjk.ne
    have hkne : k.1 ≠ j.1 := hjk.ne'
    dsimp only [term]
    simp only [hjne, hkne, ↓reduceDIte]
    have hkj_card : ((K.1.erase k.1).erase j.1).card = q := by
      have hj_mem : j.1 ∈ K.1.erase k.1 := Finset.mem_erase.mpr ⟨hjne, j.2⟩
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem k.2, K.2]
      omega
    have hjk_card : ((K.1.erase j.1).erase k.1).card = q := by
      have hk_mem : k.1 ∈ K.1.erase j.1 := Finset.mem_erase.mpr ⟨hkne, k.2⟩
      rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem j.2, K.2]
      omega
    have hidx : (⟨(K.1.erase k.1).erase j.1, hkj_card⟩ : MultiIdx n q) =
        ⟨(K.1.erase j.1).erase k.1, hjk_card⟩ := Subtype.ext Finset.erase_right_comm
    have hcomm_int : (∫ x, ((u.ofLp ⟨(K.1.erase k.1).erase j.1, hkj_card⟩ : L2Fn n) : Cn n → ℂ) x *
          dbarPartial j.1 (dbarPartial k.1 φ) x) =
        ∫ x, ((u.ofLp ⟨(K.1.erase j.1).erase k.1, hjk_card⟩ : L2Fn n) : Cn n → ℂ) x *
          dbarPartial k.1 (dbarPartial j.1 φ) x := by
      rw [hidx]
      congr 1; ext x
      rw [dbarPartial_comm (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))) j.1 k.1 x]
    rw [hcomm_int, wedgeSign_erase_swap j.2 k.2 hjk]
    ring
  have hskew : ∀ k j : {i // i ∈ K.1}, term k j + term j k = 0 := by
    intro k j
    rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
    · rw [hskew_lt k j hlt]; ring
    · have hjk : j = k := Subtype.ext heq
      subst hjk
      simp [term]
    · rw [hskew_lt j k hgt]; ring
  have hdouble : (∑ k ∈ K.1.attach, ∑ j ∈ K.1.attach, term k j) +
      (∑ k ∈ K.1.attach, ∑ j ∈ K.1.attach, term k j) = 0 := by
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => hskew k j
  have htwo : (2 : ℂ) * (∑ k ∈ K.1.attach, ∑ j ∈ K.1.attach, term k j) = 0 := by
    rwa [two_mul]
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-! ### `IsDbarClosed` and `IsHarmonicOn` API -/

lemma isDbarClosed_zero (D : Set (Cn n)) {q : ℕ} : IsDbarClosed D (0 : L2Form n q) :=
  ⟨supportedIn_zero D, isDbar_zero D⟩

lemma IsDbarClosed.add {D : Set (Cn n)} {q : ℕ} {u v : L2Form n q}
    (hu : IsDbarClosed D u) (hv : IsDbarClosed D v) : IsDbarClosed D (u + v) :=
  ⟨hu.1.add hv.1, by simpa using hu.2.add hv.2⟩

lemma IsDbarClosed.smul {D : Set (Cn n)} {q : ℕ} (c : ℂ) {u : L2Form n q}
    (hu : IsDbarClosed D u) : IsDbarClosed D (c • u) :=
  ⟨hu.1.smul c, by simpa using hu.2.smul c⟩

lemma IsDbarClosed.neg {D : Set (Cn n)} {q : ℕ} {u : L2Form n q}
    (hu : IsDbarClosed D u) : IsDbarClosed D (-u) :=
  ⟨hu.1.neg, by simpa using hu.2.neg⟩

lemma IsDbarClosed.sub {D : Set (Cn n)} {q : ℕ} {u v : L2Form n q}
    (hu : IsDbarClosed D u) (hv : IsDbarClosed D v) : IsDbarClosed D (u - v) :=
  ⟨hu.1.sub hv.1, by simpa using hu.2.sub hv.2⟩

lemma IsDbar.isDbarClosed {D : Set (Cn n)} {q : ℕ} {u : L2Form n q} {f : L2Form n (q + 1)}
    (hf : IsDbar D u f) : IsDbarClosed D f :=
  ⟨hf.1, hf.comp_zero⟩

theorem isClosed_isDbarClosed (D : Set (Cn n)) (q : ℕ) :
    IsClosed {u : L2Form n q | IsDbarClosed D u} :=
  (isClosed_supportedIn D q).inter
    ((isClosed_isDbar D q).preimage (continuous_id.prodMk continuous_const))

/-- `IsHarmonicOn` respects almost-everywhere equality on open sets `U`. -/
lemma IsHarmonicOn.congr_ae {U : Set (Cn n)} (hU : IsOpen U) {h₁ h₂ : Cn n → ℂ}
    (h_ae : h₁ =ᵐ[volume.restrict U] h₂) (hh : IsHarmonicOn U h₁) :
    IsHarmonicOn U h₂ := by
  intro φ hφ
  rw [← hh φ hφ]
  have hU_ae : ∀ᵐ x ∂volume, x ∈ U → h₁ x = h₂ x :=
    (ae_restrict_iff' hU.measurableSet).mp h_ae
  refine integral_congr_ae ?_
  filter_upwards [hU_ae] with x hx
  by_cases hxU : x ∈ U
  · rw [hx hxU]
  · have hout : ∀ j : Fin n, dPartial j (dbarPartial j φ) x = 0 := by
      intro j
      have hxnot : x ∉ tsupport (dPartial j (dbarPartial j φ)) :=
        fun hm => hxU (((hφ.dbarPartial j).dPartial j).2.2 hm)
      exact image_eq_zero_of_notMem_tsupport hxnot
    simp [hout]

lemma isHarmonicOn_zero (U : Set (Cn n)) : IsHarmonicOn U (0 : Cn n → ℂ) := by
  intro _ _
  simp

lemma IsHarmonicOn.smul {U : Set (Cn n)} (c : ℂ) {h : Cn n → ℂ} (hh : IsHarmonicOn U h) :
    IsHarmonicOn U (c • h) := by
  intro φ hφ
  have heq : (fun x => (c • h) x * ∑ j : Fin n, dPartial j (dbarPartial j φ) x) =
      fun x => c * (h x * ∑ j : Fin n, dPartial j (dbarPartial j φ) x) := by
    ext x; simp [Pi.smul_apply, mul_assoc]
  rw [heq, integral_const_mul, hh φ hφ, mul_zero]

lemma IsTestFn.finset_sum {ι : Type*} (s : Finset ι) {D : Set (Cn n)} {f : ι → Cn n → ℂ}
    (hf : ∀ i ∈ s, IsTestFn D (f i)) :
    IsTestFn D (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun x : Cn n => ∑ i ∈ (∅ : Finset ι), f i x) = 0 := by ext x; simp
      rw [h0]
      exact isTestFn_zero D
  | @insert a s ha ih =>
      have h_eq : (fun x => ∑ i ∈ insert a s, f i x) =
          (f a + fun x => ∑ i ∈ s, f i x) := by
        ext x; simp [Finset.sum_insert ha]
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsHarmonicOn.add {U : Set (Cn n)} {h₁ h₂ : Cn n → ℂ}
    (hl₁ : LocallyIntegrableOn h₁ U volume) (hl₂ : LocallyIntegrableOn h₂ U volume)
    (hh₁ : IsHarmonicOn U h₁) (hh₂ : IsHarmonicOn U h₂) :
    IsHarmonicOn U (h₁ + h₂) := by
  intro φ hφ
  let Lφ : Cn n → ℂ := fun x => ∑ j : Fin n, dPartial j (dbarPartial j φ) x
  have hLφ : IsTestFn U Lφ :=
    IsTestFn.finset_sum Finset.univ fun j _ => (hφ.dbarPartial j).dPartial j
  have hint : ∀ h : Cn n → ℂ, LocallyIntegrableOn h U volume →
      Integrable (fun x => h x * Lφ x) volume := by
    intro h hl
    have hi_on : IntegrableOn (fun x => h x * Lφ x) (tsupport Lφ) volume :=
      (hl.integrableOn_compact_subset hLφ.2.2 hLφ.2.1).mul_continuousOn
        hLφ.1.continuous.continuousOn hLφ.2.1
    rw [← integrable_indicator_iff (isClosed_tsupport Lφ).measurableSet] at hi_on
    refine hi_on.congr ?_
    filter_upwards with x
    by_cases hx : x ∈ tsupport Lφ
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  have h_add : (fun x => (h₁ + h₂) x * Lφ x) =
      fun x => h₁ x * Lφ x + h₂ x * Lφ x := by
    ext x; simp [add_mul]
  change ∫ x, (h₁ + h₂) x * Lφ x = 0
  rw [h_add, integral_add (hint h₁ hl₁) (hint h₂ hl₂)]
  exact add_eq_zero_iff_eq_neg.mpr (by rw [hh₁ φ hφ, hh₂ φ hφ, neg_zero])

/-- Classical `C²` harmonic functions satisfy `IsHarmonicOn U` for any open `U ⊆ ℂⁿ`. -/
theorem isHarmonicOn_of_contDiff {U : Set (Cn n)} {h : Cn n → ℂ}
    (hh_c2 : ContDiff ℝ 2 h)
    (hh_lap : ∀ x ∈ U, ∑ j : Fin n, dPartial j (dbarPartial j h) x = 0) :
    IsHarmonicOn U h := by
  intro φ hφ
  have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hh_c1 : ContDiffOn ℝ 1 h univ := (hh_c2.of_le (by norm_num)).contDiffOn
  have h_each : ∀ j : Fin n, Integrable (fun x => h x * dPartial j (dbarPartial j φ) x) volume := by
    intro j
    have hcd := contDiff_mul_isTestFn isOpen_univ hh_c1
      (((hφ.dbarPartial j).dPartial j).mono (subset_univ U))
    exact hcd.1.continuous.integrable_of_hasCompactSupport hcd.2.1
  have h_sum : (fun x => h x * ∑ j : Fin n, dPartial j (dbarPartial j φ) x) =
      fun x => ∑ j : Fin n, h x * dPartial j (dbarPartial j φ) x := by
    ext x; rw [Finset.mul_sum]
  rw [h_sum, integral_finsetSum _ fun j _ => h_each j]
  have h_ibp : ∀ j : Fin n,
      (∫ x, h x * dPartial j (dbarPartial j φ) x) =
        ∫ x, dPartial j (dbarPartial j h) x * φ x := by
    intro j
    have hj_c1 : ContDiffOn ℝ 1 (dPartial j h) univ :=
      (contDiff_dPartial hh_c2 h12 j).contDiffOn
    have hibp1 := integral_dPartial_mul_eq_neg isOpen_univ hh_c1
      ((hφ.dbarPartial j).mono (subset_univ U)) j
    have hibp2 := integral_dbarPartial_mul_eq_neg isOpen_univ hj_c1
      (hφ.mono (subset_univ U)) j
    have hstep : (∫ x, h x * dPartial j (dbarPartial j φ) x) =
        ∫ x, dbarPartial j (dPartial j h) x * φ x :=
      (by rw [hibp2, hibp1, neg_neg] : (∫ x, dbarPartial j (dPartial j h) x * φ x) = _).symm
    rw [hstep]
    congr 1; ext x
    rw [dPartial_dbarPartial_comm hh_c2 j j x]
  simp_rw [h_ibp]
  have h_each2 : ∀ j : Fin n,
      Integrable (fun x => dPartial j (dbarPartial j h) x * φ x) volume := by
    intro j
    have h01 : (0 : ℕ∞ω) + 1 ≤ 1 := by simp
    have hcont : Continuous (dPartial j (dbarPartial j h)) :=
      (contDiff_dPartial (contDiff_dbarPartial hh_c2 h12 j) h01 j).continuous
    exact (hcont.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  rw [← integral_finsetSum _ fun j _ => h_each2 j]
  have hzero_fn : (fun x => ∑ j : Fin n, dPartial j (dbarPartial j h) x * φ x) = fun _ => 0 := by
    ext x
    rw [← Finset.sum_mul]
    by_cases hxU : x ∈ U
    · simp [hh_lap x hxU]
    · have hxnot : x ∉ tsupport φ := fun hm => hxU (hφ.2.2 hm)
      simp [image_eq_zero_of_notMem_tsupport hxnot]
  simp [hzero_fn]

/-! ## Section 3: Classical `∂̄` Sanity Check & Density of Smooth Compactly Supported Test Forms -/

/-- Promote a continuous compactly supported function on `ℂⁿ` to `L2Fn n`. -/
noncomputable def testFnToL2 {φ : Cn n → ℂ}
    (hcont : Continuous φ) (hcs : HasCompactSupport φ) : L2Fn n :=
  (hcont.memLp_of_hasCompactSupport (μ := volume) (p := 2) hcs).toLp φ

lemma coeFn_testFnToL2 {φ : Cn n → ℂ} (hcont : Continuous φ) (hcs : HasCompactSupport φ) :
    (testFnToL2 hcont hcs : Cn n → ℂ) =ᵐ[volume] φ :=
  MemLp.coeFn_toLp _

/-- Promote a coefficient family of test functions on `D` to `L2Form n q`. -/
noncomputable def testFormToL2 {D : Set (Cn n)} {q : ℕ}
    (u : MultiIdx n q → Cn n → ℂ) (hu : ∀ I, IsTestFn D (u I)) : L2Form n q :=
  WithLp.toLp 2 fun I => testFnToL2 (hu I).1.continuous (hu I).2.1

@[simp]
lemma testFormToL2_ofLp {D : Set (Cn n)} {q : ℕ}
    (u : MultiIdx n q → Cn n → ℂ) (hu : ∀ I, IsTestFn D (u I)) (I : MultiIdx n q) :
    (testFormToL2 u hu).ofLp I = testFnToL2 (hu I).1.continuous (hu I).2.1 := rfl

lemma supportedIn_testFormToL2 {D : Set (Cn n)} {q : ℕ}
    (u : MultiIdx n q → Cn n → ℂ) (hu : ∀ I, IsTestFn D (u I)) :
    SupportedIn D (testFormToL2 u hu) := by
  intro I
  let K : Set (Cn n) := tsupport (u I)
  have hK_meas : MeasurableSet Kᶜ := (isClosed_tsupport (u I)).measurableSet.compl
  have hae_K : (((testFormToL2 u hu).ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Kᶜ] 0 := by
    rw [testFormToL2_ofLp]
    filter_upwards [ae_restrict_of_ae (coeFn_testFnToL2 (hu I).1.continuous (hu I).2.1),
      ae_restrict_mem hK_meas] with x hx hxK
    rw [hx, Pi.zero_apply]
    exact image_eq_zero_of_notMem_tsupport hxK
  have hle : volume.restrict Dᶜ ≤ volume.restrict Kᶜ :=
    Measure.restrict_mono (compl_subset_compl.mpr (hu I).2.2) le_rfl
  exact hae_K.filter_mono (ae_mono_le hle)

/-- Pointwise classical `∂̄` of a `(0,q)`-form coefficient family:
`(∂̄u)_J(x) = ∑_{j ∈ J} ε(j, J) (∂ u_{J∖{j}} / ∂z̄_j)(x)`. -/
noncomputable def classicalDbarCoeff {q : ℕ}
    (u : MultiIdx n q → Cn n → ℂ) (J : MultiIdx n (q + 1)) (x : Cn n) : ℂ :=
  ∑ j ∈ J.1.attach, wedgeSign J.1 j.1 * dbarPartial j.1 (u (J.erase j.1 j.2)) x

lemma isTestFn_classicalDbarCoeff {D : Set (Cn n)} {q : ℕ}
    {u : MultiIdx n q → Cn n → ℂ} (hu : ∀ I, IsTestFn D (u I)) (J : MultiIdx n (q + 1)) :
    IsTestFn D (classicalDbarCoeff u J) :=
  IsTestFn.finset_sum J.1.attach fun j _ =>
    ((hu (J.erase j.1 j.2)).dbarPartial j.1).smul (wedgeSign J.1 j.1)

/-- **Sanity Check**: for every smooth compactly supported `(0,q)`-form `u`
with support inside `D`, the distributional `IsDbar D` relation holds with its classical `∂̄`. -/
theorem isDbar_testForm {D : Set (Cn n)} {q : ℕ}
    (u : MultiIdx n q → Cn n → ℂ) (hu : ∀ I, IsTestFn D (u I)) :
    IsDbar D (testFormToL2 u hu)
      (testFormToL2 (classicalDbarCoeff u) (isTestFn_classicalDbarCoeff hu)) := by
  refine ⟨supportedIn_testFormToL2 _ _, fun J φ hφ => ?_⟩
  have hJ_test := isTestFn_classicalDbarCoeff hu J
  have hlhs_ae :
      (∫ x, (((testFormToL2 (classicalDbarCoeff u)
          (isTestFn_classicalDbarCoeff hu)).ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) =
        ∫ x, classicalDbarCoeff u J x * φ x := by
    rw [testFormToL2_ofLp]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_testFnToL2 hJ_test.1.continuous hJ_test.2.1] with x hx
    rw [hx]
  rw [hlhs_ae]
  have h_expand : (fun x => classicalDbarCoeff u J x * φ x) =
      fun x => ∑ j ∈ J.1.attach,
        wedgeSign J.1 j.1 * (dbarPartial j.1 (u (J.erase j.1 j.2)) x * φ x) := by
    ext x
    unfold classicalDbarCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h_int_j : ∀ j ∈ J.1.attach,
      Integrable (fun x => wedgeSign J.1 j.1 *
        (dbarPartial j.1 (u (J.erase j.1 j.2)) x * φ x)) volume := by
    intro j _
    have hdj := (hu (J.erase j.1 j.2)).dbarPartial j.1
    exact ((hdj.1.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport
      hφ.2.1.mul_left).const_mul _
  rw [h_expand, integral_finsetSum J.1.attach h_int_j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  have hu_c1 : ContDiffOn ℝ 1 (u (J.erase j.1 j.2)) univ :=
    ((hu (J.erase j.1 j.2)).1.of_le (by simp)).contDiffOn
  rw [integral_dbarPartial_mul_eq_neg isOpen_univ hu_c1 (hφ.mono (subset_univ D)) j.1]
  have hrhs_ae :
      (∫ x, u (J.erase j.1 j.2) x * dbarPartial j.1 φ x) =
        ∫ x, (((testFormToL2 u hu).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
          dbarPartial j.1 φ x := by
    rw [testFormToL2_ofLp]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_testFnToL2 (hu (J.erase j.1 j.2)).1.continuous
      (hu (J.erase j.1 j.2)).2.1] with x hx
    rw [hx]
  rw [hrhs_ae, mul_neg]

/-- General `C¹` characterization on open sets: if `u` agrees a.e. on `D` with a `C¹(D)` family
`u_cl` and `f` (supported in `D`) agrees a.e. on `D` with `classicalDbarCoeff u_cl`, then
`IsDbar D u f` holds. -/
theorem isDbar_of_contDiffOn {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {u : L2Form n q} {f : L2Form n (q + 1)}
    (u_cl : MultiIdx n q → Cn n → ℂ)
    (hf_supp : SupportedIn D f)
    (hu_c1 : ∀ I, ContDiffOn ℝ 1 (u_cl I) D)
    (hu_ae : ∀ I, ((u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D] u_cl I)
    (hf_ae : ∀ J, ((f.ofLp J : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D] classicalDbarCoeff u_cl J) :
    IsDbar D u f := by
  refine ⟨hf_supp, fun J φ hφ => ?_⟩
  have hlhs : (∫ x, ((f.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) =
      ∫ x, classicalDbarCoeff u_cl J x * φ x := by
    have hD_ae : ∀ᵐ x ∂volume, x ∈ D →
        ((f.ofLp J : L2Fn n) : Cn n → ℂ) x = classicalDbarCoeff u_cl J x :=
      (ae_restrict_iff' hD.measurableSet).mp (hf_ae J)
    refine integral_congr_ae ?_
    filter_upwards [hD_ae] with x hx
    by_cases hxD : x ∈ D
    · rw [hx hxD]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxD (hφ.2.2 hm)
      simp [hφ0]
  rw [hlhs]
  have h_expand : (fun x => classicalDbarCoeff u_cl J x * φ x) =
      fun x => ∑ j ∈ J.1.attach,
        wedgeSign J.1 j.1 * (dbarPartial j.1 (u_cl (J.erase j.1 j.2)) x * φ x) := by
    ext x; unfold classicalDbarCoeff; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h_int_j : ∀ j ∈ J.1.attach,
      Integrable (fun x => wedgeSign J.1 j.1 *
        (dbarPartial j.1 (u_cl (J.erase j.1 j.2)) x * φ x)) volume := by
    intro j _
    let ψ := u_cl (J.erase j.1 j.2)
    have hψ := hu_c1 (J.erase j.1 j.2)
    have hi_fv : ∀ v : Cn n, Integrable (fun x => fderiv ℝ ψ x v * φ x) volume := by
      intro v
      obtain ⟨hcd, hc, hleib⟩ := contDiff_mul_isTestFn hD hψ hφ
      have hi_tot : Integrable (fun x => fderiv ℝ (fun y => ψ y * φ y) x v) volume :=
        (cont_fderiv_apply_of_c1 hcd v).integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply hc v)
      have hsupp : tsupport (fun x => fderiv ℝ φ x v) ⊆ D :=
        (tsupport_fderiv_apply_subset φ v).trans hφ.2.2
      have hcd2 := contDiff_mul_isTestFn hD hψ
        ⟨contDiff_fderiv_apply hφ.1 (by simp) v, hasCompactSupport_fderiv_apply hφ.2.1 v, hsupp⟩
      have hi2 : Integrable (fun x => ψ x * fderiv ℝ φ x v) volume :=
        hcd2.1.continuous.integrable_of_hasCompactSupport hcd2.2.1
      have h_eq : (fun x => fderiv ℝ ψ x v * φ x) =
          fun x => fderiv ℝ (fun y => ψ y * φ y) x v - ψ x * fderiv ℝ φ x v := by
        ext x; rw [hleib x v]; ring
      rw [h_eq]; exact hi_tot.sub hi2
    have h_eq : (fun x => dbarPartial j.1 ψ x * φ x) =
        fun x => (1 / 2 : ℂ) * (fderiv ℝ ψ x (EuclideanSpace.single j.1 1) * φ x +
          Complex.I * (fderiv ℝ ψ x (EuclideanSpace.single j.1 Complex.I) * φ x)) := by
      ext x; unfold dbarPartial; ring
    refine Integrable.const_mul ?_ _
    rw [h_eq]
    exact ((hi_fv _).add ((hi_fv _).const_mul _)).const_mul _
  rw [h_expand, integral_finsetSum J.1.attach h_int_j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_dbarPartial_mul_eq_neg hD (hu_c1 (J.erase j.1 j.2)) hφ j.1]
  have hrhs : (∫ x, u_cl (J.erase j.1 j.2) x * dbarPartial j.1 φ x) =
      ∫ x, ((u.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x := by
    have hD_ae : ∀ᵐ x ∂volume, x ∈ D →
        ((u.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x = u_cl (J.erase j.1 j.2) x :=
      (ae_restrict_iff' hD.measurableSet).mp (hu_ae (J.erase j.1 j.2))
    refine integral_congr_ae ?_
    filter_upwards [hD_ae] with x hx
    by_cases hxD : x ∈ D
    · rw [hx hxD]
    · have h0 : dbarPartial j.1 φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hxD ((hφ.dbarPartial j.1).2.2 hm)
      simp [h0]
  rw [hrhs, mul_neg]

/-- Unit-ball sanity check: any `L²` `(0,0)`-form supported in the unit ball `B(0,1) ⊂ ℂⁿ` whose
coefficient agrees on `B(0,1)` with a `C¹` CR/holomorphic function (`∂f/∂z̄_j = 0` on `B(0,1)`)
is `∂̄`-closed (`IsDbarClosed (Metric.ball 0 1) u`). -/
theorem isDbarClosed_ball_of_dbarPartial_eq_zero {u : L2Form n 0}
    (hu_supp : SupportedIn (Metric.ball (0 : Cn n) 1) u)
    (f : Cn n → ℂ) (hf_c1 : ContDiffOn ℝ 1 f (Metric.ball 0 1))
    (hf_holo : ∀ j : Fin n, ∀ x ∈ Metric.ball (0 : Cn n) 1, dbarPartial j f x = 0)
    (hu_ae : ∀ I : MultiIdx n 0,
      ((u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (Metric.ball 0 1)] f) :
    IsDbarClosed (Metric.ball (0 : Cn n) 1) u := by
  refine ⟨hu_supp, isDbar_of_contDiffOn Metric.isOpen_ball (fun _ => f)
    (supportedIn_zero _) (fun _ => hf_c1) hu_ae fun J => ?_⟩
  have hz : ∀ x ∈ Metric.ball (0 : Cn n) 1,
      classicalDbarCoeff (fun _ : MultiIdx n 0 => f) J x = 0 := by
    intro x hx
    unfold classicalDbarCoeff
    exact Finset.sum_eq_zero fun j _ => by simp [hf_holo j.1 x hx]
  filter_upwards [ae_restrict_of_ae l2Fn_coeFn_zero,
    ae_restrict_mem measurableSet_ball] with x hx0 hxB
  change (((0 : L2Fn n) : Cn n → ℂ) x) = _
  rw [hx0, Pi.zero_apply, hz x hxB]

/-- **Density of smooth test forms (orthogonal complement form)**: on an open set `D ⊆ ℂⁿ`, any
`h : L2Form n q` supported in `D` that is `L²`-orthogonal to all smooth compactly supported test
forms in `D` vanishes in `L2Form n q`. -/
theorem eq_zero_of_inner_testFormToL2_eq_zero {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {h : L2Form n q} (hh : SupportedIn D h)
    (horth : ∀ (u : MultiIdx n q → Cn n → ℂ) (hu : ∀ I, IsTestFn D (u I)),
      ⟪testFormToL2 u hu, h⟫_ℂ = 0) :
    h = 0 := by
  classical
  ext I : 1
  rw [Lp.ext_iff]
  have h_compl : ∀ᵐ x ∂volume, x ∉ D → (((h.ofLp I : L2Fn n) : Cn n → ℂ) x) = 0 := by
    have hr : ∀ᵐ x ∂(volume.restrict Dᶜ), (((h.ofLp I : L2Fn n) : Cn n → ℂ) x) = 0 :=
      (hh I).mono fun _ hx => hx
    rwa [ae_restrict_iff' hD.measurableSet.compl] at hr
  have h_loc : LocallyIntegrableOn (((h.ofLp I : L2Fn n) : Cn n → ℂ)) D volume :=
    ((Lp.memLp (h.ofLp I)).locallyIntegrable one_le_two).locallyIntegrableOn D
  have h_in : ∀ᵐ x ∂volume, x ∈ D → (((h.ofLp I : L2Fn n) : Cn n → ℂ) x) = 0 := by
    refine hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero h_loc fun χ hχ hχc hχsub => ?_
    let u : MultiIdx n q → Cn n → ℂ := fun I' x => if I' = I then (χ x : ℂ) else 0
    have hu : ∀ I', IsTestFn D (u I') := by
      intro I'
      by_cases hI : I' = I
      · have heq : u I' = fun x => (χ x : ℂ) := by ext x; simp [u, hI]
        rw [heq]
        exact isTestFn_ofReal_comp hχ hχc hχsub
      · have heq : u I' = 0 := by ext x; simp [u, hI]
        rw [heq]
        exact isTestFn_zero D
    have h0 := horth u hu
    rw [PiLp.inner_apply] at h0
    have hsum_single : (∑ I' : MultiIdx n q,
        ⟪(testFormToL2 u hu).ofLp I', h.ofLp I'⟫_ℂ) =
        ⟪(testFormToL2 u hu).ofLp I, h.ofLp I⟫_ℂ := by
      refine Finset.sum_eq_single I (fun I' _ hne => ?_) (fun hnot => (hnot (Finset.mem_univ I)).elim)
      have hu0 : (testFormToL2 u hu).ofLp I' = 0 := by
        rw [testFormToL2_ofLp, Lp.ext_iff]
        filter_upwards [coeFn_testFnToL2 (hu I').1.continuous (hu I').2.1,
          l2Fn_coeFn_zero] with x hx hz
        rw [hx, hz, Pi.zero_apply]
        simp [u, hne]
      rw [hu0, inner_zero_left]
    rw [hsum_single, L2.inner_def] at h0
    have hcongr : (∫ x, ⟪(((testFormToL2 u hu).ofLp I : L2Fn n) : Cn n → ℂ) x,
        ((h.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ) =
        ∫ x, χ x • (((h.ofLp I : L2Fn n) : Cn n → ℂ) x) := by
      rw [testFormToL2_ofLp]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (hu I).1.continuous (hu I).2.1] with x hx
      rw [hx]
      simp [u, RCLike.inner_apply, Complex.real_smul, mul_comm]
    rwa [← hcongr]
  filter_upwards [h_in, h_compl, l2Fn_coeFn_zero] with x hxin hxout hz
  change (((h.ofLp I : L2Fn n) : Cn n → ℂ) x) = (((0 : L2Fn n) : Cn n → ℂ) x)
  rw [hz, Pi.zero_apply]
  by_cases hx : x ∈ D
  · exact hxin hx
  · exact hxout hx

/-! ## Section 4: `IsDbarStar`, `InV`, and `Qform` — Functionality & Quadratic Form API -/

lemma isDbarStar_zero (D : Set (Cn n)) {q : ℕ} :
    IsDbarStar D (0 : L2Form n (q + 1)) (0 : L2Form n q) :=
  ⟨supportedIn_zero D, fun _ _ _ _ => by simp⟩

lemma IsDbarStar.add {D : Set (Cn n)} {q : ℕ}
    {u₁ u₂ : L2Form n (q + 1)} {g₁ g₂ : L2Form n q}
    (h₁ : IsDbarStar D u₁ g₁) (h₂ : IsDbarStar D u₂ g₂) :
    IsDbarStar D (u₁ + u₂) (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, fun w f hw hwf => ?_⟩
  rw [inner_add_right, inner_add_right, h₁.2 w f hw hwf, h₂.2 w f hw hwf]

lemma IsDbarStar.smul {D : Set (Cn n)} {q : ℕ} (c : ℂ)
    {u : L2Form n (q + 1)} {g : L2Form n q}
    (h : IsDbarStar D u g) : IsDbarStar D (c • u) (c • g) := by
  refine ⟨h.1.smul c, fun w f hw hwf => ?_⟩
  rw [inner_smul_right, inner_smul_right, h.2 w f hw hwf]

lemma IsDbarStar.neg {D : Set (Cn n)} {q : ℕ} {u : L2Form n (q + 1)} {g : L2Form n q}
    (h : IsDbarStar D u g) : IsDbarStar D (-u) (-g) := by
  simpa using h.smul (-1 : ℂ)

lemma IsDbarStar.sub {D : Set (Cn n)} {q : ℕ}
    {u₁ u₂ : L2Form n (q + 1)} {g₁ g₂ : L2Form n q}
    (h₁ : IsDbarStar D u₁ g₁) (h₂ : IsDbarStar D u₂ g₂) :
    IsDbarStar D (u₁ - u₂) (g₁ - g₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- `IsDbarStar D` has closed graph in `L2Form n (q + 1) × L2Form n q`. -/
theorem isClosed_isDbarStar (D : Set (Cn n)) (q : ℕ) :
    IsClosed {p : L2Form n (q + 1) × L2Form n q | IsDbarStar D p.1 p.2} := by
  rw [← isSeqClosed_iff_isClosed]
  intro pseq p hmem hlim
  have hlim1 : Tendsto (fun m => (pseq m).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hlim2 : Tendsto (fun m => (pseq m).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  refine ⟨(isClosed_supportedIn D q).isSeqClosed (fun m => (hmem m).1) hlim2, fun w f hw hwf => ?_⟩
  have hlhs : Tendsto (fun m => ⟪f, (pseq m).1⟫_ℂ) atTop (𝓝 ⟪f, p.1⟫_ℂ) :=
    ((continuous_const.inner continuous_id).tendsto p.1).comp hlim1
  have hrhs : Tendsto (fun m => ⟪w, (pseq m).2⟫_ℂ) atTop (𝓝 ⟪w, p.2⟫_ℂ) :=
    ((continuous_const.inner continuous_id).tendsto p.2).comp hlim2
  exact tendsto_nhds_unique hlhs (hrhs.congr fun m => ((hmem m).2 w f hw hwf).symm)

/-- **Functionality of `IsDbarStar`**: on any open set `D ⊆ ℂⁿ`, the Hilbert-space adjoint value
`g = ∂̄*u` is unique in `L2Form n q`. -/
theorem IsDbarStar.unique {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {u : L2Form n (q + 1)} {g₁ g₂ : L2Form n q}
    (h₁ : IsDbarStar D u g₁) (h₂ : IsDbarStar D u g₂) : g₁ = g₂ := by
  have hd : IsDbarStar D 0 (g₁ - g₂) := by simpa using h₁.sub h₂
  suffices hzero : g₁ - g₂ = 0 from sub_eq_zero.mp hzero
  refine eq_zero_of_inner_testFormToL2_eq_zero hD hd.1 fun w hw => ?_
  have hw_supp := supportedIn_testFormToL2 w hw
  have hw_dbar := isDbar_testForm w hw
  have heq := hd.2 (testFormToL2 w hw) _ hw_supp hw_dbar
  simpa using heq.symm

/-- Every `g` in the range of `∂̄*` is orthogonal to `ker ∂̄` (paper, §8.2, line 2220). -/
lemma IsDbarStar.inner_eq_zero_of_isDbarClosed {D : Set (Cn n)} {q : ℕ}
    {u : L2Form n (q + 1)} {g w : L2Form n q}
    (hu : IsDbarStar D u g) (hw : IsDbarClosed D w) : ⟪w, g⟫_ℂ = 0 := by
  simpa using (hu.2 w 0 hw.1 hw.2).symm

lemma memLp_indicator_l2Fn {U : Set (Cn n)} (hU : MeasurableSet U) (f : L2Fn n) :
    MemLp (U.indicator (f : Cn n → ℂ)) 2 volume :=
  (Lp.memLp f).indicator hU

/-- Indicator restriction of a scalar `L²` function to a measurable set `U`. -/
noncomputable def restrictFn (U : Set (Cn n)) (hU : MeasurableSet U) (f : L2Fn n) : L2Fn n :=
  (memLp_indicator_l2Fn hU f).toLp (U.indicator (f : Cn n → ℂ))

lemma coeFn_restrictFn {U : Set (Cn n)} (hU : MeasurableSet U) (f : L2Fn n) :
    (restrictFn U hU f : Cn n → ℂ) =ᵐ[volume] U.indicator (f : Cn n → ℂ) := by
  unfold restrictFn
  exact MemLp.coeFn_toLp _

/-- Coefficientwise indicator restriction of an `L2Form` to a measurable set `U`. -/
noncomputable def restrictForm (U : Set (Cn n)) (hU : MeasurableSet U) {q : ℕ}
    (u : L2Form n q) : L2Form n q :=
  WithLp.toLp 2 fun I => restrictFn U hU (u.ofLp I)

@[simp]
lemma restrictForm_ofLp (U : Set (Cn n)) (hU : MeasurableSet U) {q : ℕ}
    (u : L2Form n q) (I : MultiIdx n q) :
    (restrictForm U hU u).ofLp I = restrictFn U hU (u.ofLp I) := rfl

lemma supportedIn_restrictForm {U : Set (Cn n)} (hU : MeasurableSet U) {q : ℕ}
    (u : L2Form n q) : SupportedIn U (restrictForm U hU u) := by
  intro I
  rw [restrictForm_ofLp]
  filter_upwards [ae_restrict_of_ae (coeFn_restrictFn hU (u.ofLp I)),
    ae_restrict_mem hU.compl] with x hx hxU
  rw [hx, Pi.zero_apply, indicator_of_notMem hxU]

lemma inner_restrictForm_of_supportedIn {U : Set (Cn n)} (hU : MeasurableSet U) {q : ℕ}
    (w v : L2Form n q) (hv : SupportedIn U v) :
    ⟪restrictForm U hU w, v⟫_ℂ = ⟪w, v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [restrictForm_ofLp, L2.inner_def, L2.inner_def]
  have hvU : ∀ᵐ x ∂volume, x ∉ U → ((v.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 := by
    have hr : ∀ᵐ x ∂(volume.restrict Uᶜ), ((v.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
      (hv I).mono fun _ hx => hx
    rwa [ae_restrict_iff' hU.compl] at hr
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictFn hU (w.ofLp I), hvU] with x hx hvx
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU]
  · rw [indicator_of_notMem hxU, hvx hxU, inner_zero_right, inner_zero_right]

/-- Restriction of a form in the maximal `∂̄`-domain of `D` to a measurable subset `U ⊆ D`
lies in the maximal `∂̄`-domain of `U` (paper, §8.2, line 2229). -/
theorem IsDbar.restrict {D U : Set (Cn n)} (hsub : U ⊆ D) (hU : MeasurableSet U) {q : ℕ}
    {w : L2Form n q} {f : L2Form n (q + 1)} (hf : IsDbar D w f) :
    IsDbar U (restrictForm U hU w) (restrictForm U hU f) := by
  refine ⟨supportedIn_restrictForm hU f, fun J φ hφ => ?_⟩
  have hlhs : (∫ x, (((restrictForm U hU f).ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) =
      ∫ x, ((f.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x := by
    rw [restrictForm_ofLp]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictFn hU (f.ofLp J)] with x hx
    rw [hx]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxU (hφ.2.2 hm)
      simp [hφ0]
  have hrhs : ∀ j : {i // i ∈ J.1},
      (∫ x, (((restrictForm U hU w).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
          dbarPartial j.1 φ x) =
        ∫ x, ((w.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x := by
    intro j
    rw [restrictForm_ofLp]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictFn hU (w.ofLp (J.erase j.1 j.2))] with x hx
    rw [hx]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
    · have h0 : dbarPartial j.1 φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hxU ((hφ.dbarPartial j.1).2.2 hm)
      simp [h0]
  rw [hlhs, hf.2 J φ (hφ.mono hsub)]
  simp only [hrhs]

/-- Zero extension from a measurable subset `U ⊆ D` preserves `IsDbarStar` (paper, §8.2,
lines 2229–2233). -/
theorem IsDbarStar.zeroExt {U D : Set (Cn n)} (hsub : U ⊆ D) (hU : MeasurableSet U) {q : ℕ}
    {u : L2Form n (q + 1)} {g : L2Form n q}
    (hu_supp : SupportedIn U u) (hug : IsDbarStar U u g) :
    IsDbarStar D u g := by
  refine ⟨hug.1.mono hsub, fun w f _ hwf => ?_⟩
  have hwf_U := hwf.restrict hsub hU
  have heq := hug.2 (restrictForm U hU w) (restrictForm U hU f)
    (supportedIn_restrictForm hU w) hwf_U
  rwa [inner_restrictForm_of_supportedIn hU f u hu_supp,
    inner_restrictForm_of_supportedIn hU w g hug.1] at heq

/-! ### `InV` and `Qform` API -/

lemma inV_zero (D : Set (Cn n)) {q : ℕ} : InV D (0 : L2Form n (q + 1)) :=
  ⟨supportedIn_zero D, ⟨0, isDbar_zero D⟩, ⟨0, isDbarStar_zero D⟩⟩

lemma InV.add {D : Set (Cn n)} {q : ℕ} {u v : L2Form n (q + 1)}
    (hu : InV D u) (hv : InV D v) : InV D (u + v) := by
  rcases hu with ⟨hu_s, ⟨fu, hfu⟩, ⟨gu, hgu⟩⟩
  rcases hv with ⟨hv_s, ⟨fv, hfv⟩, ⟨gv, hgv⟩⟩
  exact ⟨hu_s.add hv_s, ⟨fu + fv, hfu.add hfv⟩, ⟨gu + gv, hgu.add hgv⟩⟩

lemma InV.smul {D : Set (Cn n)} {q : ℕ} (c : ℂ) {u : L2Form n (q + 1)}
    (hu : InV D u) : InV D (c • u) := by
  rcases hu with ⟨hu_s, ⟨fu, hfu⟩, ⟨gu, hgu⟩⟩
  exact ⟨hu_s.smul c, ⟨c • fu, hfu.smul c⟩, ⟨c • gu, hgu.smul c⟩⟩

lemma InV.neg {D : Set (Cn n)} {q : ℕ} {u : L2Form n (q + 1)}
    (hu : InV D u) : InV D (-u) := by
  simpa using hu.smul (-1 : ℂ)

lemma InV.sub {D : Set (Cn n)} {q : ℕ} {u v : L2Form n (q + 1)}
    (hu : InV D u) (hv : InV D v) : InV D (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- **Main `Qform` theorem**: on any open set `D ⊆ ℂⁿ`, `IsDbar` and
`IsDbarStar` are functional, so `Qform D u` equals `‖f‖ ^ 2 + ‖g‖ ^ 2` for the unique pair
`(f, g) = (∂̄u, ∂̄*u)`. -/
theorem Qform_eq {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {u : L2Form n (q + 1)} {f : L2Form n (q + 1 + 1)} {g : L2Form n q}
    (hf : IsDbar D u f) (hg : IsDbarStar D u g) :
    Qform D u = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  unfold Qform
  have hsing : {r : ℝ | ∃ (f' : L2Form n (q + 1 + 1)) (g' : L2Form n q),
      IsDbar D u f' ∧ IsDbarStar D u g' ∧ r = ‖f'‖ ^ 2 + ‖g'‖ ^ 2} =
      {‖f‖ ^ 2 + ‖g‖ ^ 2} := by
    ext r
    simp only [mem_singleton_iff]
    constructor
    · rintro ⟨f', g', hf', hg', rfl⟩
      rw [hf'.unique hD hf, hg'.unique hD hg]
    · rintro rfl
      exact ⟨f, g, hf, hg, rfl⟩
  rw [hsing, csInf_singleton]

/-- `Qform D u` is always nonnegative (including its junk value `0` outside `dom ∂̄ ∩ dom ∂̄*`). -/
theorem Qform_nonneg (D : Set (Cn n)) {q : ℕ} (u : L2Form n (q + 1)) :
    0 ≤ Qform D u := by
  unfold Qform
  set S := {r : ℝ | ∃ (f : L2Form n (q + 1 + 1)) (g : L2Form n q),
    IsDbar D u f ∧ IsDbarStar D u g ∧ r = ‖f‖ ^ 2 + ‖g‖ ^ 2}
  rcases S.eq_empty_or_nonempty with hE | hNE
  · rw [hE, Real.sInf_empty]
  · refine le_csInf hNE ?_
    rintro r ⟨f, g, _, _, rfl⟩
    positivity

theorem Qform_zero {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ} :
    Qform D (0 : L2Form n (q + 1)) = 0 := by
  rw [Qform_eq hD (isDbar_zero D) (isDbarStar_zero D)]
  simp

theorem Qform_smul {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ} (c : ℂ)
    {u : L2Form n (q + 1)} (hu : InV D u) :
    Qform D (c • u) = ‖c‖ ^ 2 * Qform D u := by
  rcases hu with ⟨_, ⟨f, hf⟩, ⟨g, hg⟩⟩
  rw [Qform_eq hD hf hg, Qform_eq hD (hf.smul c) (hg.smul c), norm_smul, norm_smul]
  ring

theorem Qform_parallelogram {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {u v : L2Form n (q + 1)} (hu : InV D u) (hv : InV D v) :
    Qform D (u + v) + Qform D (u - v) = 2 * Qform D u + 2 * Qform D v := by
  rcases hu with ⟨_, ⟨fu, hfu⟩, ⟨gu, hgu⟩⟩
  rcases hv with ⟨_, ⟨fv, hfv⟩, ⟨gv, hgv⟩⟩
  rw [Qform_eq hD hfu hgu, Qform_eq hD hfv hgv,
    Qform_eq hD (hfu.add hfv) (hgu.add hgv),
    Qform_eq hD (hfu.sub hfv) (hgu.sub hgv)]
  have hp1 := parallelogram_law_with_norm (𝕜 := ℂ) fu fv
  have hp2 := parallelogram_law_with_norm (𝕜 := ℂ) gu gv
  linarith [sq (‖fu + fv‖), sq (‖fu - fv‖), sq (‖fu‖), sq (‖fv‖),
    sq (‖gu + gv‖), sq (‖gu - gv‖), sq (‖gu‖), sq (‖gv‖)]

/-! ## Section 5: Abstract Hilbert-Complex Interface & Concrete `∂̄` Instance -/

/-- A closed, densely defined `ℂ`-linear operator from a complex Hilbert space `H₁` to a complex
Hilbert space `H₂`, represented via its graph as a closed `ℂ`-submodule of `H₁ × H₂` that is
functional (`(0, y) ∈ graph → y = 0`) and has dense domain (`Dense {x | ∃ y, (x, y) ∈ graph}`). -/
structure ClosedDenseOp (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] where
  graph : Submodule ℂ (H₁ × H₂)
  isClosed_graph : IsClosed (graph : Set (H₁ × H₂))
  functional_zero : ∀ {y : H₂}, ((0 : H₁), y) ∈ graph → y = 0
  dense_dom : Dense {x : H₁ | ∃ y : H₂, (x, y) ∈ graph}

namespace ClosedDenseOp

section Basic

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

@[ext]
theorem ext {T₁ T₂ : ClosedDenseOp H₁ H₂} (h : ∀ p, p ∈ T₁.graph ↔ p ∈ T₂.graph) :
    T₁ = T₂ := by
  cases T₁
  cases T₂
  congr
  ext p
  exact h p

/-- Functionality (single-valuedness) of a `ClosedDenseOp`. -/
theorem unique (T : ClosedDenseOp H₁ H₂) {x : H₁} {y₁ y₂ : H₂}
    (h₁ : (x, y₁) ∈ T.graph) (h₂ : (x, y₂) ∈ T.graph) : y₁ = y₂ := by
  have hsub : ((0 : H₁), y₁ - y₂) ∈ T.graph := by simpa using T.graph.sub_mem h₁ h₂
  exact sub_eq_zero.mp (T.functional_zero hsub)

/-- Domain `dom T = {x | ∃ y, (x, y) ∈ graph}` as a `ℂ`-submodule of `H₁`. -/
def dom (T : ClosedDenseOp H₁ H₂) : Submodule ℂ H₁ where
  carrier := {x : H₁ | ∃ y : H₂, (x, y) ∈ T.graph}
  zero_mem' := ⟨0, T.graph.zero_mem⟩
  add_mem' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => ⟨y₁ + y₂, T.graph.add_mem hy₁ hy₂⟩
  smul_mem' := fun c _ ⟨y, hy⟩ => ⟨c • y, T.graph.smul_mem c hy⟩

@[simp]
lemma mem_dom (T : ClosedDenseOp H₁ H₂) {x : H₁} :
    x ∈ T.dom ↔ ∃ y : H₂, (x, y) ∈ T.graph := Iff.rfl

/-- Range `ran T = {y | ∃ x, (x, y) ∈ graph}` as a `ℂ`-submodule of `H₂`. -/
def ran (T : ClosedDenseOp H₁ H₂) : Submodule ℂ H₂ where
  carrier := {y : H₂ | ∃ x : H₁, (x, y) ∈ T.graph}
  zero_mem' := ⟨0, T.graph.zero_mem⟩
  add_mem' := fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => ⟨x₁ + x₂, T.graph.add_mem hx₁ hx₂⟩
  smul_mem' := fun c _ ⟨x, hx⟩ => ⟨c • x, T.graph.smul_mem c hx⟩

@[simp]
lemma mem_ran (T : ClosedDenseOp H₁ H₂) {y : H₂} :
    y ∈ T.ran ↔ ∃ x : H₁, (x, y) ∈ T.graph := Iff.rfl

/-- Kernel `ker T = {x | (x, 0) ∈ graph}` as a closed `ℂ`-submodule of `H₁`. -/
def ker (T : ClosedDenseOp H₁ H₂) : Submodule ℂ H₁ where
  carrier := {x : H₁ | (x, (0 : H₂)) ∈ T.graph}
  zero_mem' := T.graph.zero_mem
  add_mem' ha hb := by simpa using T.graph.add_mem ha hb
  smul_mem' c _ ha := by simpa using T.graph.smul_mem c ha

@[simp]
lemma mem_ker (T : ClosedDenseOp H₁ H₂) {x : H₁} :
    x ∈ T.ker ↔ (x, (0 : H₂)) ∈ T.graph := Iff.rfl

theorem isClosed_ker (T : ClosedDenseOp H₁ H₂) : IsClosed (T.ker : Set H₁) :=
  T.isClosed_graph.preimage (continuous_id.prodMk continuous_const)

instance instCompleteSpaceKer (T : ClosedDenseOp H₁ H₂) : CompleteSpace T.ker :=
  T.isClosed_ker.completeSpace_coe

/-- Graph of `T` embedded in the Hilbert `L²`-product `WithLp 2 (H₁ × H₂)`. -/
noncomputable def graphL2 (T : ClosedDenseOp H₁ H₂) : Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
  T.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).toLinearMap

@[simp]
lemma mem_graphL2 (T : ClosedDenseOp H₁ H₂) {p : WithLp 2 (H₁ × H₂)} :
    p ∈ T.graphL2 ↔ WithLp.ofLp p ∈ T.graph := Iff.rfl

theorem isClosed_graphL2 (T : ClosedDenseOp H₁ H₂) :
    IsClosed (T.graphL2 : Set (WithLp 2 (H₁ × H₂))) :=
  T.isClosed_graph.preimage (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).continuous

instance instCompleteSpaceGraphL2 (T : ClosedDenseOp H₁ H₂) : CompleteSpace T.graphL2 :=
  T.isClosed_graphL2.completeSpace_coe

/-- Graph of the Hilbert-space adjoint `T*` in `H₂ × H₁`:
`(u, g) ∈ adjGraph` iff `⟪y, u⟫_ℂ = ⟪x, g⟫_ℂ` for all `(x, y) ∈ T.graph`. -/
def adjGraph (T : ClosedDenseOp H₁ H₂) : Submodule ℂ (H₂ × H₁) where
  carrier := {p : H₂ × H₁ | ∀ x y, (x, y) ∈ T.graph → ⟪y, p.1⟫_ℂ = ⟪x, p.2⟫_ℂ}
  zero_mem' := by simp
  add_mem' ha hb x y hxy := by simp [inner_add_right, ha x y hxy, hb x y hxy]
  smul_mem' c _ ha x y hxy := by simp [inner_smul_right, ha x y hxy]

@[simp]
lemma mem_adjGraph (T : ClosedDenseOp H₁ H₂) {u : H₂} {g : H₁} :
    (u, g) ∈ T.adjGraph ↔ ∀ x y, (x, y) ∈ T.graph → ⟪y, u⟫_ℂ = ⟪x, g⟫_ℂ := Iff.rfl

/-- Orthogonal-complement characterization of the adjoint graph in `WithLp 2 (H₁ × H₂)`. -/
lemma mem_adjGraph_iff_mem_orthogonal (T : ClosedDenseOp H₁ H₂) {u : H₂} {g : H₁} :
    (u, g) ∈ T.adjGraph ↔ WithLp.toLp 2 (-g, u) ∈ (T.graphL2)ᗮ := by
  rw [mem_adjGraph, Submodule.mem_orthogonal]
  constructor
  · intro h q hq
    rw [WithLp.prod_inner_apply]
    have hxy : ⟪q.snd, u⟫_ℂ = ⟪q.fst, g⟫_ℂ := h q.fst q.snd hq
    simp [inner_neg_right, hxy]
  · intro h x y hxy
    have h0 := h (WithLp.toLp 2 (x, y)) hxy
    rw [WithLp.prod_inner_apply] at h0
    simp only [inner_neg_right] at h0
    exact eq_of_sub_eq_zero (by rwa [add_comm, ← sub_eq_add_neg] at h0)

/-- The Hilbert-space adjoint `T* : ClosedDenseOp H₂ H₁` of a closed densely defined operator `T`
(with domain density proved via von Neumann's graph projection argument `(T.graphL2)ᗮᗮ = T.graphL2`). -/
noncomputable def adjoint (T : ClosedDenseOp H₁ H₂) : ClosedDenseOp H₂ H₁ where
  graph := T.adjGraph
  isClosed_graph := by
    have heq : (T.adjGraph : Set (H₂ × H₁)) =
        (fun p : H₂ × H₁ =>
          (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm (-p.2, p.1)) ⁻¹'
          (((T.graphL2)ᗮ : Submodule ℂ (WithLp 2 (H₁ × H₂))) : Set (WithLp 2 (H₁ × H₂))) := by
      ext ⟨u, g⟩
      exact T.mem_adjGraph_iff_mem_orthogonal
    rw [heq]
    exact (T.graphL2).isClosed_orthogonal.preimage
      ((WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.continuous.comp
        (continuous_snd.neg.prodMk continuous_fst))
  functional_zero := by
    intro g hg
    have horth : g ∈ (T.dom)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro x ⟨y, hxy⟩
      simpa using (hg x y hxy).symm
    exact Dense.eq_zero_of_mem_orthogonal T.dense_dom horth
  dense_dom := by
    let Dstar : Submodule ℂ H₂ :=
      { carrier := {u : H₂ | ∃ g : H₁, (u, g) ∈ T.adjGraph}
        zero_mem' := ⟨0, T.adjGraph.zero_mem⟩
        add_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => ⟨g₁ + g₂, T.adjGraph.add_mem hg₁ hg₂⟩
        smul_mem' := fun c _ ⟨g, hg⟩ => ⟨c • g, T.adjGraph.smul_mem c hg⟩ }
    have horth_bot : Dstarᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv_bidual : WithLp.toLp 2 ((0 : H₁), v) ∈ (T.graphL2)ᗮᗮ := by
        rw [Submodule.mem_orthogonal]
        intro q hq
        let u : H₂ := (WithLp.ofLp q).2
        let g : H₁ := -(WithLp.ofLp q).1
        have hug : (u, g) ∈ T.adjGraph := by
          rw [T.mem_adjGraph_iff_mem_orthogonal]
          have hq_eq : WithLp.toLp 2 (-g, u) = q := by
            rw [show (-g, u) = WithLp.ofLp q by ext <;> simp [u, g], WithLp.toLp_ofLp]
          rwa [hq_eq]
        have hu_mem : u ∈ Dstar := ⟨g, hug⟩
        have huv : ⟪u, v⟫_ℂ = 0 := (Dstar.mem_orthogonal v).mp hv u hu_mem
        rw [WithLp.prod_inner_apply]
        simpa [u] using huv
      rw [(T.graphL2).orthogonal_orthogonal] at hv_bidual
      exact T.functional_zero hv_bidual
    have hclos : Dstar.topologicalClosure = ⊤ :=
      Dstar.topologicalClosure_eq_top_iff.mpr horth_bot
    rw [dense_iff_closure_eq]
    change closure (Dstar : Set H₂) = Set.univ
    rw [← Submodule.topologicalClosure_coe, hclos]
    rfl

@[simp]
lemma mem_adjoint_graph (T : ClosedDenseOp H₁ H₂) {u : H₂} {g : H₁} :
    (u, g) ∈ T.adjoint.graph ↔ ∀ x y, (x, y) ∈ T.graph → ⟪y, u⟫_ℂ = ⟪x, g⟫_ℂ := Iff.rfl

/-- **Von Neumann's Double Adjoint Theorem**: `T** = T` for every `ClosedDenseOp`. -/
@[simp]
theorem adjoint_adjoint (T : ClosedDenseOp H₁ H₂) : T.adjoint.adjoint = T := by
  ext ⟨x, y⟩
  change (∀ u g, (u, g) ∈ T.adjGraph → ⟪g, x⟫_ℂ = ⟪u, y⟫_ℂ) ↔ (x, y) ∈ T.graph
  have hbidual : (x, y) ∈ T.graph ↔ WithLp.toLp 2 (x, y) ∈ (T.graphL2)ᗮᗮ := by
    rw [(T.graphL2).orthogonal_orthogonal]
    rfl
  rw [hbidual, Submodule.mem_orthogonal]
  constructor
  · intro h q hq
    let u : H₂ := (WithLp.ofLp q).2
    let g : H₁ := -(WithLp.ofLp q).1
    have hug : (u, g) ∈ T.adjGraph := by
      rw [T.mem_adjGraph_iff_mem_orthogonal]
      have hq_eq : WithLp.toLp 2 (-g, u) = q := by
        rw [show (-g, u) = WithLp.ofLp q by ext <;> simp [u, g], WithLp.toLp_ofLp]
      rwa [hq_eq]
    have hxy := h u g hug
    rw [WithLp.prod_inner_apply]
    change ⟪(WithLp.ofLp q).1, x⟫_ℂ + ⟪u, y⟫_ℂ = 0
    have h1 : (WithLp.ofLp q).1 = -g := (neg_neg _).symm
    rw [h1, inner_neg_left, hxy, neg_add_cancel]
  · intro h u g hug
    have hq : WithLp.toLp 2 (-g, u) ∈ (T.graphL2)ᗮ :=
      T.mem_adjGraph_iff_mem_orthogonal.mp hug
    have h0 := h (WithLp.toLp 2 (-g, u)) hq
    rw [WithLp.prod_inner_apply] at h0
    simp only [inner_neg_left] at h0
    exact (eq_of_sub_eq_zero (by rwa [add_comm, ← sub_eq_add_neg] at h0)).symm

/-- `ker T* = (ran T)ᗮ`. -/
theorem mem_ker_adjoint_iff (T : ClosedDenseOp H₁ H₂) {u : H₂} :
    u ∈ T.adjoint.ker ↔ u ∈ (T.ran)ᗮ := by
  rw [mem_ker, mem_adjoint_graph, Submodule.mem_orthogonal]
  constructor
  · rintro h y ⟨x, hxy⟩
    simpa using h x y hxy
  · intro h x y hxy
    simpa using h y ⟨x, hxy⟩

/-- `ran T* ≤ (ker T)ᗮ`. -/
theorem ran_adjoint_le_ker_orthogonal (T : ClosedDenseOp H₁ H₂) :
    T.adjoint.ran ≤ (T.ker)ᗮ := by
  rintro g ⟨u, hug⟩
  rw [Submodule.mem_orthogonal]
  intro w hw
  simpa using (hug w 0 hw).symm

end Basic

end ClosedDenseOp

/-- **Abstract Hilbert Complex**: a cochain complex
`H⁰ →^{T₀} H¹ →^{T₁} H² → ⋯` of closed densely defined `ℂ`-linear operators between complex
Hilbert spaces satisfying `T_{q+1} ∘ T_q = 0`. -/
structure HilbertComplex.{u} where
  H : ℕ → Type u
  [instNormedAddCommGroup : ∀ q, NormedAddCommGroup (H q)]
  [instInnerProductSpace : ∀ q, InnerProductSpace ℂ (H q)]
  [instCompleteSpace : ∀ q, CompleteSpace (H q)]
  T : ∀ q, ClosedDenseOp (H q) (H (q + 1))
  comp_zero : ∀ (q : ℕ) {x : H q} {y : H (q + 1)},
    (x, y) ∈ (T q).graph → (y, (0 : H (q + 2))) ∈ (T (q + 1)).graph

attribute [instance] HilbertComplex.instNormedAddCommGroup
  HilbertComplex.instInnerProductSpace HilbertComplex.instCompleteSpace

namespace HilbertComplex

/-- `ran T_q ≤ ker T_{q+1}`. -/
theorem ran_le_ker (C : HilbertComplex) (q : ℕ) :
    (C.T q).ran ≤ (C.T (q + 1)).ker := by
  rintro y ⟨x, hxy⟩
  exact C.comp_zero q hxy

/-- Dual complex property `T_q* ∘ T_{q+1}* = 0`, i.e. `ran T_{q+1}* ≤ ker T_q*`. -/
theorem ran_adjoint_le_ker_adjoint (C : HilbertComplex) (q : ℕ) :
    (C.T (q + 1)).adjoint.ran ≤ (C.T q).adjoint.ker := by
  rintro u ⟨v, hvu⟩ x y hxy
  have hy0 : (y, (0 : C.H (q + 2))) ∈ (C.T (q + 1)).graph := C.comp_zero q hxy
  simpa using (hvu y 0 hy0).symm

/-- Form domain `𝒱_{q+1} = dom T_{q+1} ∩ dom T_q*` at degree `q + 1` (matching `InV D`). -/
noncomputable def inV (C : HilbertComplex) (q : ℕ) : Submodule ℂ (C.H (q + 1)) :=
  (C.T (q + 1)).dom ⊓ (C.T q).adjoint.dom

@[simp]
lemma mem_inV (C : HilbertComplex) (q : ℕ) {u : C.H (q + 1)} :
    u ∈ C.inV q ↔ (∃ f : C.H (q + 2), (u, f) ∈ (C.T (q + 1)).graph) ∧
      (∃ g : C.H q, (u, g) ∈ (C.T q).adjoint.graph) := Iff.rfl

/-- Quadratic form `Q(u) = ‖T_{q+1} u‖² + ‖T_q* u‖²` at degree `q + 1` (matching `Qform D`). -/
noncomputable def qForm (C : HilbertComplex) (q : ℕ) (u : C.H (q + 1)) : ℝ :=
  sInf {r : ℝ | ∃ (f : C.H (q + 2)) (g : C.H q),
    (u, f) ∈ (C.T (q + 1)).graph ∧ (u, g) ∈ (C.T q).adjoint.graph ∧ r = ‖f‖ ^ 2 + ‖g‖ ^ 2}

theorem qForm_eq (C : HilbertComplex) (q : ℕ)
    {u : C.H (q + 1)} {f : C.H (q + 2)} {g : C.H q}
    (hf : (u, f) ∈ (C.T (q + 1)).graph) (hg : (u, g) ∈ (C.T q).adjoint.graph) :
    C.qForm q u = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  unfold qForm
  have hsing : {r : ℝ | ∃ (f' : C.H (q + 2)) (g' : C.H q),
      (u, f') ∈ (C.T (q + 1)).graph ∧ (u, g') ∈ (C.T q).adjoint.graph ∧
        r = ‖f'‖ ^ 2 + ‖g'‖ ^ 2} = {‖f‖ ^ 2 + ‖g‖ ^ 2} := by
    ext r
    simp only [mem_singleton_iff]
    constructor
    · rintro ⟨f', g', hf', hg', rfl⟩
      rw [(C.T (q + 1)).unique hf' hf, (C.T q).adjoint.unique hg' hg]
    · rintro rfl
      exact ⟨f, g, hf, hg, rfl⟩
  rw [hsing, csInf_singleton]

theorem qForm_nonneg (C : HilbertComplex) (q : ℕ) (u : C.H (q + 1)) :
    0 ≤ C.qForm q u := by
  unfold qForm
  set S := {r : ℝ | ∃ (f : C.H (q + 2)) (g : C.H q),
    (u, f) ∈ (C.T (q + 1)).graph ∧ (u, g) ∈ (C.T q).adjoint.graph ∧ r = ‖f‖ ^ 2 + ‖g‖ ^ 2}
  rcases S.eq_empty_or_nonempty with hE | hNE
  · rw [hE, Real.sInf_empty]
  · refine le_csInf hNE ?_
    rintro r ⟨f, g, _, _, rfl⟩
    positivity

/-- **Abstract Lemma 8.1 Projection Property** (paper, §8.1, lines 2158–2163): if `b ∈ dom T_q*`
with `T_q* b = g`, then the orthogonal projection `Pb` of `b` onto `ker T_{q+1}` still lies in
`dom T_q*` with `T_q* (Pb) = g`, hence `Pb ∈ inV q` and `qForm q Pb = ‖g‖ ^ 2`. -/
theorem proj_ker_mem_adjoint (C : HilbertComplex) (q : ℕ)
    {b : C.H (q + 1)} {g : C.H q} (hbg : (b, g) ∈ (C.T q).adjoint.graph) :
    let Pb := ((C.T (q + 1)).ker).starProjection b
    Pb ∈ (C.T (q + 1)).ker ∧ (Pb, g) ∈ (C.T q).adjoint.graph ∧
      Pb ∈ C.inV q ∧ C.qForm q Pb = ‖g‖ ^ 2 := by
  let K := (C.T (q + 1)).ker
  let Pb := K.starProjection b
  have hPb_ker : Pb ∈ K := K.starProjection_apply_mem b
  have hPb_adj : (Pb, g) ∈ (C.T q).adjoint.graph := by
    intro x y hxy
    have hy_ker : y ∈ K := C.ran_le_ker q ⟨x, hxy⟩
    have horth : ⟪y, b - Pb⟫_ℂ = 0 :=
      (K.mem_orthogonal (b - Pb)).mp (K.sub_starProjection_mem_orthogonal b) y hy_ker
    have heq : ⟪y, Pb⟫_ℂ = ⟪y, b⟫_ℂ := by
      have hsub : ⟪y, b⟫_ℂ - ⟪y, Pb⟫_ℂ = 0 := by rwa [← inner_sub_right]
      exact (sub_eq_zero.mp hsub).symm
    rw [heq]
    exact hbg x y hxy
  have hPb_inV : Pb ∈ C.inV q := ⟨⟨0, hPb_ker⟩, ⟨g, hPb_adj⟩⟩
  have hPb_q : C.qForm q Pb = ‖g‖ ^ 2 := by
    rw [C.qForm_eq q hPb_ker hPb_adj]
    simp
  exact ⟨hPb_ker, hPb_adj, hPb_inV, hPb_q⟩

/-- **Abstract Hörmander `L²` Existence & Canonical Solution Theorem** (paper, Lemma 8.1,
§8.1, lines 2154–2175): if `‖u‖² ≤ A * ‖T_q* u‖²` holds for all `u ∈ ker T_{q+1} ∩ dom T_q*`
(with `0 ≤ A`), then every `w ∈ ker T_{q+1}` admits a canonical preimage `a ∈ (ker T_q)ᗮ`
solving `T_q a = w` with `‖a‖² ≤ A * ‖w‖²`. -/
theorem exists_preimage_of_ker_bound (C : HilbertComplex) (q : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ u ∈ (C.T (q + 1)).ker, ∀ g : C.H q,
      (u, g) ∈ (C.T q).adjoint.graph → ‖u‖ ^ 2 ≤ A * ‖g‖ ^ 2)
    {w : C.H (q + 1)} (hw : w ∈ (C.T (q + 1)).ker) :
    ∃ a ∈ ((C.T q).ker)ᗮ, (a, w) ∈ (C.T q).graph ∧ ‖a‖ ^ 2 ≤ A * ‖w‖ ^ 2 := by
  classical
  let K := (C.T (q + 1)).ker
  have key_est : ∀ (b : C.H (q + 1)) (g : C.H q), (b, g) ∈ (C.T q).adjoint.graph →
      ‖⟪w, b⟫_ℂ‖ ≤ (Real.sqrt A * ‖w‖) * ‖g‖ := by
    intro b g hbg
    let Pb := K.starProjection b
    obtain ⟨hPb_ker, hPb_adj, _, _⟩ := C.proj_ker_mem_adjoint q hbg
    have horth : ⟪w, b - Pb⟫_ℂ = 0 :=
      (K.mem_orthogonal (b - Pb)).mp (K.sub_starProjection_mem_orthogonal b) w hw
    have hw_eq : ⟪w, b⟫_ℂ = ⟪w, Pb⟫_ℂ := sub_eq_zero.mp (by rwa [← inner_sub_right])
    have hsq : ‖Pb‖ ^ 2 ≤ (Real.sqrt A * ‖g‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA]
      exact hbound Pb hPb_ker g hPb_adj
    have hPb_le : ‖Pb‖ ≤ Real.sqrt A * ‖g‖ := by
      have hrhs_nn : 0 ≤ Real.sqrt A * ‖g‖ := by positivity
      by_contra hlt
      push Not at hlt
      nlinarith
    rw [hw_eq]
    calc ‖⟪w, Pb⟫_ℂ‖
        ≤ ‖w‖ * ‖Pb‖ := norm_inner_le_norm w Pb
      _ ≤ ‖w‖ * (Real.sqrt A * ‖g‖) := by gcongr
      _ = (Real.sqrt A * ‖w‖) * ‖g‖ := by ring
  have well_def : ∀ (b₁ b₂ : C.H (q + 1)) (g : C.H q),
      (b₁, g) ∈ (C.T q).adjoint.graph → (b₂, g) ∈ (C.T q).adjoint.graph →
      ⟪w, b₁⟫_ℂ = ⟪w, b₂⟫_ℂ := by
    intro b₁ b₂ g hb₁ hb₂
    have hsub : (b₁ - b₂, (0 : C.H q)) ∈ (C.T q).adjoint.graph := by
      simpa using (C.T q).adjoint.graph.sub_mem hb₁ hb₂
    have h0 := key_est (b₁ - b₂) 0 hsub
    simp only [norm_zero, mul_zero, norm_le_zero_iff, inner_sub_right] at h0
    exact sub_eq_zero.mp h0
  let R : Submodule ℂ (C.H q) := (C.T q).adjoint.ran
  let ℓ_lin : R →ₗ[ℂ] ℂ :=
    { toFun := fun x => ⟪w, Classical.choose x.2⟫_ℂ
      map_add' := fun x y => by
        have hx := Classical.choose_spec x.2
        have hy := Classical.choose_spec y.2
        have hxy := Classical.choose_spec (x + y).2
        have hsum : (Classical.choose x.2 + Classical.choose y.2, (x + y).1) ∈
            (C.T q).adjoint.graph := (C.T q).adjoint.graph.add_mem hx hy
        rw [well_def _ _ (x + y).1 hxy hsum, inner_add_right]
      map_smul' := fun c x => by
        have hx := Classical.choose_spec x.2
        have hcx := Classical.choose_spec (c • x).2
        have hsm : (c • Classical.choose x.2, (c • x).1) ∈ (C.T q).adjoint.graph :=
          (C.T q).adjoint.graph.smul_mem c hx
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [well_def _ _ (c • x).1 hcx hsm, inner_smul_right] }
  have hℓ_bound : ∀ x : R, ‖ℓ_lin x‖ ≤ (Real.sqrt A * ‖w‖) * ‖x‖ :=
    fun x => key_est (Classical.choose x.2) x.1 (Classical.choose_spec x.2)
  let ℓ₀ : StrongDual ℂ R := ℓ_lin.mkContinuous (Real.sqrt A * ‖w‖) hℓ_bound
  have hℓ₀_norm : ‖ℓ₀‖ ≤ Real.sqrt A * ‖w‖ :=
    ℓ₀.opNorm_le_bound (by positivity) hℓ_bound
  obtain ⟨ℓ, hℓ_ext, hℓ_norm⟩ := exists_extension_norm_eq R ℓ₀
  let a₀ : C.H q := (InnerProductSpace.toDual ℂ (C.H q)).symm ℓ
  have ha₀_graph : (a₀, w) ∈ (C.T q).graph := by
    rw [← (C.T q).adjoint_adjoint]
    intro b g hbg
    let x : R := ⟨g, ⟨b, hbg⟩⟩
    have hag : ⟪a₀, g⟫_ℂ = ⟪w, b⟫_ℂ := by
      calc ⟪a₀, g⟫_ℂ
          = ℓ g := InnerProductSpace.toDual_symm_apply
        _ = ℓ x := rfl
        _ = ℓ₀ x := hℓ_ext x
        _ = ⟪w, Classical.choose x.2⟫_ℂ := rfl
        _ = ⟪w, b⟫_ℂ := well_def _ b g (Classical.choose_spec x.2) hbg
    calc ⟪g, a₀⟫_ℂ
        = starRingEnd ℂ ⟪a₀, g⟫_ℂ := (inner_conj_symm g a₀).symm
      _ = starRingEnd ℂ ⟪w, b⟫_ℂ := by rw [hag]
      _ = ⟪b, w⟫_ℂ := inner_conj_symm b w
  have ha₀_norm : ‖a₀‖ ≤ Real.sqrt A * ‖w‖ := by
    calc ‖a₀‖
        = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ ℓ
      _ = ‖ℓ₀‖ := hℓ_norm
      _ ≤ Real.sqrt A * ‖w‖ := hℓ₀_norm
  let a : C.H q := ((C.T q).ker)ᗮ.starProjection a₀
  have ha_orth : a ∈ ((C.T q).ker)ᗮ := ((C.T q).ker)ᗮ.starProjection_apply_mem a₀
  have ha_diff_ker : a₀ - a ∈ (C.T q).ker := by
    have hmem := ((C.T q).ker)ᗮ.sub_starProjection_mem_orthogonal a₀
    rwa [((C.T q).ker).orthogonal_orthogonal] at hmem
  have ha_graph : (a, w) ∈ (C.T q).graph := by
    have hsub := (C.T q).graph.sub_mem ha₀_graph ha_diff_ker
    simpa [sub_sub_cancel] using hsub
  have ha_le : ‖a‖ ≤ Real.sqrt A * ‖w‖ :=
    (((C.T q).ker)ᗮ.norm_starProjection_apply_le a₀).trans ha₀_norm
  have ha_sq : ‖a‖ ^ 2 ≤ A * ‖w‖ ^ 2 := by
    calc ‖a‖ ^ 2
        ≤ (Real.sqrt A * ‖w‖) ^ 2 := by gcongr
      _ = A * ‖w‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hA]
  exact ⟨a, ha_orth, ha_graph, ha_sq⟩

/-- Coercive `qForm` corollary: if `‖u‖² ≤ A * qForm q u` for all `u ∈ inV q`, then every
`w ∈ ker T_{q+1}` has a canonical solution `a ∈ (ker T_q)ᗮ` to `T_q a = w` with
`‖a‖² ≤ A * ‖w‖²`. -/
theorem exists_preimage_of_coercive (C : HilbertComplex) (q : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hcoer : ∀ u ∈ C.inV q, ‖u‖ ^ 2 ≤ A * C.qForm q u)
    {w : C.H (q + 1)} (hw : w ∈ (C.T (q + 1)).ker) :
    ∃ a ∈ ((C.T q).ker)ᗮ, (a, w) ∈ (C.T q).graph ∧ ‖a‖ ^ 2 ≤ A * ‖w‖ ^ 2 := by
  refine C.exists_preimage_of_ker_bound q hA (fun u hu_ker g hug => ?_) hw
  have hu_inV : u ∈ C.inV q := ⟨⟨0, hu_ker⟩, ⟨g, hug⟩⟩
  have hq : C.qForm q u = ‖g‖ ^ 2 := by
    rw [C.qForm_eq q hu_ker hug]
    simp
  simpa [hq] using hcoer u hu_inV

end HilbertComplex

/-! ### Concrete `∂̄` Instantiation of `HilbertComplex` on Open Sets `D ⊆ ℂⁿ` -/

/-- Maximal `L²` `∂̄` operator in degree `q` on an open set `D ⊆ ℂⁿ` as a `ClosedDenseOp`
from `supportedInSubmodule D q` to `supportedInSubmodule D (q + 1)`. -/
noncomputable def dbarClosedDenseOp (D : Set (Cn n)) (hD : IsOpen D) (q : ℕ) :
    ClosedDenseOp (supportedInSubmodule D q) (supportedInSubmodule D (q + 1)) where
  graph :=
    { carrier := {p | IsDbar D p.1.1 p.2.1}
      zero_mem' := isDbar_zero D
      add_mem' := fun ha hb => ha.add hb
      smul_mem' := fun c _ ha => ha.smul c }
  isClosed_graph :=
    (isClosed_isDbar D q).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  functional_zero := fun {y} hy => Subtype.ext (hy.unique hD (isDbar_zero D))
  dense_dom := by
    let Dom : Submodule ℂ (supportedInSubmodule D q) :=
      { carrier := {x | ∃ y : supportedInSubmodule D (q + 1), IsDbar D x.1 y.1}
        zero_mem' := ⟨0, isDbar_zero D⟩
        add_mem' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => ⟨y₁ + y₂, hy₁.add hy₂⟩
        smul_mem' := fun c _ ⟨y, hy⟩ => ⟨c • y, hy.smul c⟩ }
    have horth_bot : Domᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro h hh
      apply Subtype.ext
      refine eq_zero_of_inner_testFormToL2_eq_zero hD h.2 fun u hu => ?_
      let u_sub : supportedInSubmodule D q := ⟨testFormToL2 u hu, supportedIn_testFormToL2 u hu⟩
      let f_sub : supportedInSubmodule D (q + 1) :=
        ⟨testFormToL2 (classicalDbarCoeff u) (isTestFn_classicalDbarCoeff hu),
          supportedIn_testFormToL2 _ _⟩
      have hu_dom : u_sub ∈ Dom := ⟨f_sub, isDbar_testForm u hu⟩
      exact (Dom.mem_orthogonal h).mp hh u_sub hu_dom
    have hclos : Dom.topologicalClosure = ⊤ :=
      Dom.topologicalClosure_eq_top_iff.mpr horth_bot
    rw [dense_iff_closure_eq]
    change closure (Dom : Set (supportedInSubmodule D q)) = Set.univ
    rw [← Submodule.topologicalClosure_coe, hclos]
    rfl

/-- Concrete `∂̄` `HilbertComplex` on any open set `D ⊆ ℂⁿ`. -/
noncomputable def dbarHilbertComplex (D : Set (Cn n)) (hD : IsOpen D) : HilbertComplex where
  H q := supportedInSubmodule D q
  T q := dbarClosedDenseOp D hD q
  comp_zero _ _ _ hxy := hxy.comp_zero

@[simp]
theorem mem_dbar_graph_iff {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {u : supportedInSubmodule D q} {f : supportedInSubmodule D (q + 1)} :
    (u, f) ∈ ((dbarHilbertComplex D hD).T q).graph ↔ IsDbar D u.1 f.1 := Iff.rfl

/-- Bridge theorem: the abstract Hilbert-space adjoint `(T_q)*` of `dbarHilbertComplex D hD`
coincides with `IsDbarStar D`, confirming that `IsDbarStar` enforces the exact `∂̄`-Neumann
boundary condition. -/
@[simp]
theorem mem_dbar_adjoint_iff {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {u : supportedInSubmodule D (q + 1)} {g : supportedInSubmodule D q} :
    (u, g) ∈ ((dbarHilbertComplex D hD).T q).adjoint.graph ↔ IsDbarStar D u.1 g.1 := by
  constructor
  · intro h
    refine ⟨g.2, fun w f hw hwf => ?_⟩
    exact h ⟨w, hw⟩ ⟨f, hwf.1⟩ hwf
  · intro h w f hwf
    exact h.2 w.1 f.1 w.2 hwf

@[simp]
theorem mem_dbar_inV_iff {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {u : supportedInSubmodule D (q + 1)} :
    u ∈ (dbarHilbertComplex D hD).inV q ↔ InV D u.1 := by
  change ((∃ f : supportedInSubmodule D (q + 1 + 1), IsDbar D u.1 f.1) ∧
    (∃ g : supportedInSubmodule D q, (u, g) ∈ ((dbarHilbertComplex D hD).T q).adjoint.graph)) ↔
      InV D u.1
  constructor
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    exact ⟨u.2, ⟨f.1, hf⟩, ⟨g.1, (mem_dbar_adjoint_iff hD).mp hg⟩⟩
  · rintro ⟨_, ⟨f, hf⟩, ⟨g, hg⟩⟩
    exact ⟨⟨⟨f, hf.1⟩, hf⟩, ⟨⟨g, hg.1⟩, (mem_dbar_adjoint_iff hD).mpr hg⟩⟩

@[simp]
theorem dbar_qForm_eq {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    (u : supportedInSubmodule D (q + 1)) :
    (dbarHilbertComplex D hD).qForm q u = Qform D u.1 := by
  unfold HilbertComplex.qForm Qform
  congr 1
  ext r
  constructor
  · rintro ⟨f, g, hf, hg, rfl⟩
    exact ⟨f.1, g.1, hf, (mem_dbar_adjoint_iff hD).mp hg, rfl⟩
  · rintro ⟨f, g, hf, hg, rfl⟩
    exact ⟨⟨f, hf.1⟩, ⟨g, hg.1⟩, hf, (mem_dbar_adjoint_iff hD).mpr hg, rfl⟩

end CConvexGromov
