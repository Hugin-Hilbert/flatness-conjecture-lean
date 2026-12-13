import CConvexGromov.Standard.KohnNirenberg.K4Fourier
import CConvexGromov.Standard.KohnNirenberg.Mul

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Interior `H¹` estimate for `∂̄` on functions (helper for node 18.27.4)

* `IsDbar.integral_single`: for a function `g` (a `(0,0)`-form), `∂̄g = f` on `D` means
 `∫ f_j φ = -∫ g ∂φ/∂z̄_j` for every test function `φ` on `D`.
* `weak_dbar_mulFn`: `v = χ g` satisfies `∫ v ∂ψ/∂z̄_j = -∫ F_j ψ` for every Schwartz `ψ`, with
 `F_j = χ f_j + (∂χ/∂z̄_j) g ∈ L²` (test `χ ψ`, a test function on `D`, in `∂̄g = f`).
* `interior_H1_estimate`: `‖χ g‖²_{H¹} ≤ C (‖g‖² + ‖f‖²)`, via `𝓕F_j = π i ξ_j 𝓕v`
 (`fourier_ae_eq_of_dbar`) and Plancherel.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform Filter Topology
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap

variable {n : ℕ}

/-- The singleton multi-index `{j}`. -/
def singleIdx (j : Fin n) : MultiIdx n 1 := ⟨{j}, Finset.card_singleton j⟩

/-- `∂̄g = f` on `D` for a function `g`, coefficientwise and without signs. -/
lemma IsDbar.integral_single {D : Set (Cn n)} {g : L2Form n 0} {f : L2Form n 1}
    (h : IsDbar D g f) (j : Fin n) {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    ∫ x, ((f.ofLp (singleIdx j) : L2Fn n) : Cn n → ℂ) x * φ x =
      -∫ x, ((g.ofLp default : L2Fn n) : Cn n → ℂ) x * dbarPartial j φ x := by
  rw [h.2 (singleIdx j) φ hφ]
  congr 1
  rw [Finset.sum_eq_single_of_mem (⟨j, Finset.mem_singleton_self j⟩ : {x // x ∈ (singleIdx j).1})
    (Finset.mem_attach _ _)]
  · have hs : wedgeSign (singleIdx j).1 j = 1 := by
      simp [wedgeSign, singleIdx, Finset.filter_singleton]
    rw [hs, one_mul, Subsingleton.elim (MultiIdx.erase (singleIdx j) j _) default]
  · intro b _ hb
    exact absurd (Subtype.ext (Finset.mem_singleton.mp b.2)) hb

/-- Leibniz rule for `∂/∂z̄_j`. -/
lemma dbarPartial_mul {χ ψ : Cn n → ℂ} (hχ : Differentiable ℝ χ) (hψ : Differentiable ℝ ψ)
    (j : Fin n) (x : Cn n) :
    dbarPartial j (fun y => χ y * ψ y) x = χ x * dbarPartial j ψ x + ψ x * dbarPartial j χ x := by
  have e := fderiv_fun_mul (𝕜 := ℝ) (hχ x) (hψ x)
  simp only [dbarPartial, e]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- A test function is bounded. -/
lemma exists_bound_of_isTestFn {D : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- `‖φ f‖ ≤ C ‖f‖` for continuous `φ` bounded by `C`. -/
lemma norm_mulFn_le {φ : Cn n → ℂ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C)
    (f : L2Fn n) : ‖mulFn φ f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_mulFn hφ hC f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- `v = χ g` has `∂v/∂z̄_j = χ f_j + (∂χ/∂z̄_j) g` weakly on all of `ℂⁿ`, tested against Schwartz
functions. -/
theorem weak_dbar_mulFn {D : Set (Cn n)} {χ : Cn n → ℂ} (hχ : IsTestFn D χ) {g : L2Form n 0}
    {f : L2Form n 1} (h : IsDbar D g f) (j : Fin n) (ψ : 𝓢(Cn n, ℂ)) :
    ∫ x, ((mulFn χ (g.ofLp default) : L2Fn n) : Cn n → ℂ) x * dbarPartial j ψ x =
      -∫ x, ((mulFn χ (f.ofLp (singleIdx j)) + mulFn (dbarPartial j χ) (g.ofLp default) :
        L2Fn n) : Cn n → ℂ) x * ψ x := by
  set g0 := g.ofLp default
  set fj := f.ofLp (singleIdx j)
  obtain ⟨M0, -, hM0⟩ := exists_bound_of_isTestFn hχ
  have hdχ : IsTestFn D (dbarPartial j χ) := hχ.dbarPartial j
  obtain ⟨M1, -, hM1⟩ := exists_bound_of_isTestFn hdχ
  have hχc : Continuous χ := hχ.1.continuous
  have hψ : ContDiff ℝ ∞ ψ := ψ.smooth ⊤
  have hdψc : Continuous (dbarPartial j ψ) :=
    (contDiff_dbarPartial hψ (m := 0) (by simp) j).continuous
  have hφ : IsTestFn D (fun x => χ x * ψ x) :=
    ⟨hχ.1.mul hψ, hχ.2.1.mul_right, (tsupport_mul_subset_left).trans hχ.2.2⟩
  have plain := IsDbar.integral_single h j hφ
  simp only at plain
  have hA : Integrable (fun x => (g0 : Cn n → ℂ) x * (χ x * dbarPartial j ψ x)) :=
    integrable_l2Fn_mul_compactSupport g0 (hχc.mul hdψc) hχ.2.1.mul_right
  have hB : Integrable (fun x => (g0 : Cn n → ℂ) x * (ψ x * dbarPartial j χ x)) :=
    integrable_l2Fn_mul_compactSupport g0 (ψ.continuous.mul hdχ.1.continuous) hdχ.2.1.mul_left
  have hC : Integrable (fun x => (fj : Cn n → ℂ) x * (χ x * ψ x)) :=
    integrable_l2Fn_mul_compactSupport fj (hχc.mul ψ.continuous) hχ.2.1.mul_right
  have e1 : ∫ x, ((mulFn χ g0 : L2Fn n) : Cn n → ℂ) x * dbarPartial j ψ x =
      ∫ x, (g0 : Cn n → ℂ) x * (χ x * dbarPartial j ψ x) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulFn hχc hM0 g0] with x hx
    rw [hx]
    ring
  have e2 : ∫ x, ((mulFn χ fj + mulFn (dbarPartial j χ) g0 : L2Fn n) : Cn n → ℂ) x * ψ x =
      (∫ x, (fj : Cn n → ℂ) x * (χ x * ψ x)) +
        ∫ x, (g0 : Cn n → ℂ) x * (ψ x * dbarPartial j χ x) := by
    rw [← integral_add hC hB]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (mulFn χ fj) (mulFn (dbarPartial j χ) g0),
      coeFn_mulFn hχc hM0 fj, coeFn_mulFn hdχ.1.continuous hM1 g0] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    ring
  have e3 : ∫ x, (g0 : Cn n → ℂ) x * dbarPartial j (fun y => χ y * ψ y) x =
      (∫ x, (g0 : Cn n → ℂ) x * (χ x * dbarPartial j ψ x)) +
        ∫ x, (g0 : Cn n → ℂ) x * (ψ x * dbarPartial j χ x) := by
    rw [← integral_add hA hB]
    congr 1
    ext x
    rw [dbarPartial_mul (hχ.1.differentiable (by simp)) (hψ.differentiable (by simp))]
    ring
  rw [e1, e2]
  linear_combination plain - e3

/-- Interior `H¹` estimate: if `∂̄g = f` weakly on `D` and `χ` is a test function on `D`, then
`‖χ g‖²_{H¹} ≤ C (‖g‖² + ‖f‖²)`. -/
theorem interior_H1_estimate {D : Set (Cn n)} {χ : Cn n → ℂ} (hχ : IsTestFn D χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : L2Form n 0) (f : L2Form n 1), IsDbar D g f →
      sobolevNormSq 1 0 (mulForm χ g) ≤ ENNReal.ofReal (C * (‖g‖ ^ 2 + ‖f‖ ^ 2)) := by
  obtain ⟨M0, hM0n, hM0⟩ := exists_bound_of_isTestFn hχ
  have hb : ∀ j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖dbarPartial j χ x‖ ≤ C :=
    fun j => exists_bound_of_isTestFn (hχ.dbarPartial j)
  choose B hB0 hB using hb
  set M1 := ∑ j, B j with hM1def
  have hBM : ∀ j, B j ≤ M1 := fun j =>
    Finset.single_le_sum (f := B) (fun i _ => hB0 i) (Finset.mem_univ j)
  have hM1n : 0 ≤ M1 := Finset.sum_nonneg fun i _ => hB0 i
  refine ⟨M0 ^ 2 + 2 * n * (M0 ^ 2 + M1 ^ 2) + 1, by positivity, fun g f hgf => ?_⟩
  set g0 := g.ofLp default
  set v := mulFn χ g0
  set F : Fin n → L2Fn n := fun j => mulFn χ (f.ofLp (singleIdx j)) + mulFn (dbarPartial j χ) g0
    with hFdef
  have hF : ∀ j, ((𝓕 (F j) : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun ξ =>
      (Real.pi * Complex.I * ξ.ofLp j) * ((𝓕 v : L2Fn n) : Cn n → ℂ) ξ :=
    fun j => fourier_ae_eq_of_dbar j (weak_dbar_mulFn hχ hgf j)
  -- the `H¹` norm of the form is that of its only coefficient
  have h1 : sobolevNormSq 1 0 (mulForm χ g) = sobolevNormSqFn 1 0 v := by
    rw [sobolevNormSq, Fintype.sum_unique]
    rfl
  -- pointwise: `(1 + |ξ|²) |v̂|² ≤ |v̂|² + ∑ |F̂_j|²`
  have hen : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h2 : sobolevNormSqFn 1 0 v ≤ ∫⁻ ξ, (‖((𝓕 v : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
      ∑ j, ‖((𝓕 (F j) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) := by
    unfold sobolevNormSqFn
    refine lintegral_mono_ae ?_
    have hall := ae_all_iff.mpr hF
    filter_upwards [hall] with ξ hξ
    rw [sobolevWeight_zero_right, Real.rpow_one]
    simp only [hen, hξ]
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [EuclideanSpace.norm_sq_eq, add_mul, one_mul, Finset.sum_mul]
    gcongr with j
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
    have h0 : 0 ≤ ‖ξ.ofLp j‖ ^ 2 * ‖((𝓕 v : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 := by positivity
    calc ‖ξ.ofLp j‖ ^ 2 * ‖((𝓕 v : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2
        ≤ Real.pi ^ 2 * (‖ξ.ofLp j‖ ^ 2 * ‖((𝓕 v : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2) :=
          le_mul_of_one_le_left h0 (by nlinarith)
      _ = _ := by ring
  -- Plancherel
  have hmeas : ∀ w : L2Fn n, AEMeasurable (fun ξ => ‖((w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) volume :=
    fun w => (Lp.aestronglyMeasurable w).enorm.pow_const 2
  have h3 : ∫⁻ ξ, (‖((𝓕 v : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
      ∑ j, ‖((𝓕 (F j) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) =
      ENNReal.ofReal (‖v‖ ^ 2) + ∑ j, ENNReal.ofReal (‖F j‖ ^ 2) := by
    rw [lintegral_add_left' (hmeas _), lintegral_finsetSum' _ (fun j _ => hmeas _),
      L2Fn.lintegral_enorm_sq, Lp.norm_fourier_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L2Fn.lintegral_enorm_sq, Lp.norm_fourier_eq]
  -- norm bounds
  have hg0 : ‖g0‖ ≤ ‖g‖ := PiLp.norm_apply_le g default
  have hfj : ∀ j, ‖f.ofLp (singleIdx j)‖ ≤ ‖f‖ := fun j => PiLp.norm_apply_le f _
  have hv : ‖v‖ ≤ M0 * ‖g‖ :=
    (norm_mulFn_le hχ.1.continuous hM0 g0).trans (mul_le_mul_of_nonneg_left hg0 hM0n)
  have hFj : ∀ j, ‖F j‖ ≤ M0 * ‖f‖ + M1 * ‖g‖ := fun j =>
    (norm_add_le _ _).trans (add_le_add
      ((norm_mulFn_le hχ.1.continuous hM0 _).trans (mul_le_mul_of_nonneg_left (hfj j) hM0n))
      ((norm_mulFn_le (hχ.dbarPartial j).1.continuous (fun x => (hB j x).trans (hBM j)) g0).trans
        (mul_le_mul_of_nonneg_left hg0 hM1n)))
  rw [h1]
  refine h2.trans ?_
  rw [h3, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hv2 : ‖v‖ ^ 2 ≤ M0 ^ 2 * ‖g‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hF2 : ∀ j, ‖F j‖ ^ 2 ≤ 2 * M0 ^ 2 * ‖f‖ ^ 2 + 2 * M1 ^ 2 * ‖g‖ ^ 2 := fun j => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hFj j) 2
    nlinarith [sq_nonneg (M0 * ‖f‖ - M1 * ‖g‖)]
  have hsum : ∑ j, ‖F j‖ ^ 2 ≤ n * (2 * M0 ^ 2 * ‖f‖ ^ 2 + 2 * M1 ^ 2 * ‖g‖ ^ 2) := by
    calc ∑ j, ‖F j‖ ^ 2 ≤ ∑ _j : Fin n, (2 * M0 ^ 2 * ‖f‖ ^ 2 + 2 * M1 ^ 2 * ‖g‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hF2 j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrest : 0 ≤ M0 ^ 2 * ‖f‖ ^ 2 + 2 * n * M0 ^ 2 * ‖g‖ ^ 2 + 2 * n * M1 ^ 2 * ‖f‖ ^ 2 +
      ‖g‖ ^ 2 + ‖f‖ ^ 2 := by positivity
  nlinarith

end CConvexGromov.Standard.KohnNirenberg
