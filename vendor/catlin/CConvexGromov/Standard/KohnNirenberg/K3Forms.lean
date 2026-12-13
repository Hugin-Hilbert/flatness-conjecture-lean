import CConvexGromov.Standard.KohnNirenberg.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Form side of node 18.27.3 (a subelliptic gain is at most one)

* `k3_isDbarStar_testForm_deg1`: a smooth compactly supported `(0,1)`-form inside `D` lies in
 `Dom ∂̄*`, with `∂̄*v = -∑_j ∂v_j/∂z_j` (integration by parts; the argument is the one of
 the private lemma `isDbarStar_testForm_deg1` in `Paper/S17/Lem_17_5.lean`).
* `k3Form j₀ hφ`: the form `φ dz̄_{j₀}` for a test function `φ` on `D`.
* `k3_inV_and_Qform_le`: `φ dz̄_{j₀} ∈ 𝒱₁(D)` and
 `Q_D(φ dz̄_{j₀}) + ‖φ dz̄_{j₀}‖² ≤ ((4·#MultiIdx n 2 + n²) M² + B²) vol K` when
 `‖Dφ‖ ≤ M`, `|φ| ≤ B` and `tsupport φ ⊆ K`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

variable {n : ℕ}

/-! ### `∂̄*` of a degree-one test form -/

lemma k3_dbarPartial_conj (j : Fin n) {ψ : Cn n → ℂ} {x : Cn n}
    (hψ : DifferentiableAt ℝ ψ x) :
    dbarPartial j (fun y => starRingEnd ℂ (ψ y)) x = starRingEnd ℂ (dPartial j ψ x) := by
  have hf : ∀ v : Cn n,
      fderiv ℝ (fun y => starRingEnd ℂ (ψ y)) x v = starRingEnd ℂ (fderiv ℝ ψ x v) := by
    intro v
    change fderiv ℝ (⇑Complex.conjCLE ∘ ψ) x v = Complex.conjCLE (fderiv ℝ ψ x v)
    rw [(Complex.conjCLE.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv]
    rfl
  unfold dbarPartial dPartial
  rw [hf, hf]
  simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

/-- Singleton `(0,1)` multi-index `{j}`. -/
def k3SingleIdx (j : Fin n) : MultiIdx n 1 :=
  ⟨{j}, Finset.card_singleton j⟩

/-- Empty `(0,0)` multi-index `∅`. -/
def k3EmptyIdx (n : ℕ) : MultiIdx n 0 :=
  ⟨∅, Finset.card_empty⟩

lemma k3_multiIdx_zero_unique (K : MultiIdx n 0) : K = k3EmptyIdx n :=
  Subtype.ext (Finset.card_eq_zero.mp K.2)

lemma k3_sum_multiIdx_one {M : Type*} [AddCommMonoid M] (F : MultiIdx n 1 → M) :
    (∑ I : MultiIdx n 1, F I) = ∑ j : Fin n, F (k3SingleIdx j) := by
  refine Finset.sum_bij (fun I _ => (Finset.card_eq_one.mp I.2).choose)
    (fun _ _ => Finset.mem_univ _)
    (fun I₁ _ I₂ _ h => ?_)
    (fun j _ => ⟨k3SingleIdx j, Finset.mem_univ _, ?_⟩)
    (fun I _ => ?_)
  · apply Subtype.ext
    rw [(Finset.card_eq_one.mp I₁.2).choose_spec, (Finset.card_eq_one.mp I₂.2).choose_spec, h]
  · exact Finset.singleton_injective (Finset.card_eq_one.mp (k3SingleIdx j).2).choose_spec.symm
  · congr 1
    exact Subtype.ext (Finset.card_eq_one.mp I.2).choose_spec

/-- Classical formal adjoint `∂̄* v = -∑_j ∂v_j/∂z_j` of a `(0,1)`-form coefficient family. -/
noncomputable def k3DbarStarCoeff (v : MultiIdx n 1 → Cn n → ℂ) (_ : MultiIdx n 0)
    (x : Cn n) : ℂ :=
  -∑ j : Fin n, dPartial j (v (k3SingleIdx j)) x

lemma k3_isTestFn_dbarStarCoeff {D : Set (Cn n)}
    {v : MultiIdx n 1 → Cn n → ℂ} (hv : ∀ I, IsTestFn D (v I)) (K : MultiIdx n 0) :
    IsTestFn D (k3DbarStarCoeff v K) := by
  have hsum : IsTestFn D (fun x => ∑ j : Fin n, dPartial j (v (k3SingleIdx j)) x) :=
    IsTestFn.finset_sum Finset.univ fun j _ => (hv (k3SingleIdx j)).dPartial j
  have heq : k3DbarStarCoeff v K =
      ((-1 : ℂ) • fun x => ∑ j : Fin n, dPartial j (v (k3SingleIdx j)) x) := by
    ext x; simp [k3DbarStarCoeff]
  rw [heq]
  exact hsum.smul (-1 : ℂ)

lemma k3_isTestFn_conj {D : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    IsTestFn D (fun x => starRingEnd ℂ (φ x)) := by
  have hsupp : Function.support (fun x => starRingEnd ℂ (φ x)) = Function.support φ := by
    ext x; simp [Function.mem_support]
  have htsupp : tsupport (fun x => starRingEnd ℂ (φ x)) = tsupport φ := by
    simp [tsupport, hsupp]
  refine ⟨Complex.conjCLE.contDiff.comp hφ.1, ?_, ?_⟩
  · change IsCompact (tsupport _)
    rw [htsupp]
    exact hφ.2.1
  · rw [htsupp]
    exact hφ.2.2

/-- Every compactly supported smooth `(0,1)`-form inside `D` lies in `Dom ∂̄*` with
`∂̄* v = -∑_j ∂v_j/∂z_j`. -/
theorem k3_isDbarStar_testForm_deg1 {D : Set (Cn n)}
    (v : MultiIdx n 1 → Cn n → ℂ) (hv : ∀ I, IsTestFn D (v I)) :
    IsDbarStar D (testFormToL2 v hv)
      (testFormToL2 (k3DbarStarCoeff v) (k3_isTestFn_dbarStarCoeff hv)) := by
  refine ⟨supportedIn_testFormToL2 _ _, fun w f _ hwf => ?_⟩
  rw [PiLp.inner_apply, PiLp.inner_apply, k3_sum_multiIdx_one]
  have hsum0 : (∑ K : MultiIdx n 0,
      ⟪w.ofLp K, (testFormToL2 (k3DbarStarCoeff v)
        (k3_isTestFn_dbarStarCoeff hv)).ofLp K⟫_ℂ) =
      ⟪w.ofLp (k3EmptyIdx n), (testFormToL2 (k3DbarStarCoeff v)
        (k3_isTestFn_dbarStarCoeff hv)).ofLp (k3EmptyIdx n)⟫_ℂ := by
    have huniv : (Finset.univ : Finset (MultiIdx n 0)) = {k3EmptyIdx n} := by
      ext K
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact k3_multiIdx_zero_unique K
    rw [huniv, Finset.sum_singleton]
  rw [hsum0]
  have hj_eq : ∀ j : Fin n,
      ⟪f.ofLp (k3SingleIdx j), (testFormToL2 v hv).ofLp (k3SingleIdx j)⟫_ℂ =
        -∫ x, ⟪((w.ofLp (k3EmptyIdx n) : L2Fn n) : Cn n → ℂ) x,
          dPartial j (v (k3SingleIdx j)) x⟫_ℂ := by
    intro j
    let φj : Cn n → ℂ := fun x => starRingEnd ℂ (v (k3SingleIdx j) x)
    have hφj : IsTestFn D φj := k3_isTestFn_conj (hv (k3SingleIdx j))
    have hdbar := hwf.2 (k3SingleIdx j) φj hφj
    have hattach : (∑ k ∈ (k3SingleIdx j).1.attach,
        wedgeSign (k3SingleIdx j).1 k.1 *
          ∫ x, ((w.ofLp ((k3SingleIdx j).erase k.1 k.2) : L2Fn n) : Cn n → ℂ) x *
            dbarPartial k.1 φj x) =
        ∫ x, ((w.ofLp (k3EmptyIdx n) : L2Fn n) : Cn n → ℂ) x *
          starRingEnd ℂ (dPartial j (v (k3SingleIdx j)) x) := by
      have hcard : (k3SingleIdx j).1.attach = {⟨j, Finset.mem_singleton_self j⟩} := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
        apply Subtype.ext
        exact Finset.mem_singleton.mp hk
      rw [hcard, Finset.sum_singleton]
      have hwsign : wedgeSign (k3SingleIdx j).1 j = 1 := by
        unfold wedgeSign k3SingleIdx
        have hflt : ({j} : Finset (Fin n)).filter (· < j) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hlt⟩
          exact lt_irrefl _ hlt
        rw [hflt]; simp
      have herase : (k3SingleIdx j).erase j (Finset.mem_singleton_self j) = k3EmptyIdx n :=
        k3_multiIdx_zero_unique _
      rw [hwsign, one_mul, herase]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [φj]
      rw [k3_dbarPartial_conj j ((hv (k3SingleIdx j)).1.differentiable (by simp) x)]
    rw [hattach] at hdbar
    have hlhs : ⟪f.ofLp (k3SingleIdx j), (testFormToL2 v hv).ofLp (k3SingleIdx j)⟫_ℂ =
        starRingEnd ℂ (∫ x, ((f.ofLp (k3SingleIdx j) : L2Fn n) : Cn n → ℂ) x * φj x) := by
      rw [L2.inner_def, testFormToL2_ofLp, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (hv (k3SingleIdx j)).1.continuous
        (hv (k3SingleIdx j)).2.1] with x hx
      rw [hx, RCLike.inner_apply]
      simp [φj, mul_comm]
    rw [hlhs, hdbar, map_neg, ← integral_conj]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [RCLike.inner_apply]
    simp [mul_comm]
  simp_rw [hj_eq, ← integral_neg]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x => -⟪((w.ofLp (k3EmptyIdx n) : L2Fn n) : Cn n → ℂ) x,
        dPartial j (v (k3SingleIdx j)) x⟫_ℂ) volume := by
    intro j _
    have hdj := (hv (k3SingleIdx j)).dPartial j
    have hmul := integrable_l2Fn_mul_compactSupport (w.ofLp (k3EmptyIdx n))
      (k3_isTestFn_conj hdj).1.continuous (k3_isTestFn_conj hdj).2.1
    have heq : (fun x => -⟪((w.ofLp (k3EmptyIdx n) : L2Fn n) : Cn n → ℂ) x,
        dPartial j (v (k3SingleIdx j)) x⟫_ℂ) =
        fun x => -(starRingEnd ℂ (((w.ofLp (k3EmptyIdx n) : L2Fn n) : Cn n → ℂ) x *
          starRingEnd ℂ (dPartial j (v (k3SingleIdx j)) x))) := by
      ext x; rw [RCLike.inner_apply]; simp [mul_comm]
    rw [heq]
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hmul).neg
  rw [← integral_finsetSum Finset.univ hint, L2.inner_def, testFormToL2_ofLp]
  refine integral_congr_ae ?_
  have hK := k3_isTestFn_dbarStarCoeff hv (k3EmptyIdx n)
  filter_upwards [coeFn_testFnToL2 hK.1.continuous hK.2.1] with x hx
  rw [hx]
  unfold k3DbarStarCoeff
  rw [inner_neg_right, inner_sum, Finset.sum_neg_distrib]

/-! ### The form `φ dz̄_{j₀}` -/

/-- Coefficients of `φ dz̄_{j₀}`. -/
noncomputable def k3Coeffs (j₀ : Fin n) (φ : Cn n → ℂ) : MultiIdx n 1 → Cn n → ℂ :=
  fun I => if I = k3SingleIdx j₀ then φ else 0

lemma k3_isTestFn_coeffs {D : Set (Cn n)} (j₀ : Fin n) {φ : Cn n → ℂ} (hφ : IsTestFn D φ)
    (I : MultiIdx n 1) : IsTestFn D (k3Coeffs j₀ φ I) := by
  unfold k3Coeffs
  split_ifs
  · exact hφ
  · exact isTestFn_zero D

/-- The form `φ dz̄_{j₀}` in `L²`. -/
noncomputable def k3Form {D : Set (Cn n)} (j₀ : Fin n) {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    L2Form n 1 :=
  testFormToL2 (k3Coeffs j₀ φ) (k3_isTestFn_coeffs j₀ hφ)

lemma k3Form_ofLp_single {D : Set (Cn n)} (j₀ : Fin n) {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    (k3Form j₀ hφ).ofLp (k3SingleIdx j₀) = testFnToL2 hφ.1.continuous hφ.2.1 := by
  unfold k3Form
  rw [testFormToL2_ofLp]
  congr 1; simp [k3Coeffs]

/-! ### Pointwise and `L²` bounds -/

lemma k3_norm_dbarPartial_le (j : Fin n) (h : Cn n → ℂ) (x : Cn n) :
    ‖dbarPartial j h x‖ ≤ ‖fderiv ℝ h x‖ := by
  have hA : ‖fderiv ℝ h x (EuclideanSpace.single j 1)‖ ≤ ‖fderiv ℝ h x‖ := by
    simpa using
      (fderiv ℝ h x).le_opNorm (EuclideanSpace.single j (1 : ℂ))
  have hB : ‖fderiv ℝ h x (EuclideanSpace.single j Complex.I)‖ ≤ ‖fderiv ℝ h x‖ := by
    simpa using
      (fderiv ℝ h x).le_opNorm (EuclideanSpace.single j Complex.I)
  unfold dbarPartial
  calc ‖(1 / 2 : ℂ) * (fderiv ℝ h x (EuclideanSpace.single j 1) +
        Complex.I * fderiv ℝ h x (EuclideanSpace.single j Complex.I))‖
      ≤ ‖(1 / 2 : ℂ)‖ * (‖fderiv ℝ h x (EuclideanSpace.single j 1)‖ +
          ‖Complex.I * fderiv ℝ h x (EuclideanSpace.single j Complex.I)‖) := by
        rw [norm_mul]; gcongr; exact norm_add_le _ _
    _ = 1 / 2 * (‖fderiv ℝ h x (EuclideanSpace.single j 1)‖ +
          ‖fderiv ℝ h x (EuclideanSpace.single j Complex.I)‖) := by simp
    _ ≤ ‖fderiv ℝ h x‖ := by linarith

lemma k3_norm_dPartial_le (j : Fin n) (h : Cn n → ℂ) (x : Cn n) :
    ‖dPartial j h x‖ ≤ ‖fderiv ℝ h x‖ := by
  have hA : ‖fderiv ℝ h x (EuclideanSpace.single j 1)‖ ≤ ‖fderiv ℝ h x‖ := by
    simpa using
      (fderiv ℝ h x).le_opNorm (EuclideanSpace.single j (1 : ℂ))
  have hB : ‖fderiv ℝ h x (EuclideanSpace.single j Complex.I)‖ ≤ ‖fderiv ℝ h x‖ := by
    simpa using
      (fderiv ℝ h x).le_opNorm (EuclideanSpace.single j Complex.I)
  unfold dPartial
  calc ‖(1 / 2 : ℂ) * (fderiv ℝ h x (EuclideanSpace.single j 1) -
        Complex.I * fderiv ℝ h x (EuclideanSpace.single j Complex.I))‖
      ≤ ‖(1 / 2 : ℂ)‖ * (‖fderiv ℝ h x (EuclideanSpace.single j 1)‖ +
          ‖Complex.I * fderiv ℝ h x (EuclideanSpace.single j Complex.I)‖) := by
        rw [norm_mul]; gcongr; exact norm_sub_le _ _
    _ = 1 / 2 * (‖fderiv ℝ h x (EuclideanSpace.single j 1)‖ +
          ‖fderiv ℝ h x (EuclideanSpace.single j Complex.I)‖) := by simp
    _ ≤ ‖fderiv ℝ h x‖ := by linarith

lemma k3_norm_fderiv_coeffs_le (j₀ : Fin n) (φ : Cn n → ℂ) (I : MultiIdx n 1) (x : Cn n) :
    ‖fderiv ℝ (k3Coeffs j₀ φ I) x‖ ≤ ‖fderiv ℝ φ x‖ := by
  unfold k3Coeffs
  split_ifs
  · exact le_rfl
  · have : fderiv ℝ (0 : Cn n → ℂ) x = 0 := by
      rw [show (0 : Cn n → ℂ) = fun _ => 0 from rfl, fderiv_const_apply]
    rw [this, norm_zero]
    exact norm_nonneg _

lemma k3_norm_wedgeSign (J : Finset (Fin n)) (j : Fin n) : ‖wedgeSign J j‖ = 1 := by
  unfold wedgeSign
  simp

lemma k3_norm_dbarCoeff_le (j₀ : Fin n) (φ : Cn n → ℂ) (J : MultiIdx n (1 + 1)) (x : Cn n) :
    ‖classicalDbarCoeff (k3Coeffs j₀ φ) J x‖ ≤ 2 * ‖fderiv ℝ φ x‖ := by
  unfold classicalDbarCoeff
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ J.1.attach, ‖wedgeSign J.1 j.1 *
      dbarPartial j.1 (k3Coeffs j₀ φ (J.erase j.1 j.2)) x‖ ≤ ‖fderiv ℝ φ x‖ := by
    intro j _
    rw [norm_mul, k3_norm_wedgeSign, one_mul]
    exact (k3_norm_dbarPartial_le _ _ _).trans (k3_norm_fderiv_coeffs_le _ _ _ _)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
  rw [Finset.card_attach, J.2, nsmul_eq_mul]
  norm_num

lemma k3_norm_dbarStarCoeff_le (j₀ : Fin n) (φ : Cn n → ℂ) (K : MultiIdx n 0) (x : Cn n) :
    ‖k3DbarStarCoeff (k3Coeffs j₀ φ) K x‖ ≤ n * ‖fderiv ℝ φ x‖ := by
  unfold k3DbarStarCoeff
  rw [norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ‖dPartial j (k3Coeffs j₀ φ (k3SingleIdx j)) x‖ ≤ ‖fderiv ℝ φ x‖ := fun j _ =>
    (k3_norm_dPartial_le _ _ _).trans (k3_norm_fderiv_coeffs_le _ _ _ _)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `L²` bound for a test function bounded by `B` and supported in `K`. -/
lemma k3_norm_sq_testFnToL2_le {h : Cn n → ℂ} (hcont : Continuous h) (hcs : HasCompactSupport h)
    {K : Set (Cn n)} (hK : MeasurableSet K) (hKfin : volume K ≠ ⊤) {B : ℝ}
    (hb : ∀ x, ‖h x‖ ≤ B) (hsupp : ∀ x ∉ K, h x = 0) :
    ‖testFnToL2 hcont hcs‖ ^ 2 ≤ B ^ 2 * (volume K).toReal := by
  rw [← L2Fn.integral_norm_sq]
  have hae : (fun x => ‖((testFnToL2 hcont hcs : L2Fn n) : Cn n → ℂ) x‖ ^ 2) =ᵐ[volume]
      fun x => ‖h x‖ ^ 2 := by
    filter_upwards [coeFn_testFnToL2 hcont hcs] with x hx
    rw [hx]
  rw [integral_congr_ae hae]
  have hle : ∀ x, ‖h x‖ ^ 2 ≤ K.indicator (fun _ => B ^ 2) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    · rw [Set.indicator_of_notMem hx, hsupp x hx, norm_zero]
      norm_num
  have hint : Integrable (K.indicator (fun _ => B ^ 2)) volume :=
    (integrableOn_const hKfin).integrable_indicator hK
  calc ∫ x, ‖h x‖ ^ 2 ≤ ∫ x, K.indicator (fun _ => B ^ 2) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint
          (Filter.Eventually.of_forall hle)
    _ = B ^ 2 * (volume K).toReal := by
        rw [integral_indicator_const _ hK, smul_eq_mul, mul_comm, measureReal_def]

/-- `φ dz̄_{j₀} ∈ 𝒱₁(D)`, and `Q_D + ‖·‖²` is bounded by the sup norms of `φ` and `Dφ`
times the volume of a set containing the support. -/
theorem k3_inV_and_Qform_le {D : Set (Cn n)} (hD : IsOpen D) (j₀ : Fin n) {φ : Cn n → ℂ}
    (hφ : IsTestFn D φ) {K : Set (Cn n)} (hK : MeasurableSet K) (hKfin : volume K ≠ ⊤)
    (hφK : tsupport φ ⊆ K) {M B : ℝ} (hM : ∀ x, ‖fderiv ℝ φ x‖ ≤ M) (hB : ∀ x, ‖φ x‖ ≤ B) :
    InV D (k3Form j₀ hφ) ∧
      Qform D (k3Form j₀ hφ) + ‖k3Form j₀ hφ‖ ^ 2 ≤
        (((4 * Fintype.card (MultiIdx n (1 + 1)) + n ^ 2 : ℕ) : ℝ) * M ^ 2 + B ^ 2) *
          (volume K).toReal := by
  set v := k3Coeffs j₀ φ
  have hv := k3_isTestFn_coeffs j₀ hφ
  have hf := isDbar_testForm v hv
  have hg := k3_isDbarStar_testForm_deg1 v hv
  refine ⟨⟨supportedIn_testFormToL2 _ _, ⟨_, hf⟩, ⟨_, hg⟩⟩, ?_⟩
  change Qform D (testFormToL2 v hv) + ‖testFormToL2 v hv‖ ^ 2 ≤ _
  rw [Qform_eq hD hf hg]
  have hV : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- vanishing off `K`
  have hφ0 : ∀ x ∉ K, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφK h)
  have hDφ0 : ∀ x ∉ K, fderiv ℝ φ x = 0 := fun x hx =>
    Function.notMem_support.mp fun h => hx (hφK (support_fderiv_subset ℝ h))
  have hcoef0 : ∀ I x, x ∉ K → k3Coeffs j₀ φ I x = 0 := by
    intro I x hx
    unfold k3Coeffs
    split_ifs
    · exact hφ0 x hx
    · rfl
  have hDcoef0 : ∀ I x, x ∉ K → fderiv ℝ (k3Coeffs j₀ φ I) x = 0 := by
    intro I x hx
    exact norm_le_zero_iff.mp ((k3_norm_fderiv_coeffs_le j₀ φ I x).trans
      (by rw [hDφ0 x hx, norm_zero]))
  -- `‖∂̄u‖²`
  have hf_le : ‖testFormToL2 (classicalDbarCoeff v) (isTestFn_classicalDbarCoeff hv)‖ ^ 2 ≤
      (Fintype.card (MultiIdx n (1 + 1)) : ℝ) * ((2 * M) ^ 2 * (volume K).toReal) := by
    rw [L2Form.norm_sq_eq_sum]
    refine (Finset.sum_le_card_nsmul _ _ ((2 * M) ^ 2 * (volume K).toReal) fun J _ => ?_).trans
      (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ]))
    rw [testFormToL2_ofLp]
    refine k3_norm_sq_testFnToL2_le _ _ hK hKfin (fun x => ?_) (fun x hx => ?_)
    · exact (k3_norm_dbarCoeff_le j₀ φ J x).trans (by have := hM x; nlinarith)
    · unfold classicalDbarCoeff
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold dbarPartial
      rw [hDcoef0 _ x hx]
      simp
  -- `‖∂̄*u‖²`
  have hg_le : ‖testFormToL2 (k3DbarStarCoeff v) (k3_isTestFn_dbarStarCoeff hv)‖ ^ 2 ≤
      ((n : ℝ) * M) ^ 2 * (volume K).toReal := by
    rw [L2Form.norm_sq_eq_sum, Fintype.sum_unique, testFormToL2_ofLp]
    refine k3_norm_sq_testFnToL2_le _ _ hK hKfin (fun x => ?_) (fun x hx => ?_)
    · exact (k3_norm_dbarStarCoeff_le j₀ φ _ x).trans
        (mul_le_mul_of_nonneg_left (hM x) (Nat.cast_nonneg n))
    · unfold k3DbarStarCoeff
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold dPartial
      rw [hDcoef0 _ x hx]
      simp
  -- `‖u‖²`
  have hu_le : ‖testFormToL2 v hv‖ ^ 2 ≤ B ^ 2 * (volume K).toReal := by
    rw [L2Form.norm_sq_eq_sum]
    have hsingle : ∀ I ∈ (Finset.univ : Finset (MultiIdx n 1)), I ≠ k3SingleIdx j₀ →
        ‖(testFormToL2 v hv).ofLp I‖ ^ 2 = 0 := by
      intro I _ hI
      have h0 : (testFormToL2 v hv).ofLp I = 0 := by
        rw [testFormToL2_ofLp]
        apply Lp.ext
        filter_upwards [coeFn_testFnToL2 (hv I).1.continuous (hv I).2.1,
          l2Fn_coeFn_zero] with x hx hx0
        rw [hx, hx0]
        simp [k3Coeffs, hI]
      rw [h0, norm_zero]
      norm_num
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) hsingle, testFormToL2_ofLp]
    refine k3_norm_sq_testFnToL2_le _ _ hK hKfin (fun x => ?_) (fun x hx => hcoef0 _ x hx)
    simp only [v, k3Coeffs]
    exact hB x
  have hcard : (((4 * Fintype.card (MultiIdx n (1 + 1)) + n ^ 2 : ℕ) : ℝ)) =
      4 * (Fintype.card (MultiIdx n (1 + 1)) : ℝ) + (n : ℝ) ^ 2 := by push_cast; ring
  rw [hcard]
  nlinarith [hf_le, hg_le, hu_le]

end CConvexGromov.Standard.KohnNirenberg
