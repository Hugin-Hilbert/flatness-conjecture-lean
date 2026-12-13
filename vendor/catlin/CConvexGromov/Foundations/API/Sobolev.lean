-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Foundations.Sobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Foundational API for `RealStructure.lean` and `Sobolev.lean`

Proved API lemmas (with zero `sorry`) for:
* `instInnerProductSpaceRealCn` (`ℂⁿ` as a `2n`-dimensional real inner product space),
* `L2Fn`, `MultiIdx`, `L2Form`, and `SupportedIn`,
* `sobolevWeight`, `sobolevNormSqFn`, and `sobolevNormSq` (positivity, Plancherel identity at
 `s = 0, b = 0`, monotonicity in `s`, antotonicity in `b`, logarithmic absorption for `s < α`,
 Fourier frequency-scaling bounds, and Hilbert-space / vector-space bounds),
* `restrSobolevNormSq` (upper bound by `sobolevNormSq`, monotonicity in `s`, domain monotonicity,
 a.e. congruence, scaling, subadditivity, coefficientwise decomposition, and `s = 0` `L²`
 characterization),
* `gagliardoSeminormSqFn`, `gagliardoSeminormSq`, `logGagliardoKernel`,
 `logGagliardoSeminormSqFn`, and `logGagliardoSeminormSq` (nonnegativity, antotonicity in `b`,
 comparison at `b = 0`, scaling, subadditivity, and Tonelli integration-order symmetry).
-/

namespace CConvexGromov

open MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace

variable {n : ℕ}

/-! ### Real inner-product structure on `ℂⁿ` (`RealStructure.lean`) -/

/-- The real inner product on `Cn n` is the real part of the Hermitian inner product. -/
@[simp]
lemma real_inner_cn (x y : Cn n) : @inner ℝ (Cn n) _ x y = (⟪x, y⟫_ℂ).re :=
  rfl

/-- `Cn n = ℂⁿ` has real dimension `2 * n`. -/
@[simp]
theorem finrank_real_cn (n : ℕ) : Module.finrank ℝ (Cn n) = 2 * n := by
  have hℂ : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  rw [((EuclideanSpace.equiv (Fin n) ℂ).toLinearEquiv.restrictScalars ℝ).finrank_eq,
    Module.finrank_pi_fintype]
  simp [hℂ, mul_comm]

/-! ### Multi-indices `MultiIdx`, `L2Fn`, and `L2Form` -/

@[simp]
lemma MultiIdx.card_coe {q : ℕ} (I : MultiIdx n q) : I.1.card = q :=
  I.2

/-- The number of increasing multi-indices of length `q` in `{0, …, n - 1}` is `n.choose q`. -/
@[simp]
theorem card_multiIdx (n q : ℕ) : Fintype.card (MultiIdx n q) = n.choose q := by
  let S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard q
  have h_equiv : MultiIdx n q ≃ {I : Finset (Fin n) // I ∈ S} :=
    { toFun := fun I => ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
      invFun := fun I => ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr h_equiv, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- There are no multi-indices of length `q > n`. -/
theorem isEmpty_multiIdx_of_lt {q : ℕ} (h : n < q) : IsEmpty (MultiIdx n q) :=
  ⟨fun I => absurd (I.2 ▸ I.1.card_le_univ) (by simpa using h.not_ge)⟩

/-- In degree `0`, `MultiIdx n 0` has the unique element `∅`. -/
instance instUniqueMultiIdxZero (n : ℕ) : Unique (MultiIdx n 0) where
  default := ⟨∅, Finset.card_empty⟩
  uniq I := Subtype.ext (Finset.card_eq_zero.mp I.2)

/-- For `f : L2Fn n`, the Lebesgue integral of `‖f x‖ₑ ^ 2` equals `ENNReal.ofReal (‖f‖ ^ 2)`. -/
theorem L2Fn.lintegral_enorm_sq (f : L2Fn n) :
    ∫⁻ x : Cn n, ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h_norm : ENNReal.ofReal (‖f‖ ^ 2) = (eLpNorm f 2 volume) ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg f), ofReal_norm, Lp.enorm_def]
  rw [h_norm, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have h_exp : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h_exp, ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]

/-- Every `f : L2Fn n` has integrable squared norm `x ↦ ‖f x‖ ^ 2`. -/
theorem L2Fn.integrable_norm_sq (f : L2Fn n) :
    Integrable (fun x : Cn n => ‖((f : L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

/-- For `f : L2Fn n`, the Bochner integral `∫ x, ‖f x‖ ^ 2` equals `‖f‖ ^ 2`. -/
theorem L2Fn.integral_norm_sq (f : L2Fn n) :
    (∫ x : Cn n, ‖((f : L2Fn n) : Cn n → ℂ) x‖ ^ 2) = ‖f‖ ^ 2 := by
  have h_int := L2Fn.integrable_norm_sq f
  have h_nonneg : 0 ≤ᵐ[volume] fun x : Cn n => ‖((f : L2Fn n) : Cn n → ℂ) x‖ ^ 2 :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae h_nonneg h_int.aestronglyMeasurable]
  have h_congr : (∫⁻ x : Cn n, ENNReal.ofReal (‖((f : L2Fn n) : Cn n → ℂ) x‖ ^ 2)) =
      ∫⁻ x : Cn n, ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h_congr, L2Fn.lintegral_enorm_sq, ENNReal.toReal_ofReal (sq_nonneg ‖f‖)]

/-- The squared norm of `u : L2Form n q` is the sum of squared norms of its coefficients. -/
theorem L2Form.norm_sq_eq_sum {q : ℕ} (u : L2Form n q) :
    ‖u‖ ^ 2 = ∑ I : MultiIdx n q, ‖u.ofLp I‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u

/-- In `ℝ≥0∞`, `ENNReal.ofReal (‖u‖ ^ 2)` equals `∑ I, ∫⁻ x, ‖u_I x‖ₑ ^ 2`. -/
theorem L2Form.ofReal_norm_sq_eq_sum_lintegral {q : ℕ} (u : L2Form n q) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∑ I : MultiIdx n q, ∫⁻ x : Cn n, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
  rw [L2Form.norm_sq_eq_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun I _ => (L2Fn.lintegral_enorm_sq (u.ofLp I)).symm

/-- The Bochner integral of the pointwise squared norm `∑ I, ‖u_I x‖ ^ 2` equals `‖u‖ ^ 2`. -/
theorem L2Form.integral_sum_norm_sq {q : ℕ} (u : L2Form n q) :
    (∫ x : Cn n, ∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) = ‖u‖ ^ 2 := by
  rw [integral_finsetSum _ (fun I _ => L2Fn.integrable_norm_sq (u.ofLp I)), L2Form.norm_sq_eq_sum]
  exact Finset.sum_congr rfl fun I _ => L2Fn.integral_norm_sq (u.ofLp I)

/-! ### `SupportedIn`: zero-extended forms -/

@[simp]
theorem SupportedIn.zero (D : Set (Cn n)) {q : ℕ} : SupportedIn D (0 : L2Form n q) := by
  intro I
  have h0 : (((0 : L2Fn n) : Cn n → ℂ)) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 _
  exact ae_restrict_of_ae h0

theorem SupportedIn.add {D : Set (Cn n)} {q : ℕ} {u v : L2Form n q}
    (hu : SupportedIn D u) (hv : SupportedIn D v) : SupportedIn D (u + v) := by
  intro I
  change (((u.ofLp I + v.ofLp I : L2Fn n) : Cn n → ℂ)) =ᵐ[volume.restrict Dᶜ] 0
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (u.ofLp I) (v.ofLp I)), hu I, hv I]
    with x hadd hx hy
  rw [hadd, Pi.add_apply, hx, hy, Pi.zero_apply, add_zero]

theorem SupportedIn.neg {D : Set (Cn n)} {q : ℕ} {u : L2Form n q}
    (hu : SupportedIn D u) : SupportedIn D (-u) := by
  intro I
  change (((-u.ofLp I : L2Fn n) : Cn n → ℂ)) =ᵐ[volume.restrict Dᶜ] 0
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg (u.ofLp I)), hu I] with x hneg hx
  rw [hneg, Pi.neg_apply, hx, Pi.zero_apply, neg_zero]

theorem SupportedIn.sub {D : Set (Cn n)} {q : ℕ} {u v : L2Form n q}
    (hu : SupportedIn D u) (hv : SupportedIn D v) : SupportedIn D (u - v) := by
  intro I
  change (((u.ofLp I - v.ofLp I : L2Fn n) : Cn n → ℂ)) =ᵐ[volume.restrict Dᶜ] 0
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (u.ofLp I) (v.ofLp I)), hu I, hv I]
    with x hsub hx hy
  rw [hsub, Pi.sub_apply, hx, hy, Pi.zero_apply, sub_zero]

theorem SupportedIn.smul {D : Set (Cn n)} {q : ℕ} (c : ℂ) {u : L2Form n q}
    (hu : SupportedIn D u) : SupportedIn D (c • u) := by
  intro I
  change (((c • u.ofLp I : L2Fn n) : Cn n → ℂ)) =ᵐ[volume.restrict Dᶜ] 0
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (u.ofLp I)), hu I] with x hsmul hx
  rw [hsmul, Pi.smul_apply, hx, Pi.zero_apply, smul_zero]

/-- `SupportedIn` is monotone in the set `D`. -/
theorem SupportedIn.mono {D₁ D₂ : Set (Cn n)} {q : ℕ} {u : L2Form n q}
    (h : D₁ ⊆ D₂) (hu : SupportedIn D₁ u) : SupportedIn D₂ u := fun I =>
  ae_restrict_of_ae_restrict_of_subset (Set.compl_subset_compl.mpr h) (hu I)

/-- Every `L2Form` is supported in `Set.univ`. -/
@[simp]
theorem supportedIn_univ {q : ℕ} (u : L2Form n q) : SupportedIn Set.univ u := by
  intro I
  simp only [Set.compl_univ, Measure.restrict_empty, ae_zero,
    Filter.EventuallyEq, Filter.eventually_bot]

/-- A form is supported in `∅` iff it is `0`. -/
@[simp]
theorem supportedIn_empty_iff {q : ℕ} (u : L2Form n q) :
    SupportedIn (∅ : Set (Cn n)) u ↔ u = 0 := by
  constructor
  · intro h
    apply WithLp.ofLp_injective 2
    funext I
    rw [WithLp.ofLp_zero, Pi.zero_apply, Lp.ext_iff]
    have hI := h I
    rw [Set.compl_empty, Measure.restrict_univ] at hI
    have h0 : (((0 : L2Fn n) : Cn n → ℂ)) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 _
    exact hI.trans h0.symm
  · rintro rfl
    exact SupportedIn.zero ∅

/-- For measurable `D` and `SupportedIn D u`, the `L²` integral of `u` over `D` equals `‖u‖ ^ 2`. -/
theorem SupportedIn.setIntegral_sum_norm_sq {D : Set (Cn n)} (hD : MeasurableSet D)
    {q : ℕ} {u : L2Form n q} (hu : SupportedIn D u) :
    (∫ x in D, ∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) = ‖u‖ ^ 2 := by
  have h_sum_int : Integrable (fun x : Cn n =>
      ∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume :=
    integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq (u.ofLp I)
  have h_compl_zero : (∫ x in Dᶜ,
      ∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) = 0 := by
    have hae : (fun x : Cn n => ∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)
        =ᵐ[volume.restrict Dᶜ] 0 := by
      have hall : ∀ᵐ x ∂(volume.restrict Dᶜ), ∀ I : MultiIdx n q,
          ((u.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
        Filter.eventually_all.mpr hu
      filter_upwards [hall] with x hx
      simp [hx]
    rw [integral_congr_ae hae]
    simp
  have h_split := integral_add_compl hD h_sum_int
  rw [h_compl_zero, add_zero, L2Form.integral_sum_norm_sq] at h_split
  exact h_split

/-! ### `sobolevWeight`: positivity, special values, monotonicity, logarithmic absorption -/

lemma one_le_one_add_norm_sq (ξ : Cn n) : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg ‖ξ‖)

lemma one_add_norm_sq_pos (ξ : Cn n) : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_norm_sq ξ)

lemma exp_one_add_norm_pos (ξ : Cn n) : (0 : ℝ) < Real.exp 1 + ‖ξ‖ :=
  add_pos_of_pos_of_nonneg (Real.exp_pos 1) (norm_nonneg ξ)

/-- `log(e + ‖ξ‖) ≥ 1` for every `ξ : Cn n`. -/
lemma one_le_log_exp_one_add_norm (ξ : Cn n) : (1 : ℝ) ≤ Real.log (Real.exp 1 + ‖ξ‖) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + ‖ξ‖) :=
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (norm_nonneg ξ))

lemma log_exp_one_add_norm_pos (ξ : Cn n) : (0 : ℝ) < Real.log (Real.exp 1 + ‖ξ‖) :=
  lt_of_lt_of_le zero_lt_one (one_le_log_exp_one_add_norm ξ)

/-- `sobolevWeight s b ξ` is strictly positive for all `s, b : ℝ` and `ξ : Cn n`. -/
theorem sobolevWeight_pos (s b : ℝ) (ξ : Cn n) : 0 < sobolevWeight s b ξ :=
  div_pos (Real.rpow_pos_of_pos (one_add_norm_sq_pos ξ) s)
    (Real.rpow_pos_of_pos (log_exp_one_add_norm_pos ξ) (2 * b))

theorem sobolevWeight_nonneg (s b : ℝ) (ξ : Cn n) : 0 ≤ sobolevWeight s b ξ :=
  (sobolevWeight_pos s b ξ).le

/-- At `s = 0, b = 0`, `sobolevWeight 0 0 ξ = 1`. -/
@[simp]
theorem sobolevWeight_zero_zero (ξ : Cn n) : sobolevWeight 0 0 ξ = 1 := by
  simp [sobolevWeight]

/-- At `b = 0`, `sobolevWeight s 0 ξ = (1 + ‖ξ‖ ^ 2) ^ s`. -/
@[simp]
theorem sobolevWeight_zero_right (s : ℝ) (ξ : Cn n) :
    sobolevWeight s 0 ξ = (1 + ‖ξ‖ ^ 2) ^ s := by
  simp [sobolevWeight]

/-- At `ξ = 0`, `sobolevWeight s b 0 = 1`. -/
@[simp]
theorem sobolevWeight_at_zero (s b : ℝ) : sobolevWeight s b (0 : Cn n) = 1 := by
  simp [sobolevWeight]

/-- `sobolevWeight` is continuous in `ξ`. -/
@[fun_prop]
theorem continuous_sobolevWeight (s b : ℝ) : Continuous (sobolevWeight s b : Cn n → ℝ) := by
  unfold sobolevWeight
  refine Continuous.div ?_ ?_ (fun ξ => (Real.rpow_pos_of_pos (log_exp_one_add_norm_pos ξ) _).ne')
  · exact (continuous_const.add (continuous_norm.pow 2)).rpow continuous_const
      (fun ξ => Or.inl (one_add_norm_sq_pos ξ).ne')
  · exact ((continuous_const.add continuous_norm).log
      (fun ξ => (exp_one_add_norm_pos ξ).ne')).rpow
      continuous_const (fun ξ => Or.inl (log_exp_one_add_norm_pos ξ).ne')

@[fun_prop]
theorem measurable_sobolevWeight (s b : ℝ) : Measurable (sobolevWeight s b : Cn n → ℝ) :=
  (continuous_sobolevWeight s b).measurable

/-- `sobolevWeight s b ξ` is monotone in `s`. -/
theorem sobolevWeight_mono_s {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (b : ℝ) (ξ : Cn n) :
    sobolevWeight s₁ b ξ ≤ sobolevWeight s₂ b ξ := by
  unfold sobolevWeight
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_sq ξ) hs)
    (Real.rpow_pos_of_pos (log_exp_one_add_norm_pos ξ) (2 * b)).le

/-- `sobolevWeight s b ξ` is antitone in the logarithmic loss parameter `b`. -/
theorem sobolevWeight_anti_b (s : ℝ) {b₁ b₂ : ℝ} (hb : b₂ ≤ b₁) (ξ : Cn n) :
    sobolevWeight s b₁ ξ ≤ sobolevWeight s b₂ ξ := by
  unfold sobolevWeight
  exact div_le_div_of_nonneg_left
    (Real.rpow_pos_of_pos (one_add_norm_sq_pos ξ) s).le
    (Real.rpow_pos_of_pos (log_exp_one_add_norm_pos ξ) (2 * b₂))
    (Real.rpow_le_rpow_of_exponent_le (one_le_log_exp_one_add_norm ξ) (by linarith))

/-- Joint monotonicity of `sobolevWeight`: increasing in `s` and decreasing in `b`. -/
theorem sobolevWeight_mono {s₁ s₂ b₁ b₂ : ℝ} (hs : s₁ ≤ s₂) (hb : b₂ ≤ b₁) (ξ : Cn n) :
    sobolevWeight s₁ b₁ ξ ≤ sobolevWeight s₂ b₂ ξ :=
  (sobolevWeight_mono_s hs b₁ ξ).trans (sobolevWeight_anti_b s₂ hb ξ)

/-- Logarithmic absorption (paper, §1.3, l. 153): for any strict Sobolev gain `s < α` and any
`b₁, b₂ : ℝ`, there is a constant `C > 0` (independent of `n` and `ξ`) such that
`sobolevWeight s b₁ ξ ≤ C * sobolevWeight α b₂ ξ` for every `n` and `ξ : Cn n`. -/
theorem exists_sobolevWeight_le_of_lt {s α : ℝ} (hs : s < α) (b₁ b₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (ξ : Cn m), sobolevWeight s b₁ ξ ≤ C * sobolevWeight α b₂ ξ := by
  by_cases hb : b₂ ≤ b₁
  · exact ⟨1, zero_lt_one, fun ξ => by simpa using sobolevWeight_mono hs.le hb ξ⟩
  · push Not at hb
    set δ : ℝ := α - s
    have hδ : 0 < δ := sub_pos.mpr hs
    set β : ℝ := 2 * (b₂ - b₁)
    have hβ : 0 < β := by dsimp [β]; linarith
    set p : ℝ := 2 * δ / β
    have hp : 0 < p := div_pos (by linarith) hβ
    set C : ℝ := ((Real.exp 1 + 1) ^ p / p) ^ β
    have hC : 0 < C := Real.rpow_pos_of_pos
      (div_pos (Real.rpow_pos_of_pos (by positivity) p) hp) β
    refine ⟨C, hC, fun {m} ξ => ?_⟩
    have h_e_pos : 0 < Real.exp 1 + ‖ξ‖ := exp_one_add_norm_pos ξ
    have h_base_pos : 0 < 1 + ‖ξ‖ ^ 2 := one_add_norm_sq_pos ξ
    have h_log_pos : 0 < Real.log (Real.exp 1 + ‖ξ‖) := log_exp_one_add_norm_pos ξ
    have h_norm_le : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    have h_one_le_half : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (one_le_one_add_norm_sq ξ) (by positivity)
    have h_e_le : Real.exp 1 + ‖ξ‖ ≤ (Real.exp 1 + 1) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      calc Real.exp 1 + ‖ξ‖
          ≤ Real.exp 1 * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) + 1 * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
            gcongr
            · exact le_mul_of_one_le_right (Real.exp_pos 1).le h_one_le_half
            · simpa using h_norm_le
        _ = (Real.exp 1 + 1) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by ring
    have h_log_bound : Real.log (Real.exp 1 + ‖ξ‖) ≤
        ((Real.exp 1 + 1) ^ p / p) * (1 + ‖ξ‖ ^ 2) ^ (p / 2) := by
      have h_log_p : p * Real.log (Real.exp 1 + ‖ξ‖) ≤ (Real.exp 1 + ‖ξ‖) ^ p := by
        rw [← Real.log_rpow h_e_pos p]
        exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h_e_pos p)).trans (by linarith)
      have h_rpow_p : (Real.exp 1 + ‖ξ‖) ^ p ≤
          (Real.exp 1 + 1) ^ p * (1 + ‖ξ‖ ^ 2) ^ (p / 2) := by
        calc (Real.exp 1 + ‖ξ‖) ^ p
            ≤ ((Real.exp 1 + 1) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ p :=
              Real.rpow_le_rpow h_e_pos.le h_e_le hp.le
          _ = (Real.exp 1 + 1) ^ p * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ p :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (Real.exp 1 + 1) ^ p * (1 + ‖ξ‖ ^ 2) ^ (p / 2) := by
              rw [← Real.rpow_mul h_base_pos.le, one_div_mul_eq_div]
      have h1 : Real.log (Real.exp 1 + ‖ξ‖) ≤ (Real.exp 1 + ‖ξ‖) ^ p / p :=
        (le_div_iff₀ hp).mpr (by linarith)
      calc Real.log (Real.exp 1 + ‖ξ‖)
          ≤ (Real.exp 1 + ‖ξ‖) ^ p / p := h1
        _ ≤ ((Real.exp 1 + 1) ^ p * (1 + ‖ξ‖ ^ 2) ^ (p / 2)) / p :=
            div_le_div_of_nonneg_right h_rpow_p hp.le
        _ = ((Real.exp 1 + 1) ^ p / p) * (1 + ‖ξ‖ ^ 2) ^ (p / 2) := by ring
    have h_beta_bound : Real.log (Real.exp 1 + ‖ξ‖) ^ β ≤ C * (1 + ‖ξ‖ ^ 2) ^ δ := by
      calc Real.log (Real.exp 1 + ‖ξ‖) ^ β
          ≤ (((Real.exp 1 + 1) ^ p / p) * (1 + ‖ξ‖ ^ 2) ^ (p / 2)) ^ β :=
            Real.rpow_le_rpow h_log_pos.le h_log_bound hβ.le
        _ = C * ((1 + ‖ξ‖ ^ 2) ^ (p / 2)) ^ β :=
            Real.mul_rpow (div_nonneg (by positivity) hp.le) (by positivity)
        _ = C * (1 + ‖ξ‖ ^ 2) ^ δ := by
            rw [← Real.rpow_mul h_base_pos.le]
            have hpβ : p / 2 * β = δ := by
              dsimp [p]
              field_simp [hβ.ne']
            rw [hpβ]
    unfold sobolevWeight
    rw [div_le_iff₀ (Real.rpow_pos_of_pos h_log_pos (2 * b₁))]
    have h_log_split : Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b₂) =
        Real.log (Real.exp 1 + ‖ξ‖) ^ β * Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b₁) := by
      rw [← Real.rpow_add h_log_pos]
      congr 1
      dsimp [β]
      ring
    have h_base_split : (1 + ‖ξ‖ ^ 2) ^ α = (1 + ‖ξ‖ ^ 2) ^ δ * (1 + ‖ξ‖ ^ 2) ^ s := by
      rw [← Real.rpow_add h_base_pos]
      congr 1
      dsimp [δ]
      ring
    calc (1 + ‖ξ‖ ^ 2) ^ s
        = (1 + ‖ξ‖ ^ 2) ^ s * (Real.log (Real.exp 1 + ‖ξ‖) ^ β / Real.log (Real.exp 1 + ‖ξ‖) ^ β) := by
          rw [div_self (Real.rpow_pos_of_pos h_log_pos β).ne', mul_one]
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ s * ((C * (1 + ‖ξ‖ ^ 2) ^ δ) / Real.log (Real.exp 1 + ‖ξ‖) ^ β) := by
          gcongr
      _ = C * ((1 + ‖ξ‖ ^ 2) ^ α / Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b₂)) *
            Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b₁) := by
          rw [h_log_split, h_base_split]
          field_simp [(Real.rpow_pos_of_pos h_log_pos β).ne',
            (Real.rpow_pos_of_pos h_log_pos (2 * b₁)).ne']

/-- Explicit Fourier frequency-rescaling comparison for `sobolevWeight`: for `s ≥ 0` and `b ≥ 0`,
rescaling `ξ` by `2 * π` (relating Mathlib's `𝓕` to the paper's unitary Fourier transform with
phase `e^{-i⟨x,η⟩}`) satisfies
`(1 + log(2π))^{-2b} * sobolevWeight s b ξ ≤ sobolevWeight s b ((2π : ℂ) • ξ) ≤ (2π)^{2s} * sobolevWeight s b ξ`. -/
theorem sobolevWeight_fourier_scale_bounds {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (ξ : Cn n) :
    (1 + Real.log (2 * Real.pi)) ^ (-2 * b) * sobolevWeight s b ξ ≤
        sobolevWeight s b (((2 * Real.pi : ℝ) : ℂ) • ξ) ∧
      sobolevWeight s b (((2 * Real.pi : ℝ) : ℂ) • ξ) ≤
        (2 * Real.pi) ^ (2 * s) * sobolevWeight s b ξ := by
  have h2pi_gt_one : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm : ‖(((2 * Real.pi : ℝ) : ℂ) • ξ)‖ = 2 * Real.pi * ‖ξ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
  have h_num_lo : (1 + ‖ξ‖ ^ 2) ^ s ≤ (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s := by
    refine Real.rpow_le_rpow (by positivity) ?_ hs
    have : 1 * ‖ξ‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
      gcongr
      nlinarith
    linarith
  have h_num_hi : (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s ≤
      (2 * Real.pi) ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s := by
    have hsq : 1 + (2 * Real.pi * ‖ξ‖) ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2) := by
      have : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
      nlinarith
    calc (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s
        ≤ ((2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2)) ^ s := Real.rpow_le_rpow (by positivity) hsq hs
      _ = ((2 * Real.pi) ^ (2 : ℝ)) ^ s * (1 + ‖ξ‖ ^ 2) ^ s := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_two]
      _ = (2 * Real.pi) ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s := by
          rw [← Real.rpow_mul h2pi_pos.le]
  have h_log_lo : Real.log (Real.exp 1 + ‖ξ‖) ≤ Real.log (Real.exp 1 + 2 * Real.pi * ‖ξ‖) := by
    refine Real.log_le_log (exp_one_add_norm_pos ξ) ?_
    nlinarith [norm_nonneg ξ]
  have h_log_scaled_pos : 0 < Real.log (Real.exp 1 + 2 * Real.pi * ‖ξ‖) :=
    lt_of_lt_of_le (log_exp_one_add_norm_pos ξ) h_log_lo
  have h_log_hi : Real.log (Real.exp 1 + 2 * Real.pi * ‖ξ‖) ≤
      (1 + Real.log (2 * Real.pi)) * Real.log (Real.exp 1 + ‖ξ‖) := by
    have h_prod : Real.exp 1 + 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi * (Real.exp 1 + ‖ξ‖) := by
      nlinarith [Real.exp_pos 1, h2pi_gt_one]
    have h_l1 := one_le_log_exp_one_add_norm ξ
    have h_log2pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos h2pi_gt_one
    calc Real.log (Real.exp 1 + 2 * Real.pi * ‖ξ‖)
        ≤ Real.log (2 * Real.pi * (Real.exp 1 + ‖ξ‖)) :=
          Real.log_le_log (by positivity) h_prod
      _ = Real.log (2 * Real.pi) + Real.log (Real.exp 1 + ‖ξ‖) :=
          Real.log_mul h2pi_pos.ne' (exp_one_add_norm_pos ξ).ne'
      _ ≤ Real.log (2 * Real.pi) * Real.log (Real.exp 1 + ‖ξ‖) + Real.log (Real.exp 1 + ‖ξ‖) := by
          nlinarith
      _ = (1 + Real.log (2 * Real.pi)) * Real.log (Real.exp 1 + ‖ξ‖) := by ring
  have h_c_pos : 0 < 1 + Real.log (2 * Real.pi) := by
    linarith [Real.log_pos h2pi_gt_one]
  unfold sobolevWeight
  rw [hnorm]
  constructor
  · have h_den : Real.log (Real.exp 1 + 2 * Real.pi * ‖ξ‖) ^ (2 * b) ≤
        (1 + Real.log (2 * Real.pi)) ^ (2 * b) * Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b) := by
      calc Real.log (Real.exp 1 + 2 * Real.pi * ‖ξ‖) ^ (2 * b)
          ≤ ((1 + Real.log (2 * Real.pi)) * Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b) :=
            Real.rpow_le_rpow h_log_scaled_pos.le h_log_hi (by positivity)
        _ = (1 + Real.log (2 * Real.pi)) ^ (2 * b) * Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b) :=
            Real.mul_rpow h_c_pos.le (log_exp_one_add_norm_pos ξ).le
    calc (1 + Real.log (2 * Real.pi)) ^ (-2 * b) *
            ((1 + ‖ξ‖ ^ 2) ^ s / Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b))
        = (1 + ‖ξ‖ ^ 2) ^ s /
            ((1 + Real.log (2 * Real.pi)) ^ (2 * b) * Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b)) := by
          rw [neg_mul, Real.rpow_neg h_c_pos.le]
          ring
      _ ≤ (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s /
            Real.log (Real.exp 1 + 2 * Real.pi * ‖ξ‖) ^ (2 * b) := by
          exact div_le_div₀ (by positivity) h_num_lo
            (Real.rpow_pos_of_pos h_log_scaled_pos _) h_den
  · have h_den : Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b) ≤
        Real.log (Real.exp 1 + 2 * Real.pi * ‖ξ‖) ^ (2 * b) :=
      Real.rpow_le_rpow (log_exp_one_add_norm_pos ξ).le h_log_lo (by positivity)
    calc (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s /
            Real.log (Real.exp 1 + 2 * Real.pi * ‖ξ‖) ^ (2 * b)
        ≤ ((2 * Real.pi) ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s) /
            Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b) :=
          div_le_div₀ (by positivity) h_num_hi
            (Real.rpow_pos_of_pos (log_exp_one_add_norm_pos ξ) _) h_den
      _ = (2 * Real.pi) ^ (2 * s) *
            ((1 + ‖ξ‖ ^ 2) ^ s / Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b)) :=
          mul_div_assoc _ _ _

/-! ### `sobolevNormSqFn` and `sobolevNormSq`: Plancherel, monotonicity, vector-space properties -/

/-- Plancherel at `s = 0, b = 0` for functions: `sobolevNormSqFn 0 0 f = ENNReal.ofReal (‖f‖ ^ 2)`. -/
@[simp]
theorem sobolevNormSqFn_zero_zero (f : L2Fn n) :
    sobolevNormSqFn 0 0 f = ENNReal.ofReal (‖f‖ ^ 2) := by
  unfold sobolevNormSqFn
  simp_rw [sobolevWeight_zero_zero, ENNReal.ofReal_one, one_mul]
  rw [L2Fn.lintegral_enorm_sq (𝓕 f : L2Fn n), MeasureTheory.Lp.norm_fourier_eq]

@[simp]
theorem sobolevNormSqFn_zero_zero_toReal (f : L2Fn n) :
    (sobolevNormSqFn 0 0 f).toReal = ‖f‖ ^ 2 := by
  rw [sobolevNormSqFn_zero_zero, ENNReal.toReal_ofReal (sq_nonneg ‖f‖)]

theorem sobolevNormSqFn_zero_zero_lt_top (f : L2Fn n) :
    sobolevNormSqFn 0 0 f < ⊤ := by
  rw [sobolevNormSqFn_zero_zero]
  exact ENNReal.ofReal_lt_top

/-- Plancherel at `s = 0, b = 0` for forms: `sobolevNormSq 0 0 u = ENNReal.ofReal (‖u‖ ^ 2)`. -/
@[simp]
theorem sobolevNormSq_zero_zero {q : ℕ} (u : L2Form n q) :
    sobolevNormSq 0 0 u = ENNReal.ofReal (‖u‖ ^ 2) := by
  unfold sobolevNormSq
  simp_rw [sobolevNormSqFn_zero_zero]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← L2Form.norm_sq_eq_sum]

@[simp]
theorem sobolevNormSq_zero_zero_toReal {q : ℕ} (u : L2Form n q) :
    (sobolevNormSq 0 0 u).toReal = ‖u‖ ^ 2 := by
  rw [sobolevNormSq_zero_zero, ENNReal.toReal_ofReal (sq_nonneg ‖u‖)]

theorem sobolevNormSq_zero_zero_lt_top {q : ℕ} (u : L2Form n q) :
    sobolevNormSq 0 0 u < ⊤ := by
  rw [sobolevNormSq_zero_zero]
  exact ENNReal.ofReal_lt_top

/-- Monotonicity of `sobolevNormSqFn` in `(s, b)` (`s` increasing, `b` decreasing). -/
theorem sobolevNormSqFn_mono {s₁ s₂ b₁ b₂ : ℝ} (hs : s₁ ≤ s₂) (hb : b₂ ≤ b₁) (f : L2Fn n) :
    sobolevNormSqFn s₁ b₁ f ≤ sobolevNormSqFn s₂ b₂ f := by
  unfold sobolevNormSqFn
  refine lintegral_mono fun ξ => ?_
  gcongr
  exact sobolevWeight_mono hs hb ξ

/-- Monotonicity of `sobolevNormSqFn` in `s`. -/
theorem sobolevNormSqFn_mono_s {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (b : ℝ) (f : L2Fn n) :
    sobolevNormSqFn s₁ b f ≤ sobolevNormSqFn s₂ b f :=
  sobolevNormSqFn_mono hs le_rfl f

/-- Antotonicity of `sobolevNormSqFn` in `b`. -/
theorem sobolevNormSqFn_anti_b (s : ℝ) {b₁ b₂ : ℝ} (hb : b₂ ≤ b₁) (f : L2Fn n) :
    sobolevNormSqFn s b₁ f ≤ sobolevNormSqFn s b₂ f :=
  sobolevNormSqFn_mono le_rfl hb f

/-- Monotonicity of `sobolevNormSq` in `(s, b)` (`s` increasing, `b` decreasing). -/
theorem sobolevNormSq_mono {q : ℕ} {s₁ s₂ b₁ b₂ : ℝ} (hs : s₁ ≤ s₂) (hb : b₂ ≤ b₁)
    (u : L2Form n q) : sobolevNormSq s₁ b₁ u ≤ sobolevNormSq s₂ b₂ u :=
  Finset.sum_le_sum fun I _ => sobolevNormSqFn_mono hs hb (u.ofLp I)

/-- Monotonicity of `sobolevNormSq` in `s`. -/
theorem sobolevNormSq_mono_s {q : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (b : ℝ) (u : L2Form n q) :
    sobolevNormSq s₁ b u ≤ sobolevNormSq s₂ b u :=
  sobolevNormSq_mono hs le_rfl u

/-- Antotonicity of `sobolevNormSq` in `b`. -/
theorem sobolevNormSq_anti_b {q : ℕ} (s : ℝ) {b₁ b₂ : ℝ} (hb : b₂ ≤ b₁) (u : L2Form n q) :
    sobolevNormSq s b₁ u ≤ sobolevNormSq s b₂ u :=
  sobolevNormSq_mono le_rfl hb u

/-- For `s ≥ 0` and `b ≤ 0` (in particular `b = 0`), `‖f‖² ≤ sobolevNormSqFn s b f`. -/
theorem norm_sq_le_sobolevNormSqFn {s b : ℝ} (hs : 0 ≤ s) (hb : b ≤ 0) (f : L2Fn n) :
    ENNReal.ofReal (‖f‖ ^ 2) ≤ sobolevNormSqFn s b f := by
  rw [← sobolevNormSqFn_zero_zero f]
  exact sobolevNormSqFn_mono hs hb f

/-- For `s ≥ 0` and `b ≤ 0` (in particular `b = 0`), `‖u‖² ≤ sobolevNormSq s b u`. -/
theorem norm_sq_le_sobolevNormSq {q : ℕ} {s b : ℝ} (hs : 0 ≤ s) (hb : b ≤ 0) (u : L2Form n q) :
    ENNReal.ofReal (‖u‖ ^ 2) ≤ sobolevNormSq s b u := by
  rw [← sobolevNormSq_zero_zero u]
  exact sobolevNormSq_mono hs hb u

/-- Logarithmic absorption for `sobolevNormSqFn`: for `s < α` and any `b₁, b₂ : ℝ`, there is
`C > 0` such that `sobolevNormSqFn s b₁ f ≤ ENNReal.ofReal C * sobolevNormSqFn α b₂ f`. -/
theorem exists_sobolevNormSqFn_le_of_lt {s α : ℝ} (hs : s < α) (b₁ b₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (f : L2Fn m),
      sobolevNormSqFn s b₁ f ≤ ENNReal.ofReal C * sobolevNormSqFn α b₂ f := by
  rcases exists_sobolevWeight_le_of_lt hs b₁ b₂ with ⟨C, hC, hW⟩
  refine ⟨C, hC, fun {m} f => ?_⟩
  unfold sobolevNormSqFn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le]
  gcongr
  exact hW ξ

/-- Logarithmic absorption for `sobolevNormSq` (paper, §1.3, l. 153): for `s < α` and any
`b₁, b₂ : ℝ`, there is `C > 0` such that
`sobolevNormSq s b₁ u ≤ ENNReal.ofReal C * sobolevNormSq α b₂ u`. -/
theorem exists_sobolevNormSq_le_of_lt {s α : ℝ} (hs : s < α) (b₁ b₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m q : ℕ} (u : L2Form m q),
      sobolevNormSq s b₁ u ≤ ENNReal.ofReal C * sobolevNormSq α b₂ u := by
  rcases exists_sobolevNormSqFn_le_of_lt hs b₁ b₂ with ⟨C, hC, hf⟩
  refine ⟨C, hC, fun {m q} u => ?_⟩
  unfold sobolevNormSq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun I _ => hf (u.ofLp I)

@[simp]
theorem sobolevNormSqFn_zero (s b : ℝ) : sobolevNormSqFn s b (0 : L2Fn n) = 0 := by
  unfold sobolevNormSqFn
  have h0 : (𝓕 (0 : L2Fn n) : L2Fn n) = 0 := map_zero (Lp.fourierTransformₗᵢ (Cn n) ℂ)
  rw [h0]
  have h_zero_ae : (((0 : L2Fn n) : Cn n → ℂ)) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 _
  have hae : ∀ᵐ (ξ : Cn n),
      ENNReal.ofReal (sobolevWeight s b ξ) * ‖((0 : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 = 0 := by
    filter_upwards [h_zero_ae] with ξ hξ
    rw [hξ, Pi.zero_apply, enorm_zero, zero_pow two_ne_zero, mul_zero]
  exact lintegral_eq_zero_iff'
    (((measurable_sobolevWeight s b).ennreal_ofReal).aemeasurable.mul
      ((Lp.aestronglyMeasurable (0 : L2Fn n)).enorm.pow_const 2)) |>.mpr hae

@[simp]
theorem sobolevNormSq_zero {q : ℕ} (s b : ℝ) : sobolevNormSq s b (0 : L2Form n q) = 0 := by
  simp [sobolevNormSq, sobolevNormSqFn_zero]

theorem sobolevNormSqFn_smul (s b : ℝ) (c : ℂ) (f : L2Fn n) :
    sobolevNormSqFn s b (c • f) = ‖c‖ₑ ^ 2 * sobolevNormSqFn s b f := by
  unfold sobolevNormSqFn
  have hsmul : (𝓕 (c • f) : L2Fn n) = c • (𝓕 f : L2Fn n) :=
    (Lp.fourierTransformₗᵢ (Cn n) ℂ).map_smul c f
  rw [hsmul, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (𝓕 f : L2Fn n)] with ξ hξ
  simp only [hξ, Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow]
  ring

theorem sobolevNormSq_smul {q : ℕ} (s b : ℝ) (c : ℂ) (u : L2Form n q) :
    sobolevNormSq s b (c • u) = ‖c‖ₑ ^ 2 * sobolevNormSq s b u := by
  unfold sobolevNormSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => sobolevNormSqFn_smul s b c (u.ofLp I)

@[simp]
theorem sobolevNormSqFn_neg (s b : ℝ) (f : L2Fn n) :
    sobolevNormSqFn s b (-f) = sobolevNormSqFn s b f := by
  rw [← neg_one_smul ℂ f, sobolevNormSqFn_smul]
  simp

@[simp]
theorem sobolevNormSq_neg {q : ℕ} (s b : ℝ) (u : L2Form n q) :
    sobolevNormSq s b (-u) = sobolevNormSq s b u := by
  rw [← neg_one_smul ℂ u, sobolevNormSq_smul]
  simp

private lemma enorm_add_sq_le_two_mul (z w : ℂ) :
    ‖z + w‖ₑ ^ 2 ≤ 2 * (‖z‖ₑ ^ 2 + ‖w‖ₑ ^ 2) := by
  have h_real : ‖z + w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    have h1 : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
    have h2 : (‖z‖ + ‖w‖) ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have h_ofReal := ENNReal.ofReal_le_ofReal h_real
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ofReal_norm] at h_ofReal
  exact h_ofReal

theorem sobolevNormSqFn_add_le (s b : ℝ) (f g : L2Fn n) :
    sobolevNormSqFn s b (f + g) ≤ 2 * (sobolevNormSqFn s b f + sobolevNormSqFn s b g) := by
  unfold sobolevNormSqFn
  have hadd : (𝓕 (f + g) : L2Fn n) = (𝓕 f : L2Fn n) + (𝓕 g : L2Fn n) :=
    (Lp.fourierTransformₗᵢ (Cn n) ℂ).map_add f g
  have h_meas_f : AEMeasurable
      (fun ξ : Cn n => ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) :=
    (measurable_sobolevWeight s b).ennreal_ofReal.aemeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 f : L2Fn n)).enorm.pow_const 2)
  have h_meas_g : AEMeasurable
      (fun ξ : Cn n => ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) :=
    (measurable_sobolevWeight s b).ennreal_ofReal.aemeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 g : L2Fn n)).enorm.pow_const 2)
  have h_pointwise : ∀ᵐ (ξ : Cn n),
      ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 (f + g) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 ≤
        2 * (ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
          ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) := by
    rw [hadd]
    filter_upwards [Lp.coeFn_add (𝓕 f : L2Fn n) (𝓕 g : L2Fn n)] with ξ hξ
    simp only [hξ, Pi.add_apply]
    calc ENNReal.ofReal (sobolevWeight s b ξ) *
            ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ + ((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
        ≤ ENNReal.ofReal (sobolevWeight s b ξ) *
            (2 * (‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 + ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2)) :=
          mul_le_mul_of_nonneg_left (enorm_add_sq_le_two_mul _ _) zero_le
      _ = 2 * (ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
            ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) := by ring
  calc ∫⁻ ξ, ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 (f + g) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ, 2 * (ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
          ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) :=
        lintegral_mono_ae h_pointwise
    _ = 2 * ∫⁻ ξ, (ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
          ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) :=
        lintegral_const_mul'' 2 (h_meas_f.add h_meas_g)
    _ = 2 * ((∫⁻ ξ, ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) +
          ∫⁻ ξ, ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) := by
        rw [lintegral_add_left' h_meas_f]

theorem sobolevNormSq_add_le {q : ℕ} (s b : ℝ) (u v : L2Form n q) :
    sobolevNormSq s b (u + v) ≤ 2 * (sobolevNormSq s b u + sobolevNormSq s b v) := by
  unfold sobolevNormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun I _ => sobolevNormSqFn_add_le s b (u.ofLp I) (v.ofLp I)

/-! ### `restrSobolevNormSq`: restriction Sobolev norm -/

/-- Any ambient form `U` agreeing with `u` a.e. on `D` bounds `restrSobolevNormSq D s u` above. -/
theorem restrSobolevNormSq_le_of_ae_eq {D : Set (Cn n)} {q : ℕ} (s : ℝ)
    {u U : L2Form n q}
    (hU : ∀ I, ((U.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D]
      ((u.ofLp I : L2Fn n) : Cn n → ℂ)) :
    restrSobolevNormSq D s u ≤ sobolevNormSq s 0 U :=
  iInf₂_le U hU

/-- The restriction Sobolev norm is at most the full Sobolev norm (`U = u`). -/
theorem restrSobolevNormSq_le_sobolevNormSq (D : Set (Cn n)) {q : ℕ} (s : ℝ) (u : L2Form n q) :
    restrSobolevNormSq D s u ≤ sobolevNormSq s 0 u :=
  restrSobolevNormSq_le_of_ae_eq s (fun _ => Filter.EventuallyEq.rfl)

/-- Combined logarithmic absorption + restriction bound (paper, §1.3, l. 153): for any `s < α` and
`b : ℝ`, there is `C > 0` such that
`restrSobolevNormSq D s u ≤ ENNReal.ofReal C * sobolevNormSq α b u`. -/
theorem exists_restrSobolevNormSq_le_sobolevNormSq_of_lt {s α : ℝ} (hs : s < α) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m q : ℕ} (D : Set (Cn m)) (u : L2Form m q),
      restrSobolevNormSq D s u ≤ ENNReal.ofReal C * sobolevNormSq α b u := by
  rcases exists_sobolevNormSq_le_of_lt hs 0 b with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun D u => (restrSobolevNormSq_le_sobolevNormSq D s u).trans (hbound u)⟩

/-- `restrSobolevNormSq D s u` is monotone in `s`. -/
theorem restrSobolevNormSq_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (D : Set (Cn n)) {q : ℕ}
    (u : L2Form n q) : restrSobolevNormSq D s₁ u ≤ restrSobolevNormSq D s₂ u :=
  iInf₂_mono fun U _ => sobolevNormSq_mono_s hs 0 U

/-- `restrSobolevNormSq D s u` is monotone with respect to inclusion of domains (`D₁ ⊆ D₂`). -/
theorem restrSobolevNormSq_mono_set {D₁ D₂ : Set (Cn n)} (h : D₁ ⊆ D₂) {q : ℕ} (s : ℝ)
    (u : L2Form n q) : restrSobolevNormSq D₁ s u ≤ restrSobolevNormSq D₂ s u := by
  refine le_iInf₂ fun U hU => restrSobolevNormSq_le_of_ae_eq s fun I => ?_
  exact ae_restrict_of_ae_restrict_of_subset h (hU I)

/-- `restrSobolevNormSq D s u` depends on `u` only through its a.e. values on `D`. -/
theorem restrSobolevNormSq_congr_ae {D : Set (Cn n)} {q : ℕ} (s : ℝ) {u v : L2Form n q}
    (huv : ∀ I, ((u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D]
      ((v.ofLp I : L2Fn n) : Cn n → ℂ)) :
    restrSobolevNormSq D s u = restrSobolevNormSq D s v := by
  apply le_antisymm
  · exact le_iInf₂ fun U hU => restrSobolevNormSq_le_of_ae_eq s fun I => (hU I).trans (huv I).symm
  · exact le_iInf₂ fun U hU => restrSobolevNormSq_le_of_ae_eq s fun I => (hU I).trans (huv I)

/-- On `Set.univ`, `restrSobolevNormSq Set.univ s u = sobolevNormSq s 0 u`. -/
@[simp]
theorem restrSobolevNormSq_univ {q : ℕ} (s : ℝ) (u : L2Form n q) :
    restrSobolevNormSq Set.univ s u = sobolevNormSq s 0 u := by
  apply le_antisymm (restrSobolevNormSq_le_sobolevNormSq Set.univ s u)
  refine le_iInf₂ fun U hU => ?_
  have h_eq : U = u := by
    apply WithLp.ofLp_injective 2
    funext I
    rw [Lp.ext_iff]
    simpa using hU I
  rw [h_eq]

/-- On `∅`, `restrSobolevNormSq ∅ s u = 0` (`U = 0` agrees vacuously with `u` on `∅`). -/
@[simp]
theorem restrSobolevNormSq_empty {q : ℕ} (s : ℝ) (u : L2Form n q) :
    restrSobolevNormSq (∅ : Set (Cn n)) s u = 0 := by
  rw [← nonpos_iff_eq_zero, ← sobolevNormSq_zero s 0]
  refine restrSobolevNormSq_le_of_ae_eq s fun _ => ?_
  simp only [Measure.restrict_empty, ae_zero, Filter.EventuallyEq, Filter.eventually_bot]

@[simp]
theorem restrSobolevNormSq_zero (D : Set (Cn n)) {q : ℕ} (s : ℝ) :
    restrSobolevNormSq D s (0 : L2Form n q) = 0 := by
  rw [← nonpos_iff_eq_zero, ← sobolevNormSq_zero s 0]
  exact restrSobolevNormSq_le_sobolevNormSq D s 0

private lemma restrSobolevNormSq_smul_le (D : Set (Cn n)) {q : ℕ} (s : ℝ) (c : ℂ)
    (u : L2Form n q) :
    restrSobolevNormSq D s (c • u) ≤ ‖c‖ₑ ^ 2 * restrSobolevNormSq D s u := by
  by_cases hc : c = 0
  · subst hc
    simp
  · set a : ℝ≥0∞ := ‖c‖ₑ ^ 2
    have ha0 : a ≠ 0 := pow_ne_zero 2 (enorm_ne_zero.mpr hc)
    have hat : a ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
    have h_inv : a⁻¹ * restrSobolevNormSq D s (c • u) ≤ restrSobolevNormSq D s u := by
      refine le_iInf₂ fun U hU => ?_
      have hcU : ∀ I, (((c • U).ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D]
          (((c • u).ofLp I : L2Fn n) : Cn n → ℂ) := by
        intro I
        change (((c • U.ofLp I : L2Fn n) : Cn n → ℂ)) =ᵐ[volume.restrict D]
          (((c • u.ofLp I : L2Fn n) : Cn n → ℂ))
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (U.ofLp I)),
            ae_restrict_of_ae (Lp.coeFn_smul c (u.ofLp I)), hU I] with x hxU hxu hx
        rw [hxU, hxu, Pi.smul_apply, Pi.smul_apply, hx]
      calc a⁻¹ * restrSobolevNormSq D s (c • u)
          ≤ a⁻¹ * sobolevNormSq s 0 (c • U) := by
            gcongr
            exact restrSobolevNormSq_le_of_ae_eq s hcU
        _ = (a⁻¹ * a) * sobolevNormSq s 0 U := by
            rw [sobolevNormSq_smul, mul_assoc]
        _ = sobolevNormSq s 0 U := by
            rw [ENNReal.inv_mul_cancel ha0 hat, one_mul]
    calc restrSobolevNormSq D s (c • u)
        = (a * a⁻¹) * restrSobolevNormSq D s (c • u) := by
          rw [ENNReal.mul_inv_cancel ha0 hat, one_mul]
      _ = a * (a⁻¹ * restrSobolevNormSq D s (c • u)) := mul_assoc _ _ _
      _ ≤ a * restrSobolevNormSq D s u := by gcongr

theorem restrSobolevNormSq_smul (D : Set (Cn n)) {q : ℕ} (s : ℝ) (c : ℂ) (u : L2Form n q) :
    restrSobolevNormSq D s (c • u) = ‖c‖ₑ ^ 2 * restrSobolevNormSq D s u := by
  by_cases hc : c = 0
  · subst hc
    simp
  · apply le_antisymm (restrSobolevNormSq_smul_le D s c u)
    have h_rev := restrSobolevNormSq_smul_le D s c⁻¹ (c • u)
    rw [inv_smul_smul₀ hc] at h_rev
    have h_prod : ‖c‖ₑ ^ 2 * ‖c⁻¹‖ₑ ^ 2 = 1 := by
      rw [← mul_pow, ← enorm_mul, mul_inv_cancel₀ hc, enorm_one, one_pow]
    calc ‖c‖ₑ ^ 2 * restrSobolevNormSq D s u
        ≤ ‖c‖ₑ ^ 2 * (‖c⁻¹‖ₑ ^ 2 * restrSobolevNormSq D s (c • u)) := by gcongr
      _ = (‖c‖ₑ ^ 2 * ‖c⁻¹‖ₑ ^ 2) * restrSobolevNormSq D s (c • u) := (mul_assoc _ _ _).symm
      _ = restrSobolevNormSq D s (c • u) := by rw [h_prod, one_mul]

@[simp]
theorem restrSobolevNormSq_neg (D : Set (Cn n)) {q : ℕ} (s : ℝ) (u : L2Form n q) :
    restrSobolevNormSq D s (-u) = restrSobolevNormSq D s u := by
  rw [← neg_one_smul ℂ u, restrSobolevNormSq_smul]
  simp

theorem restrSobolevNormSq_add_le (D : Set (Cn n)) {q : ℕ} (s : ℝ) (u v : L2Form n q) :
    restrSobolevNormSq D s (u + v) ≤ 2 * (restrSobolevNormSq D s u + restrSobolevNormSq D s v) := by
  by_cases htop : restrSobolevNormSq D s u = ⊤ ∨ restrSobolevNormSq D s v = ⊤
  · rcases htop with hu | hv
    · simp [hu]
    · simp [hv]
  · push Not at htop
    rcases htop with ⟨hu_ne, hv_ne⟩
    have h_rhs_ne : 2 * (restrSobolevNormSq D s u + restrSobolevNormSq D s v) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr ⟨hu_ne, hv_ne⟩)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 4
    have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top
    have hu_lt : restrSobolevNormSq D s u < restrSobolevNormSq D s u + δ :=
      ENNReal.lt_add_right hu_ne hδ_pos.ne'
    have hv_lt : restrSobolevNormSq D s v < restrSobolevNormSq D s v + δ :=
      ENNReal.lt_add_right hv_ne hδ_pos.ne'
    rcases iInf_lt_iff.mp hu_lt with ⟨U, hU_lt⟩
    rcases iInf_lt_iff.mp hU_lt with ⟨hU, hU_bound⟩
    rcases iInf_lt_iff.mp hv_lt with ⟨V, hV_lt⟩
    rcases iInf_lt_iff.mp hV_lt with ⟨hV, hV_bound⟩
    have hUV : ∀ I, (((U + V).ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D]
        (((u + v).ofLp I : L2Fn n) : Cn n → ℂ) := by
      intro I
      change (((U.ofLp I + V.ofLp I : L2Fn n) : Cn n → ℂ)) =ᵐ[volume.restrict D]
        (((u.ofLp I + v.ofLp I : L2Fn n) : Cn n → ℂ))
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (U.ofLp I) (V.ofLp I)),
          ae_restrict_of_ae (Lp.coeFn_add (u.ofLp I) (v.ofLp I)), hU I, hV I]
        with x hUVx huvx hxU hxV
      rw [hUVx, huvx, Pi.add_apply, Pi.add_apply, hxU, hxV]
    have h4δ : 4 * δ = (ε : ℝ≥0∞) := by
      dsimp [δ]
      exact ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top
    calc restrSobolevNormSq D s (u + v)
        ≤ sobolevNormSq s 0 (U + V) := restrSobolevNormSq_le_of_ae_eq s hUV
      _ ≤ 2 * (sobolevNormSq s 0 U + sobolevNormSq s 0 V) := sobolevNormSq_add_le s 0 U V
      _ ≤ 2 * ((restrSobolevNormSq D s u + δ) + (restrSobolevNormSq D s v + δ)) := by
          gcongr
      _ = 2 * (restrSobolevNormSq D s u + restrSobolevNormSq D s v) + 4 * δ := by ring
      _ = 2 * (restrSobolevNormSq D s u + restrSobolevNormSq D s v) + (ε : ℝ≥0∞) := by
          rw [h4δ]

/-- The form-level quotient norm `restrSobolevNormSq D s u` equals the coefficientwise sum of
function-level quotient norms (paper, §1.1, l. 98). -/
theorem restrSobolevNormSq_eq_sum (D : Set (Cn n)) {q : ℕ} (s : ℝ) (u : L2Form n q) :
    restrSobolevNormSq D s u =
      ∑ I : MultiIdx n q,
        ⨅ (V : L2Fn n)
          (_ : (V : Cn n → ℂ) =ᵐ[volume.restrict D] ((u.ofLp I : L2Fn n) : Cn n → ℂ)),
          sobolevNormSqFn s 0 V := by
  set a : MultiIdx n q → ℝ≥0∞ := fun I =>
    ⨅ (V : L2Fn n)
      (_ : (V : Cn n → ℂ) =ᵐ[volume.restrict D] ((u.ofLp I : L2Fn n) : Cn n → ℂ)),
      sobolevNormSqFn s 0 V
  apply le_antisymm
  · by_cases hex : ∃ I : MultiIdx n q, a I = ⊤
    · rcases hex with ⟨I, hI⟩
      have h_top : (∑ J : MultiIdx n q, a J) = ⊤ :=
        ENNReal.sum_eq_top.mpr ⟨I, Finset.mem_univ I, hI⟩
      rw [h_top]
      exact le_top
    · push Not at hex
      by_cases hne : Nonempty (MultiIdx n q)
      · have hcard_pos : 0 < Fintype.card (MultiIdx n q) := Fintype.card_pos_iff.mpr hne
        have hk_ne_zero : ((Fintype.card (MultiIdx n q) : ℕ) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr hcard_pos.ne'
        have hk_ne_top : ((Fintype.card (MultiIdx n q) : ℕ) : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.natCast_ne_top _
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / (Fintype.card (MultiIdx n q) : ℝ≥0∞)
        have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hk_ne_top
        have h_exists : ∀ I : MultiIdx n q, ∃ V : L2Fn n,
            ((V : Cn n → ℂ) =ᵐ[volume.restrict D] ((u.ofLp I : L2Fn n) : Cn n → ℂ)) ∧
              sobolevNormSqFn s 0 V < a I + δ := by
          intro I
          have hlt : a I < a I + δ := ENNReal.lt_add_right (hex I) hδ_pos.ne'
          rcases iInf_lt_iff.mp hlt with ⟨V, hV⟩
          rcases iInf_lt_iff.mp hV with ⟨hV_ae, hV_lt⟩
          exact ⟨V, hV_ae, hV_lt⟩
        choose V hV_ae hV_lt using h_exists
        let U : L2Form n q := WithLp.toLp 2 V
        calc restrSobolevNormSq D s u
            ≤ sobolevNormSq s 0 U := restrSobolevNormSq_le_of_ae_eq s hV_ae
          _ = ∑ I : MultiIdx n q, sobolevNormSqFn s 0 (V I) := rfl
          _ ≤ ∑ I : MultiIdx n q, (a I + δ) := Finset.sum_le_sum fun I _ => (hV_lt I).le
          _ = (∑ I : MultiIdx n q, a I) + (Fintype.card (MultiIdx n q) : ℝ≥0∞) * δ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (∑ I : MultiIdx n q, a I) + (ε : ℝ≥0∞) := by
                rw [ENNReal.mul_div_cancel hk_ne_zero hk_ne_top]
      · have : IsEmpty (MultiIdx n q) := not_nonempty_iff.mp hne
        calc restrSobolevNormSq D s u
            ≤ sobolevNormSq s 0 u := restrSobolevNormSq_le_sobolevNormSq D s u
          _ = 0 := by simp [sobolevNormSq]
          _ ≤ ∑ I : MultiIdx n q, a I := zero_le
  · exact le_iInf₂ fun U hU => Finset.sum_le_sum fun I _ => iInf₂_le (U.ofLp I) (hU I)

/-- At `s = 0` on a measurable set `D`, the restriction norm `restrSobolevNormSq D 0 u` equals the
`L²(D)` squared norm `∑ I, ∫⁻ x in D, ‖u_I x‖ₑ ^ 2`. -/
theorem restrSobolevNormSq_zero_order {D : Set (Cn n)} (hD : MeasurableSet D) {q : ℕ}
    (u : L2Form n q) :
    restrSobolevNormSq D 0 u =
      ∑ I : MultiIdx n q, ∫⁻ x in D, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
  apply le_antisymm
  · let hm : ∀ I : MultiIdx n q,
        MemLp (D.indicator ((u.ofLp I : L2Fn n) : Cn n → ℂ)) 2 volume :=
      fun I => (Lp.memLp (u.ofLp I)).indicator hD
    let U : L2Form n q := WithLp.toLp 2 (fun I => (hm I).toLp _)
    have hU_ae : ∀ I : MultiIdx n q,
        ((U.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D]
          ((u.ofLp I : L2Fn n) : Cn n → ℂ) := by
      intro I
      filter_upwards [ae_restrict_of_ae (hm I).coeFn_toLp, ae_restrict_mem hD] with x hx hxD
      rw [hx, Set.indicator_of_mem hxD]
    calc restrSobolevNormSq D 0 u
        ≤ sobolevNormSq 0 0 U := restrSobolevNormSq_le_of_ae_eq 0 hU_ae
      _ = ∑ I : MultiIdx n q, sobolevNormSqFn 0 0 (U.ofLp I) := rfl
      _ = ∑ I : MultiIdx n q, ∫⁻ x in D, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [sobolevNormSqFn_zero_zero, ← L2Fn.lintegral_enorm_sq]
          have h_ind : ∀ᵐ (x : Cn n),
              ‖((U.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 =
                D.indicator (fun y => ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) y‖ₑ ^ 2) x := by
            filter_upwards [(hm I).coeFn_toLp] with x hx
            rw [hx]
            by_cases hxD : x ∈ D <;> simp [hxD]
          rw [lintegral_congr_ae h_ind, lintegral_indicator hD]
  · refine le_iInf₂ fun U hU => ?_
    rw [sobolevNormSq_zero_zero, L2Form.ofReal_norm_sq_eq_sum_lintegral]
    refine Finset.sum_le_sum fun I _ => ?_
    have h_eq : (∫⁻ x in D, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
        ∫⁻ x in D, ‖((U.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hU I] with x hx
      rw [hx]
    rw [h_eq]
    exact setLIntegral_le_lintegral D _

/-- For measurable `D` and `SupportedIn D u`, `restrSobolevNormSq D 0 u = ENNReal.ofReal (‖u‖ ^ 2)`. -/
theorem SupportedIn.restrSobolevNormSq_zero_order {D : Set (Cn n)} (hD : MeasurableSet D)
    {q : ℕ} {u : L2Form n q} (hu : SupportedIn D u) :
    restrSobolevNormSq D 0 u = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [CConvexGromov.restrSobolevNormSq_zero_order hD u, L2Form.ofReal_norm_sq_eq_sum_lintegral]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h_compl : (∫⁻ x in Dᶜ, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) = 0 := by
    have hae : (fun x : Cn n => ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =ᵐ[volume.restrict Dᶜ] 0 := by
      filter_upwards [hu I] with x hx
      simp [hx]
    rw [lintegral_congr_ae hae]
    simp
  have h_split := lintegral_add_compl (μ := volume (α := Cn n))
    (fun x => ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) hD
  rw [h_compl, add_zero] at h_split
  exact h_split

/-- For measurable `D`, `SupportedIn D u`, and `s ≥ 0`, `ENNReal.ofReal (‖u‖ ^ 2) ≤ restrSobolevNormSq D s u`. -/
theorem SupportedIn.norm_sq_le_restrSobolevNormSq {D : Set (Cn n)} (hD : MeasurableSet D)
    {q : ℕ} {s : ℝ} (hs : 0 ≤ s) {u : L2Form n q} (hu : SupportedIn D u) :
    ENNReal.ofReal (‖u‖ ^ 2) ≤ restrSobolevNormSq D s u := by
  rw [← hu.restrSobolevNormSq_zero_order hD]
  exact restrSobolevNormSq_mono hs D u

/-! ### Gagliardo and logarithmic Gagliardo seminorms -/

/-- General Tonelli swap for translation-difference integrals of `L²` functions with any measurable
nonnegative radial/translation kernel `w`. -/
private lemma diff_lintegral_swap (f : L2Fn n) {w : Cn n → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y : Cn n, ∫⁻ x : Cn n,
      ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) =
    ∫⁻ x : Cn n, ∫⁻ y : Cn n,
      ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y := by
  let g : Cn n → ℂ := ((f : L2Fn n) : Cn n → ℂ)
  let gₘ : Cn n → ℂ := (Lp.aestronglyMeasurable f).mk g
  have hg_ae : g =ᵐ[volume] gₘ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_meas : Measurable gₘ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have h_lhs : (∫⁻ y : Cn n, ∫⁻ x : Cn n, ‖g (x + y) - g x‖ₑ ^ 2 * w y) =
      ∫⁻ y : Cn n, ∫⁻ x : Cn n, ‖gₘ (x + y) - gₘ x‖ₑ ^ 2 * w y := by
    refine lintegral_congr fun y => lintegral_congr_ae ?_
    have h_shift : (fun x : Cn n => g (x + y)) =ᵐ[volume] (fun x : Cn n => gₘ (x + y)) :=
      (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp hg_ae
    filter_upwards [h_shift, hg_ae] with x hxy hx
    rw [hxy, hx]
  have h_rhs : (∫⁻ x : Cn n, ∫⁻ y : Cn n, ‖g (x + y) - g x‖ₑ ^ 2 * w y) =
      ∫⁻ x : Cn n, ∫⁻ y : Cn n, ‖gₘ (x + y) - gₘ x‖ₑ ^ 2 * w y := by
    refine lintegral_congr_ae ?_
    filter_upwards [hg_ae] with x hx
    refine lintegral_congr_ae ?_
    have h_shift : (fun y : Cn n => g (x + y)) =ᵐ[volume] (fun y : Cn n => gₘ (x + y)) :=
      (measurePreserving_add_left volume x).quasiMeasurePreserving.ae_eq_comp hg_ae
    filter_upwards [h_shift] with y hxy
    rw [hxy, hx]
  have h_prod_meas : Measurable
      (Function.uncurry fun y x : Cn n => ‖gₘ (x + y) - gₘ x‖ₑ ^ 2 * w y) := by
    have h_diff : Measurable (fun p : Cn n × Cn n => gₘ (p.2 + p.1) - gₘ p.2) :=
      (hg_meas.comp (measurable_snd.add measurable_fst)).sub (hg_meas.comp measurable_snd)
    exact (h_diff.enorm.pow_const 2).mul (hw.comp measurable_fst)
  change (∫⁻ y : Cn n, ∫⁻ x : Cn n, ‖g (x + y) - g x‖ₑ ^ 2 * w y) =
    ∫⁻ x : Cn n, ∫⁻ y : Cn n, ‖g (x + y) - g x‖ₑ ^ 2 * w y
  rw [h_lhs, h_rhs, lintegral_lintegral_swap h_prod_meas.aemeasurable]

/-- Tonelli swap for `gagliardoSeminormSqFn`: `∫⁻ h, ∫⁻ x` equals `∫⁻ x, ∫⁻ h`. -/
theorem gagliardoSeminormSqFn_eq_swap (s : ℝ) (f : L2Fn n) :
    gagliardoSeminormSqFn s f =
      ∫⁻ x : Cn n, ∫⁻ h : Cn n,
        ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
  diff_lintegral_swap f ((measurable_norm.pow_const _).ennreal_ofReal)

@[simp]
theorem gagliardoSeminormSqFn_zero (s : ℝ) : gagliardoSeminormSqFn s (0 : L2Fn n) = 0 := by
  unfold gagliardoSeminormSqFn
  have h0 : (((0 : L2Fn n) : Cn n → ℂ)) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 _
  have h_inner : ∀ h : Cn n,
      (∫⁻ x : Cn n,
        ‖((0 : L2Fn n) : Cn n → ℂ) (x + h) - ((0 : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) = 0 := by
    intro h
    have h_shift : (fun x : Cn n => ((0 : L2Fn n) : Cn n → ℂ) (x + h)) =ᵐ[volume] 0 :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp h0
    have hae : (fun x : Cn n =>
        ‖((0 : L2Fn n) : Cn n → ℂ) (x + h) - ((0 : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) =ᵐ[volume] 0 := by
      filter_upwards [h_shift, h0] with x hx1 hx0
      rw [hx1, hx0]
      simp
    rw [lintegral_congr_ae hae]
    simp
  simp_rw [h_inner, lintegral_zero]

@[simp]
theorem gagliardoSeminormSq_zero {q : ℕ} (s : ℝ) :
    gagliardoSeminormSq s (0 : L2Form n q) = 0 := by
  simp [gagliardoSeminormSq, gagliardoSeminormSqFn_zero]

theorem gagliardoSeminormSqFn_smul (s : ℝ) (c : ℂ) (f : L2Fn n) :
    gagliardoSeminormSqFn s (c • f) = ‖c‖ₑ ^ 2 * gagliardoSeminormSqFn s f := by
  unfold gagliardoSeminormSqFn
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_congr fun h => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_congr_ae ?_
  have hsmul := Lp.coeFn_smul c f
  have h_shift : (fun x : Cn n => ((c • f : L2Fn n) : Cn n → ℂ) (x + h)) =ᵐ[volume]
      (fun x : Cn n => c * ((f : L2Fn n) : Cn n → ℂ) (x + h)) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hsmul
  filter_upwards [h_shift, hsmul] with x hx1 hx0
  rw [hx1, hx0, Pi.smul_apply, smul_eq_mul, ← mul_sub, enorm_mul, mul_pow, mul_assoc]

theorem gagliardoSeminormSq_smul {q : ℕ} (s : ℝ) (c : ℂ) (u : L2Form n q) :
    gagliardoSeminormSq s (c • u) = ‖c‖ₑ ^ 2 * gagliardoSeminormSq s u := by
  unfold gagliardoSeminormSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => gagliardoSeminormSqFn_smul s c (u.ofLp I)

/-- `ell r > 1` on `0 < r < 1`. -/
lemma one_lt_ell_of_pos_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 1 < ell r := by
  unfold ell
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (Real.exp 1 / r) := by
      refine Real.log_lt_log (Real.exp_pos 1) ?_
      exact lt_div_iff₀ hr0 |>.mpr (by nlinarith [Real.exp_pos 1])

/-- `logGagliardoKernel n s b y` is nonnegative everywhere for all `n, s, b, y`. -/
theorem logGagliardoKernel_nonneg (n : ℕ) (s b : ℝ) (y : Cn n) :
    0 ≤ logGagliardoKernel n s b y := by
  unfold logGagliardoKernel
  split_ifs with hy
  · exact mul_nonneg (Real.rpow_pos_of_pos hy.1 _).le
      (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_ell_of_pos_of_lt_one hy.1 hy.2)) _).le
  · exact le_rfl

@[simp]
theorem logGagliardoKernel_zero (n : ℕ) (s b : ℝ) :
    logGagliardoKernel n s b (0 : Cn n) = 0 := by
  simp [logGagliardoKernel]

theorem logGagliardoKernel_of_one_le_norm {y : Cn n} (hy : 1 ≤ ‖y‖) (s b : ℝ) :
    logGagliardoKernel n s b y = 0 := by
  unfold logGagliardoKernel
  split_ifs with h
  · linarith [h.2]
  · rfl

@[fun_prop]
theorem measurable_logGagliardoKernel (n : ℕ) (s b : ℝ) :
    Measurable (logGagliardoKernel n s b) := by
  unfold logGagliardoKernel ell
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)) ?_ measurable_const
  exact (measurable_norm.pow_const _).mul
    (((measurable_const.div measurable_norm).log).pow_const _)

/-- `logGagliardoKernel n s b y` is antitone in `b` (since `ell ‖y‖ > 1` on `0 < ‖y‖ < 1`). -/
theorem logGagliardoKernel_anti_b (n : ℕ) (s : ℝ) {b₁ b₂ : ℝ} (hb : b₂ ≤ b₁) (y : Cn n) :
    logGagliardoKernel n s b₁ y ≤ logGagliardoKernel n s b₂ y := by
  unfold logGagliardoKernel
  split_ifs with hy
  · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hy.1 _).le
    exact Real.rpow_le_rpow_of_exponent_le (one_lt_ell_of_pos_of_lt_one hy.1 hy.2).le (by linarith)
  · exact le_rfl

/-- At `b = 0`, `logGagliardoKernel` is bounded above by the full Gagliardo kernel. -/
theorem logGagliardoKernel_zero_b_le (n : ℕ) (s : ℝ) (y : Cn n) :
    logGagliardoKernel n s 0 y ≤ ‖y‖ ^ (-(2 * (n : ℝ) + 2 * s)) := by
  unfold logGagliardoKernel
  split_ifs with hy
  · simp
  · exact Real.rpow_nonneg (norm_nonneg y) _

/-- Tonelli swap for `logGagliardoSeminormSqFn`: `∫⁻ y, ∫⁻ x` equals the paper's `∫⁻ x, ∫⁻ y`
(paper, §10, eq. `(10.1)`). -/
theorem logGagliardoSeminormSqFn_eq_swap (s b : ℝ) (f : L2Fn n) :
    logGagliardoSeminormSqFn s b f =
      ∫⁻ x : Cn n, ∫⁻ y : Cn n,
        ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (logGagliardoKernel n s b y) :=
  diff_lintegral_swap f (measurable_logGagliardoKernel n s b).ennreal_ofReal

/-- `logGagliardoSeminormSqFn` is antitone in `b`. -/
theorem logGagliardoSeminormSqFn_anti_b (s : ℝ) {b₁ b₂ : ℝ} (hb : b₂ ≤ b₁) (f : L2Fn n) :
    logGagliardoSeminormSqFn s b₁ f ≤ logGagliardoSeminormSqFn s b₂ f := by
  unfold logGagliardoSeminormSqFn
  refine lintegral_mono fun y => lintegral_mono fun x => ?_
  gcongr
  exact logGagliardoKernel_anti_b n s hb y

/-- `logGagliardoSeminormSq` is antitone in `b`. -/
theorem logGagliardoSeminormSq_anti_b {q : ℕ} (s : ℝ) {b₁ b₂ : ℝ} (hb : b₂ ≤ b₁)
    (u : L2Form n q) :
    logGagliardoSeminormSq s b₁ u ≤ logGagliardoSeminormSq s b₂ u :=
  Finset.sum_le_sum fun I _ => logGagliardoSeminormSqFn_anti_b s hb (u.ofLp I)

/-- At `b = 0` (and hence for any `b ≥ 0`), `logGagliardoSeminormSqFn` is bounded above by
`gagliardoSeminormSqFn`. -/
theorem logGagliardoSeminormSqFn_le_gagliardo (s : ℝ) {b : ℝ} (hb : 0 ≤ b) (f : L2Fn n) :
    logGagliardoSeminormSqFn s b f ≤ gagliardoSeminormSqFn s f := by
  refine (logGagliardoSeminormSqFn_anti_b s hb f).trans ?_
  unfold logGagliardoSeminormSqFn gagliardoSeminormSqFn
  refine lintegral_mono fun y => lintegral_mono fun x => ?_
  gcongr
  exact logGagliardoKernel_zero_b_le n s y

theorem logGagliardoSeminormSq_le_gagliardo {q : ℕ} (s : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (u : L2Form n q) :
    logGagliardoSeminormSq s b u ≤ gagliardoSeminormSq s u :=
  Finset.sum_le_sum fun I _ => logGagliardoSeminormSqFn_le_gagliardo s hb (u.ofLp I)

@[simp]
theorem logGagliardoSeminormSqFn_zero (s b : ℝ) :
    logGagliardoSeminormSqFn s b (0 : L2Fn n) = 0 := by
  unfold logGagliardoSeminormSqFn
  have h0 : (((0 : L2Fn n) : Cn n → ℂ)) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 _
  have h_inner : ∀ y : Cn n,
      (∫⁻ x : Cn n,
        ‖((0 : L2Fn n) : Cn n → ℂ) (x + y) - ((0 : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (logGagliardoKernel n s b y)) = 0 := by
    intro y
    have h_shift : (fun x : Cn n => ((0 : L2Fn n) : Cn n → ℂ) (x + y)) =ᵐ[volume] 0 :=
      (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp h0
    have hae : (fun x : Cn n =>
        ‖((0 : L2Fn n) : Cn n → ℂ) (x + y) - ((0 : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (logGagliardoKernel n s b y)) =ᵐ[volume] 0 := by
      filter_upwards [h_shift, h0] with x hx1 hx0
      rw [hx1, hx0]
      simp
    rw [lintegral_congr_ae hae]
    simp
  simp_rw [h_inner, lintegral_zero]

@[simp]
theorem logGagliardoSeminormSq_zero {q : ℕ} (s b : ℝ) :
    logGagliardoSeminormSq s b (0 : L2Form n q) = 0 := by
  simp [logGagliardoSeminormSq, logGagliardoSeminormSqFn_zero]

theorem logGagliardoSeminormSqFn_smul (s b : ℝ) (c : ℂ) (f : L2Fn n) :
    logGagliardoSeminormSqFn s b (c • f) = ‖c‖ₑ ^ 2 * logGagliardoSeminormSqFn s b f := by
  unfold logGagliardoSeminormSqFn
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_congr_ae ?_
  have hsmul := Lp.coeFn_smul c f
  have h_shift : (fun x : Cn n => ((c • f : L2Fn n) : Cn n → ℂ) (x + y)) =ᵐ[volume]
      (fun x : Cn n => c * ((f : L2Fn n) : Cn n → ℂ) (x + y)) :=
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp hsmul
  filter_upwards [h_shift, hsmul] with x hx1 hx0
  rw [hx1, hx0, Pi.smul_apply, smul_eq_mul, ← mul_sub, enorm_mul, mul_pow, mul_assoc]

theorem logGagliardoSeminormSq_smul {q : ℕ} (s b : ℝ) (c : ℂ) (u : L2Form n q) :
    logGagliardoSeminormSq s b (c • u) = ‖c‖ₑ ^ 2 * logGagliardoSeminormSq s b u := by
  unfold logGagliardoSeminormSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => logGagliardoSeminormSqFn_smul s b c (u.ofLp I)

/-- Helper subadditivity for any measurable difference-integral seminorm `∬ ‖f(x+y)-f(x)‖ₑ² w(y)`. -/
private lemma diff_lintegral_add_le (f g : L2Fn n) {w : Cn n → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y : Cn n, ∫⁻ x : Cn n,
      ‖((f + g : L2Fn n) : Cn n → ℂ) (x + y) - ((f + g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) ≤
    2 * ((∫⁻ y : Cn n, ∫⁻ x : Cn n,
          ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) +
        (∫⁻ y : Cn n, ∫⁻ x : Cn n,
          ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y)) := by
  have h_inner_meas : ∀ h : L2Fn n, Measurable fun y : Cn n =>
      ∫⁻ x : Cn n, ‖((h : L2Fn n) : Cn n → ℂ) (x + y) - ((h : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y := by
    intro h
    let hm : Cn n → ℂ := (Lp.aestronglyMeasurable h).mk ((h : L2Fn n) : Cn n → ℂ)
    have hm_ae : ((h : L2Fn n) : Cn n → ℂ) =ᵐ[volume] hm := (Lp.aestronglyMeasurable h).ae_eq_mk
    have hm_meas : Measurable hm := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
    have h_eq : (fun y : Cn n => ∫⁻ x : Cn n,
          ‖((h : L2Fn n) : Cn n → ℂ) (x + y) - ((h : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) =
        (fun y : Cn n => ∫⁻ x : Cn n, ‖hm (x + y) - hm x‖ₑ ^ 2 * w y) := by
      funext y
      refine lintegral_congr_ae ?_
      have h_shift : (fun x : Cn n => ((h : L2Fn n) : Cn n → ℂ) (x + y)) =ᵐ[volume]
          (fun x : Cn n => hm (x + y)) :=
        (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp hm_ae
      filter_upwards [h_shift, hm_ae] with x hx1 hx0
      rw [hx1, hx0]
    rw [h_eq]
    have h_prod : Measurable (Function.uncurry fun y x : Cn n => ‖hm (x + y) - hm x‖ₑ ^ 2 * w y) :=
      (((hm_meas.comp (measurable_snd.add measurable_fst)).sub
        (hm_meas.comp measurable_snd)).enorm.pow_const 2).mul (hw.comp measurable_fst)
    exact h_prod.lintegral_prod_right'
  have h_pointwise : ∀ y : Cn n,
      (∫⁻ x : Cn n,
        ‖((f + g : L2Fn n) : Cn n → ℂ) (x + y) - ((f + g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) ≤
      2 * ((∫⁻ x : Cn n,
            ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) +
          (∫⁻ x : Cn n,
            ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y)) := by
    intro y
    have hadd := Lp.coeFn_add f g
    have h_shift : (fun x : Cn n => ((f + g : L2Fn n) : Cn n → ℂ) (x + y)) =ᵐ[volume]
        (fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + y) + ((g : L2Fn n) : Cn n → ℂ) (x + y)) :=
      (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp hadd
    have h_meas_fx : AEMeasurable (fun x : Cn n =>
        ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) := by
      have hf_shift : AEStronglyMeasurable (fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + y)) volume :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (measurePreserving_add_right volume y).quasiMeasurePreserving
      exact ((hf_shift.sub (Lp.aestronglyMeasurable f)).enorm.pow_const 2).mul_const (w y)
    have h_meas_gx : AEMeasurable (fun x : Cn n =>
        ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) := by
      have hg_shift : AEStronglyMeasurable (fun x : Cn n => ((g : L2Fn n) : Cn n → ℂ) (x + y)) volume :=
        (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
          (measurePreserving_add_right volume y).quasiMeasurePreserving
      exact ((hg_shift.sub (Lp.aestronglyMeasurable g)).enorm.pow_const 2).mul_const (w y)
    have hae : ∀ᵐ (x : Cn n),
        ‖((f + g : L2Fn n) : Cn n → ℂ) (x + y) - ((f + g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y ≤
          2 * (‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y +
            ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) := by
      filter_upwards [h_shift, hadd] with x hx1 hx0
      rw [hx1, hx0, Pi.add_apply]
      have h_split : (((f : L2Fn n) : Cn n → ℂ) (x + y) + ((g : L2Fn n) : Cn n → ℂ) (x + y)) -
          (((f : L2Fn n) : Cn n → ℂ) x + ((g : L2Fn n) : Cn n → ℂ) x) =
        (((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x) +
          (((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x) := by ring
      rw [h_split]
      calc ‖(((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x) +
              (((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x)‖ₑ ^ 2 * w y
          ≤ (2 * (‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 +
              ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) * w y :=
            mul_le_mul_of_nonneg_right (enorm_add_sq_le_two_mul _ _) zero_le
        _ = 2 * (‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y +
              ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) := by ring
    calc (∫⁻ x : Cn n,
          ‖((f + g : L2Fn n) : Cn n → ℂ) (x + y) - ((f + g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y)
        ≤ ∫⁻ x : Cn n,
            2 * (‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y +
              ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) :=
          lintegral_mono_ae hae
      _ = 2 * ∫⁻ x : Cn n,
            (‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y +
              ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) :=
          lintegral_const_mul'' 2 (h_meas_fx.add h_meas_gx)
      _ = 2 * ((∫⁻ x : Cn n,
              ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) +
            (∫⁻ x : Cn n,
              ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y)) := by
          rw [lintegral_add_left' h_meas_fx]
  calc (∫⁻ y : Cn n, ∫⁻ x : Cn n,
        ‖((f + g : L2Fn n) : Cn n → ℂ) (x + y) - ((f + g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y)
      ≤ ∫⁻ y : Cn n, 2 * ((∫⁻ x : Cn n,
            ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) +
          (∫⁻ x : Cn n,
            ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y)) :=
        lintegral_mono h_pointwise
    _ = 2 * ∫⁻ y : Cn n, ((∫⁻ x : Cn n,
            ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) +
          (∫⁻ x : Cn n,
            ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y)) :=
        lintegral_const_mul 2 ((h_inner_meas f).add (h_inner_meas g))
    _ = 2 * ((∫⁻ y : Cn n, ∫⁻ x : Cn n,
            ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y) +
          (∫⁻ y : Cn n, ∫⁻ x : Cn n,
            ‖((g : L2Fn n) : Cn n → ℂ) (x + y) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * w y)) := by
        rw [lintegral_add_left (h_inner_meas f)]

theorem gagliardoSeminormSqFn_add_le (s : ℝ) (f g : L2Fn n) :
    gagliardoSeminormSqFn s (f + g) ≤
      2 * (gagliardoSeminormSqFn s f + gagliardoSeminormSqFn s g) :=
  diff_lintegral_add_le f g ((measurable_norm.pow_const _).ennreal_ofReal)

theorem gagliardoSeminormSq_add_le {q : ℕ} (s : ℝ) (u v : L2Form n q) :
    gagliardoSeminormSq s (u + v) ≤
      2 * (gagliardoSeminormSq s u + gagliardoSeminormSq s v) := by
  unfold gagliardoSeminormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun I _ => gagliardoSeminormSqFn_add_le s (u.ofLp I) (v.ofLp I)

theorem logGagliardoSeminormSqFn_add_le (s b : ℝ) (f g : L2Fn n) :
    logGagliardoSeminormSqFn s b (f + g) ≤
      2 * (logGagliardoSeminormSqFn s b f + logGagliardoSeminormSqFn s b g) :=
  diff_lintegral_add_le f g (measurable_logGagliardoKernel n s b).ennreal_ofReal

theorem logGagliardoSeminormSq_add_le {q : ℕ} (s b : ℝ) (u v : L2Form n q) :
    logGagliardoSeminormSq s b (u + v) ≤
      2 * (logGagliardoSeminormSq s b u + logGagliardoSeminormSq s b v) := by
  unfold logGagliardoSeminormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun I _ => logGagliardoSeminormSqFn_add_le s b (u.ofLp I) (v.ofLp I)

/-! ### Part II Sobolev Axiom Reductions -/

/-- Unconditional two-step restriction + logarithmic-Sobolev embedding (paper §1.3):
for every `s < α` and `b : ℝ`, there is `C > 0` such that on every set `D : Set (Cn m)`,
`restrSobolevNormSq D s u ≤ sobolevNormSq s 0 u ≤ ENNReal.ofReal C * sobolevNormSq α b u`. -/
theorem restrSobolevNormSq_le_sobolevNormSq_of_lt {s α : ℝ} (hs : s < α) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m q : ℕ} (D : Set (Cn m)) (u : L2Form m q),
      restrSobolevNormSq D s u ≤ sobolevNormSq s 0 u ∧
      sobolevNormSq s 0 u ≤ ENNReal.ofReal C * sobolevNormSq α b u := by
  rcases exists_sobolevNormSq_le_of_lt hs 0 b with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun D u => ⟨restrSobolevNormSq_le_sobolevNormSq D s u, hbound u⟩⟩

/-- Combines the non-trivial zero-extension upper bound with the unconditional lower
bound `restrSobolevNormSq_le_sobolevNormSq`. -/
theorem restriction_zeroExtension_of_upper {q : ℕ} {D : Set (Cn n)} {s : ℝ}
    (h_upper : ∃ C : ℝ, 0 < C ∧ ∀ u : L2Form n q, SupportedIn D u →
      sobolevNormSq s 0 u ≤ ENNReal.ofReal C * restrSobolevNormSq D s u) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : L2Form n q, SupportedIn D u →
      restrSobolevNormSq D s u ≤ sobolevNormSq s 0 u ∧
      sobolevNormSq s 0 u ≤ ENNReal.ofReal C * restrSobolevNormSq D s u := by
  rcases h_upper with ⟨C, hC, h⟩
  exact ⟨C, hC, fun u hu => ⟨restrSobolevNormSq_le_sobolevNormSq D s u, h u hu⟩⟩

private lemma sobolevWeight_le_two_mul_one_add_rpow {s : ℝ} (hs : 0 < s ∧ s < 1) (ξ : Cn n) :
    sobolevWeight s 0 ξ ≤ 2 * (1 + ‖ξ‖ ^ (2 * s)) := by
  rw [sobolevWeight_zero_right]
  have hrpow_nn : 0 ≤ ‖ξ‖ ^ (2 * s) := Real.rpow_nonneg (norm_nonneg ξ) (2 * s)
  by_cases hξ : ‖ξ‖ ≤ 1
  · have hsq : 1 + ‖ξ‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg ξ]
    have h1 : (1 + ‖ξ‖ ^ 2) ^ s ≤ (2 : ℝ) ^ s :=
      Real.rpow_le_rpow (by positivity) hsq hs.1.le
    have h2 : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.2.le
    rw [Real.rpow_one] at h2
    linarith [h1.trans h2]
  · push Not at hξ
    have hsq : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by nlinarith
    have h1 : (1 + ‖ξ‖ ^ 2) ^ s ≤ (2 * ‖ξ‖ ^ 2) ^ s :=
      Real.rpow_le_rpow (by positivity) hsq hs.1.le
    have h2 : (2 * ‖ξ‖ ^ 2) ^ s = (2 : ℝ) ^ s * ‖ξ‖ ^ (2 * s) := by
      rw [Real.mul_rpow zero_le_two (sq_nonneg ‖ξ‖), ← Real.rpow_two,
        ← Real.rpow_mul (norm_nonneg ξ)]
    have h3 : (2 : ℝ) ^ s ≤ 2 := by
      calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.2.le
        _ = 2 := Real.rpow_one 2
    have h4 : (2 : ℝ) ^ s * ‖ξ‖ ^ (2 * s) ≤ 2 * ‖ξ‖ ^ (2 * s) :=
      mul_le_mul_of_nonneg_right h3 hrpow_nn
    linarith [h1.trans (h2 ▸ h4)]

private lemma one_add_rpow_le_two_mul_sobolevWeight {s : ℝ} (hs0 : 0 ≤ s) (ξ : Cn n) :
    1 + ‖ξ‖ ^ (2 * s) ≤ 2 * sobolevWeight s 0 ξ := by
  rw [sobolevWeight_zero_right]
  have h1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
    Real.one_le_rpow (one_le_one_add_norm_sq ξ) hs0
  have h2 : ‖ξ‖ ^ (2 * s) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
    calc ‖ξ‖ ^ (2 * s)
        = (‖ξ‖ ^ 2) ^ s := by rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg ξ)]
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
          Real.rpow_le_rpow (sq_nonneg ‖ξ‖) (le_add_of_nonneg_left zero_le_one) hs0
  linarith

/-- Derives the full two-sided Gagliardo–Sobolev norm equivalence (`Cited.gagliardo_equiv`) from the core Fourier identity (`Cited.gagliardo_equiv_core`) and Plancherel, with
explicit constants `c₁ = min 1 A / 2` and `c₂ = 2 * max 1 A`. -/
theorem gagliardo_equiv_of_core (s : ℝ) (hs : 0 < s ∧ s < 1)
    (hcore : ∃ A : ℝ, 0 < A ∧
      ∀ f : L2Fn n, gagliardoSeminormSqFn s f =
        ENNReal.ofReal A * ∫⁻ ξ : Cn n,
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) :
    ∃ A c₁ c₂ : ℝ, 0 < A ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ f : L2Fn n, gagliardoSeminormSqFn s f =
        ENNReal.ofReal A * ∫⁻ ξ : Cn n,
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) ∧
      (∀ f : L2Fn n,
        ENNReal.ofReal c₁ * sobolevNormSqFn s 0 f ≤
          ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f ∧
        ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f ≤
          ENNReal.ofReal c₂ * sobolevNormSqFn s 0 f) := by
  rcases hcore with ⟨A, hA, hident⟩
  let c₁ : ℝ := min 1 A / 2
  let c₂ : ℝ := 2 * max 1 A
  have hc₁ : 0 < c₁ := half_pos (lt_min zero_lt_one hA)
  have hc₂ : 0 < c₂ := mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_left 1 A))
  refine ⟨A, c₁, c₂, hA, hc₁, hc₂, hident, fun f => ?_⟩
  let F : Cn n → ℝ≥0∞ := fun ξ => ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
  have hF_meas : AEMeasurable F :=
    (Lp.aestronglyMeasurable (FourierTransform.fourier f : L2Fn n)).enorm.pow_const 2
  have hnorm_eq : ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ ξ : Cn n, F ξ := by
    rw [← MeasureTheory.Lp.norm_fourier_eq f, ← L2Fn.lintegral_enorm_sq]
  have hrhs_eq : ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f =
      ∫⁻ ξ : Cn n, (F ξ + ENNReal.ofReal (A * ‖ξ‖ ^ (2 * s)) * F ξ) := by
    rw [hnorm_eq, hident f, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' hF_meas]
    refine lintegral_congr fun ξ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le]
  constructor
  · rw [hrhs_eq]
    unfold sobolevNormSqFn
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    change ENNReal.ofReal c₁ * (ENNReal.ofReal (sobolevWeight s 0 ξ) * F ξ) ≤
      F ξ + ENNReal.ofReal (A * ‖ξ‖ ^ (2 * s)) * F ξ
    have hpt : c₁ * sobolevWeight s 0 ξ ≤ 1 + A * ‖ξ‖ ^ (2 * s) := by
      have hm1 : min 1 A ≤ 1 := min_le_left 1 A
      have hmA : min 1 A ≤ A := min_le_right 1 A
      have hr_nn : 0 ≤ ‖ξ‖ ^ (2 * s) := Real.rpow_nonneg (norm_nonneg ξ) (2 * s)
      have hw := sobolevWeight_le_two_mul_one_add_rpow hs ξ
      calc c₁ * sobolevWeight s 0 ξ
          ≤ c₁ * (2 * (1 + ‖ξ‖ ^ (2 * s))) := mul_le_mul_of_nonneg_left hw hc₁.le
        _ = min 1 A + min 1 A * ‖ξ‖ ^ (2 * s) := by dsimp [c₁]; ring
        _ ≤ 1 + A * ‖ξ‖ ^ (2 * s) := add_le_add hm1 (mul_le_mul_of_nonneg_right hmA hr_nn)
    calc ENNReal.ofReal c₁ * (ENNReal.ofReal (sobolevWeight s 0 ξ) * F ξ)
        = ENNReal.ofReal (c₁ * sobolevWeight s 0 ξ) * F ξ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc₁.le]
      _ ≤ ENNReal.ofReal (1 + A * ‖ξ‖ ^ (2 * s)) * F ξ := by gcongr
      _ = F ξ + ENNReal.ofReal (A * ‖ξ‖ ^ (2 * s)) * F ξ := by
          rw [ENNReal.ofReal_add zero_le_one
              (mul_nonneg hA.le (Real.rpow_nonneg (norm_nonneg ξ) _)),
            ENNReal.ofReal_one, right_distrib, one_mul]
  · rw [hrhs_eq]
    unfold sobolevNormSqFn
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    change F ξ + ENNReal.ofReal (A * ‖ξ‖ ^ (2 * s)) * F ξ ≤
      ENNReal.ofReal c₂ * (ENNReal.ofReal (sobolevWeight s 0 ξ) * F ξ)
    have hpt : 1 + A * ‖ξ‖ ^ (2 * s) ≤ c₂ * sobolevWeight s 0 ξ := by
      have hm1 : 1 ≤ max 1 A := le_max_left 1 A
      have hmA : A ≤ max 1 A := le_max_right 1 A
      have hm_nn : 0 ≤ max 1 A := zero_le_one.trans hm1
      have hr_nn : 0 ≤ ‖ξ‖ ^ (2 * s) := Real.rpow_nonneg (norm_nonneg ξ) (2 * s)
      have hw := one_add_rpow_le_two_mul_sobolevWeight hs.1.le ξ
      calc 1 + A * ‖ξ‖ ^ (2 * s)
          ≤ max 1 A + max 1 A * ‖ξ‖ ^ (2 * s) :=
            add_le_add hm1 (mul_le_mul_of_nonneg_right hmA hr_nn)
        _ = max 1 A * (1 + ‖ξ‖ ^ (2 * s)) := by ring
        _ ≤ max 1 A * (2 * sobolevWeight s 0 ξ) := mul_le_mul_of_nonneg_left hw hm_nn
        _ = c₂ * sobolevWeight s 0 ξ := by dsimp [c₂]; ring
    calc F ξ + ENNReal.ofReal (A * ‖ξ‖ ^ (2 * s)) * F ξ
        = ENNReal.ofReal (1 + A * ‖ξ‖ ^ (2 * s)) * F ξ := by
          rw [ENNReal.ofReal_add zero_le_one
              (mul_nonneg hA.le (Real.rpow_nonneg (norm_nonneg ξ) _)),
            ENNReal.ofReal_one, right_distrib, one_mul]
      _ ≤ ENNReal.ofReal (c₂ * sobolevWeight s 0 ξ) * F ξ := by gcongr
      _ = ENNReal.ofReal c₂ * (ENNReal.ofReal (sobolevWeight s 0 ξ) * F ξ) := by
          rw [ENNReal.ofReal_mul hc₂.le, mul_assoc]

/-- Form-level `(0, q)` version of `gagliardo_equiv_of_core` for `u : L2Form n q`. -/
theorem gagliardoSeminormSq_equiv_of_core {q : ℕ} (s : ℝ) (hs : 0 < s ∧ s < 1)
    (hcore : ∃ A : ℝ, 0 < A ∧
      ∀ f : L2Fn n, gagliardoSeminormSqFn s f =
        ENNReal.ofReal A * ∫⁻ ξ : Cn n,
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ u : L2Form n q,
        ENNReal.ofReal c₁ * sobolevNormSq s 0 u ≤
          ENNReal.ofReal (‖u‖ ^ 2) + gagliardoSeminormSq s u ∧
        ENNReal.ofReal (‖u‖ ^ 2) + gagliardoSeminormSq s u ≤
          ENNReal.ofReal c₂ * sobolevNormSq s 0 u := by
  obtain ⟨_, c₁, c₂, _, hc₁, hc₂, _, hfn⟩ := gagliardo_equiv_of_core s hs hcore
  refine ⟨c₁, c₂, hc₁, hc₂, fun u => ?_⟩
  have hsum_norm : ENNReal.ofReal (‖u‖ ^ 2) =
      ∑ I : MultiIdx n q, ENNReal.ofReal (‖u.ofLp I‖ ^ 2) := by
    rw [L2Form.norm_sq_eq_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  constructor
  · rw [hsum_norm]
    unfold sobolevNormSq gagliardoSeminormSq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun I _ => (hfn (u.ofLp I)).1
  · rw [hsum_norm]
    unfold sobolevNormSq gagliardoSeminormSq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun I _ => (hfn (u.ofLp I)).2

end CConvexGromov
