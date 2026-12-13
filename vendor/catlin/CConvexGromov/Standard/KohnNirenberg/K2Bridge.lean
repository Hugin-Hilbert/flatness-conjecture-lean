-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.KohnNirenberg.K2Weak
import CConvexGromov.Standard.KohnNirenberg.K2Coeff
import CConvexGromov.Standard.KohnNirenberg.K2CoordsTest
import CConvexGromov.Standard.KohnNirenberg.K2CoordsAlg
import CConvexGromov.Standard.KohnNirenberg.K2Shear

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Bridge lemmas for the boundary shear and tangential Sobolev calculus

Bridge lemmas connecting `K2Weak`, `K2Coeff`, `K2Shear`, `K2Smooth`, and `K2Coords*`.

* Weak derivatives: (W5) `k2b_isWeakDeriv_zero_dir`: `IsWeakDeriv 0 f 0`; (W4, integration-by-parts
 form) `k2b_integral_mul_schwartz_eq_neg`: `(∫ G g) = −(∫ w ∂_v g)` for `∂_v w = G` weakly and
 `g ∈ 𝓢`; `k2b_integral_lineDeriv_mul_schwartz`: the same for two Schwartz functions;
 `k2b_integrable_l2Fn_mul_schwartz`.
* 2-forms (v2 doubt 9 and X3): `k2b_sum_integral_antisymm`:
 `Σ_{i,l} (∫ Q_{il} Θ_{il}) = Σ_{i<l} (∫ (Q_{il} − Q_{li}) Θ_{il})` for antisymmetric `Θ`;
 `k2b_sum_integral_antisymm_form2`: the right side is the `j < k` pairing of
 `k2Form2 (i l ↦ Q_{il} − Q_{li})`; `k2b_sum_lt_integral_k2Form2`, `k2b_norm_sq_k2Form2`;
 `k2b_isDbar_one_iff_testForm_lt`: X2 with the `j < k` pairing (no factor `½`).
* Coefficients (C2, C5, v2 node 45 remark): `k2b_isTanCoeff_tanDbar`, `k2b_isTanCoeff_tanDz` and the
 `IsTanCoeffInv` versions (`P_k a`, `P̄_k a`); `k2b_fderiv_far_eq_zero` and
 `k2b_isTanCoeff_fderiv_const_zero` (a derivative has constant part `0`);
 `k2b_isTanCoeffInv_IsubN`, `k2b_isTanCoeffInv_IsubNbar`, `k2b_isTanCoeffInv_mcoef`
 (`(I − N)_{jk}`, `(I − N̄)_{jk}`, `m_{kj}` written as lambdas).
* (M3) `k2b_smulLeftCLM_toLp`, `k2b_isTanCoeff_smulLeftCLM_toLp`: `(a • φ).toLp = mulFn a (φ.toLp)`.
* Pointwise `N`: `k2b_k2NormSq_coeffC`, `k2b_sum_Ncoef_mul_eq_k2ProjN` (link `K2Coeff` ↔
 `K2CoordsAlg`).
* Sets: `k2b_slab_Iio_eq` (`H = slab e (Iio ⟨p,e⟩) = {⟨y − p, e⟩ < 0}`), `k2b_slab_Iic_eq` (`H_η`).
* Test functions (S5): `k2b_comp_shear_symm_comp_shear`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform Filter
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap LineDeriv ComplexConjugate

variable {n : ℕ}

/-! ### Weak derivatives (W4, W5) -/

/-- (W5) The weak derivative in the direction `0` is `0`. -/
theorem k2b_isWeakDeriv_zero_dir (f : L2Fn n) : IsWeakDeriv (0 : Cn n) f 0 := by
  intro φ _ _
  simp only [map_zero, mul_zero, integral_zero, integral_zero_l2Fn_mul, neg_zero]

/-- `L² × 𝓢` products are integrable. -/
theorem k2b_integrable_l2Fn_mul_schwartz (f : L2Fn n) (g : 𝓢(Cn n, ℂ)) :
    Integrable (fun x => (f : Cn n → ℂ) x * g x) volume :=
  (Lp.memLp f).integrable_mul (g.memLp 2 volume)

/-- (W4), integration-by-parts form: if `∂_v w = G` weakly and `g ∈ 𝓢`, then
`(∫ G g) = −(∫ w ∂_v g)`. (W4 itself, `IsWeakDeriv v (g.toLp 2) ((∂_v g).toLp 2)`, is
`isWeakDeriv_schwartz v g` of `K2Weak`.) -/
theorem k2b_integral_mul_schwartz_eq_neg {v : Cn n} {w G : L2Fn n} (h : IsWeakDeriv v w G)
    (g : 𝓢(Cn n, ℂ)) :
    (∫ x, (G : Cn n → ℂ) x * g x) = -∫ x, (w : Cn n → ℂ) x * (∂_{v} g) x := by
  have key := h.integral_mul_eq_neg (isWeakDeriv_schwartz v g)
  have e1 : (∫ x, (G : Cn n → ℂ) x * ((g.toLp 2 volume : L2Fn n) : Cn n → ℂ) x) =
      ∫ x, (G : Cn n → ℂ) x * g x :=
    integral_congr_ae (by filter_upwards [g.coeFn_toLp 2 volume] with x hx; rw [hx])
  have e2 : (∫ x, (w : Cn n → ℂ) x * (((∂_{v} g).toLp 2 volume : L2Fn n) : Cn n → ℂ) x) =
      ∫ x, (w : Cn n → ℂ) x * (∂_{v} g) x :=
    integral_congr_ae (by filter_upwards [(∂_{v} g).coeFn_toLp 2 volume] with x hx; rw [hx])
  rw [← e1, key, e2]

/-- Integration by parts between two Schwartz functions: `(∫ (∂_v g) h) = −(∫ g ∂_v h)`. -/
theorem k2b_integral_lineDeriv_mul_schwartz (v : Cn n) (g h : 𝓢(Cn n, ℂ)) :
    (∫ x, (∂_{v} g) x * h x) = -∫ x, g x * (∂_{v} h) x := by
  have key := k2b_integral_mul_schwartz_eq_neg (isWeakDeriv_schwartz v g) h
  have e1 : (∫ x, (((∂_{v} g).toLp 2 volume : L2Fn n) : Cn n → ℂ) x * h x) =
      ∫ x, (∂_{v} g) x * h x :=
    integral_congr_ae (by filter_upwards [(∂_{v} g).coeFn_toLp 2 volume] with x hx; rw [hx])
  have e2 : (∫ x, ((g.toLp 2 volume : L2Fn n) : Cn n → ℂ) x * (∂_{v} h) x) =
      ∫ x, g x * (∂_{v} h) x :=
    integral_congr_ae (by filter_upwards [g.coeFn_toLp 2 volume] with x hx; rw [hx])
  rw [← e1, key, e2]

/-! ### Pairings of 2-forms (v2 doubt 9, X2, X3) -/

/-- v2 doubt 9: for antisymmetric `Θ`,
`Σ_{i,l} (∫ Q_{il} Θ_{il}) = Σ_{i<l} (∫ (Q_{il} − Q_{li}) Θ_{il})`. -/
theorem k2b_sum_integral_antisymm (Q : Fin n → Fin n → L2Fn n) (Θ : Fin n → Fin n → Cn n → ℂ)
    (hΘ : ∀ i l, Θ l i = -Θ i l)
    (hint : ∀ i l, Integrable (fun x => (Q i l : Cn n → ℂ) x * Θ i l x) volume) :
    (∑ i, ∑ l, (∫ x, (Q i l : Cn n → ℂ) x * Θ i l x)) =
      ∑ i, ∑ l, if i < l then
        (∫ x, ((Q i l - Q l i : L2Fn n) : Cn n → ℂ) x * Θ i l x) else 0 := by
  have hdiag : ∀ i, Θ i i = 0 := fun i => by
    funext x
    have hx := congrFun (hΘ i i) x
    simp only [Pi.neg_apply] at hx
    rw [Pi.zero_apply]
    linear_combination (1 / 2 : ℂ) * hx
  rw [k2_sum_sum_eq_diag_add_lt]
  have h0 : ∑ i, (∫ x, (Q i i : Cn n → ℂ) x * Θ i i x) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [hdiag i]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · have e1 : (fun x => (Q l i : Cn n → ℂ) x * Θ l i x) =
        fun x => -((Q l i : Cn n → ℂ) x * Θ i l x) := by
      funext x
      rw [hΘ i l, Pi.neg_apply, mul_neg]
    have hint' : Integrable (fun x => (Q l i : Cn n → ℂ) x * Θ i l x) volume := by
      have e2 : (fun x => (Q l i : Cn n → ℂ) x * Θ i l x) =
          fun x => -((Q l i : Cn n → ℂ) x * Θ l i x) := by
        funext x
        rw [hΘ l i, Pi.neg_apply, mul_neg]
      rw [e2]
      exact (hint l i).neg
    rw [e1, integral_neg, ← sub_eq_add_neg, ← integral_sub (hint i l) hint']
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Q i l) (Q l i)] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  · rfl

/-- X3: the `j < k` pairing of `k2Form2 A` with `Θ` is the `j < k` pairing of `A` (no antisymmetry
of `A` needed: only the entries above the diagonal are used). -/
theorem k2b_sum_lt_integral_k2Form2 (A : Fin n → Fin n → L2Fn n)
    (Θ : Fin n → Fin n → Cn n → ℂ) :
    (∑ j, ∑ k, if j < k then
        (∫ x, ((k2Coeff2 (k2Form2 A) j k : L2Fn n) : Cn n → ℂ) x * Θ j k x) else 0) =
      ∑ j, ∑ k, if j < k then (∫ x, (A j k : Cn n → ℂ) x * Θ j k x) else 0 := by
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [k2Coeff2_of_lt _ h, k2Form2_ofLp_pair _ h]
  · rfl

/-- X3: `‖k2Form2 A‖² = Σ_{j<k} ‖A_{jk}‖²`. -/
theorem k2b_norm_sq_k2Form2 (A : Fin n → Fin n → L2Fn n) :
    ‖k2Form2 A‖ ^ 2 = ∑ j, ∑ k, if j < k then ‖A j k‖ ^ 2 else 0 := by
  rw [k2_norm_sq_two_lt]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [k2Coeff2_of_lt _ h, k2Form2_ofLp_pair _ h]
  · rfl

/-- v2 doubt 9 in the form used by 18.27.55/56: for antisymmetric `Θ`,
`Σ_{i,l} (∫ Q_{il} Θ_{il}) = pair2 (form2 (i l ↦ Q_{il} − Q_{li})) Θ`, the pairing being
`Σ_{j<k} (∫ ζ_{jk} Θ_{jk})` with `ζ_{jk} = k2Coeff2 ζ j k`. -/
theorem k2b_sum_integral_antisymm_form2 (Q : Fin n → Fin n → L2Fn n)
    (Θ : Fin n → Fin n → Cn n → ℂ) (hΘ : ∀ i l, Θ l i = -Θ i l)
    (hint : ∀ i l, Integrable (fun x => (Q i l : Cn n → ℂ) x * Θ i l x) volume) :
    (∑ i, ∑ l, (∫ x, (Q i l : Cn n → ℂ) x * Θ i l x)) =
      ∑ j, ∑ k, if j < k then
        (∫ x, ((k2Coeff2 (k2Form2 fun i l => Q i l - Q l i) j k : L2Fn n) : Cn n → ℂ) x *
          Θ j k x) else 0 := by
  rw [k2b_sum_integral_antisymm Q Θ hΘ hint, k2b_sum_lt_integral_k2Form2]

/-- X2 (test-2-form form) with the `j < k` pairing `pair2` of v2 instead of `½ Σ_{j,k}`. -/
theorem k2b_isDbar_one_iff_testForm_lt {D : Set (Cn n)} {u : L2Form n 1} {ζ : L2Form n 2} :
    IsDbar D u ζ ↔ SupportedIn D ζ ∧ ∀ Θ : Fin n → Fin n → Cn n → ℂ,
      (∀ j k, IsTestFn D (Θ j k)) → (∀ j k, Θ k j = -Θ j k) →
      (∑ j, ∑ k, if j < k then
          (∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * Θ j k x) else 0) =
        -∑ k, (∫ x, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x *
          ∑ j, dbarPartial j (Θ j k) x) := by
  rw [k2_isDbar_one_iff_testForm]
  refine and_congr_right fun _ => forall_congr' fun Θ => imp_congr_right fun _ =>
    imp_congr_right fun hΘ => ?_
  rw [k2_half_pairing_eq_sum_lt ζ Θ hΘ]

/-! ### Coefficients (C2, C5) -/

/-- `P_k a = tanDbar e' k a` is again a tangential coefficient. -/
theorem k2b_isTanCoeff_tanDbar {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a) (e' : Cn n)
    (k : Fin n) : IsTanCoeff e (tanDbar e' k a) :=
  (((ha.fderiv_apply _).add ((ha.fderiv_apply _).const_mul Complex.I)).const_mul
    (1 / 2 : ℂ)).congr fun _ => rfl

/-- `P̄_k a = tanDz e' k a` is again a tangential coefficient. -/
theorem k2b_isTanCoeff_tanDz {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a) (e' : Cn n)
    (k : Fin n) : IsTanCoeff e (tanDz e' k a) :=
  (((ha.fderiv_apply _).sub ((ha.fderiv_apply _).const_mul Complex.I)).const_mul
    (1 / 2 : ℂ)).congr fun _ => rfl

theorem k2b_isTanCoeffInv_tanDbar {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeffInv e a)
    (e' : Cn n) (k : Fin n) : IsTanCoeffInv e (tanDbar e' k a) :=
  (((ha.fderiv_apply _).add ((ha.fderiv_apply _).const_mul Complex.I)).const_mul
    (1 / 2 : ℂ)).congr fun _ => rfl

theorem k2b_isTanCoeffInv_tanDz {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeffInv e a)
    (e' : Cn n) (k : Fin n) : IsTanCoeffInv e (tanDz e' k a) :=
  (((ha.fderiv_apply _).sub ((ha.fderiv_apply _).const_mul Complex.I)).const_mul
    (1 / 2 : ℂ)).congr fun _ => rfl

/-- The derivative of an element of `𝒜_e` vanishes for large `|x'|` (constant part `0`). -/
theorem k2b_fderiv_far_eq_zero {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeffInv e a) (v : Cn n) :
    ∃ R : ℝ, ∀ x, R ≤ ‖tanPart e x‖ → fderiv ℝ a x v = 0 := by
  obtain ⟨a₀, R, hR⟩ := ha.far
  refine ⟨R + 1, fun x hx => ?_⟩
  rw [(k2c_eventuallyEq_far hR (by linarith)).fderiv_eq]
  simp

/-- `∂_v a` for `IsTanCoeff e a` is an `IsTanCoeff` decomposition with constant part `0`. -/
theorem k2b_isTanCoeff_fderiv_const_zero {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a)
    (v : Cn n) :
    ∃ (a₁ : Cn n → ℂ) (a₂ : 𝓢(Cn n, ℂ)), ContDiff ℝ ∞ a₁ ∧
      (∀ (x : Cn n) (t : ℝ), a₁ (x + t • e) = a₁ x) ∧
      (∃ R : ℝ, ∀ x, R ≤ ‖tanPart e x‖ → a₁ x = 0) ∧
      ∀ x, fderiv ℝ a x v = a₁ x + a₂ x := by
  obtain ⟨A, s, hA, has⟩ := isTanCoeff_iff.mp ha
  have hfun : a = fun x => A x + s x := funext has
  have hA' := hA.fderiv_apply v
  refine ⟨fun x => fderiv ℝ A x v,
    SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ v) (SchwartzMap.fderivCLM ℝ (Cn n) ℂ s),
    hA'.contDiff, hA'.invariant, k2b_fderiv_far_eq_zero hA v, fun x => ?_⟩
  rw [SchwartzMap.postcompCLM_apply, SchwartzMap.fderivCLM_apply, hfun,
    fderiv_fun_add (hA.contDiff.differentiable (by simp) x) (s.differentiableAt)]
  rfl

/-- `(I − N)_{jk} = [j = k] − N_{jk}`. -/
theorem k2b_isTanCoeffInv_IsubN (S : ShearData n) (j k : Fin n) :
    IsTanCoeffInv S.e (fun x => (if j = k then (1 : ℂ) else 0) - S.Ncoef j k x) :=
  (IsTanCoeffInv.const S.e _).sub (S.isTanCoeffInv_Ncoef j k)

/-- `(I − N̄)_{jk} = [j = k] − N̄_{jk}`, `N̄_{jk} = conj N_{jk}`. -/
theorem k2b_isTanCoeffInv_IsubNbar (S : ShearData n) (j k : Fin n) :
    IsTanCoeffInv S.e (fun x => (if j = k then (1 : ℂ) else 0) - star (S.Ncoef j k x)) :=
  (IsTanCoeffInv.const S.e _).sub (S.isTanCoeffInv_star_Ncoef j k)

/-- `m_{kj} = N̄_{kj} − [k = j]`. -/
theorem k2b_isTanCoeffInv_mcoef (S : ShearData n) (k j : Fin n) :
    IsTanCoeffInv S.e (fun x => star (S.Ncoef k j x) - if k = j then (1 : ℂ) else 0) :=
  (S.isTanCoeffInv_star_Ncoef k j).sub (IsTanCoeffInv.const S.e _)

/-! ### Multiplication on Schwartz functions (M3) -/

/-- (M3) `(a • φ).toLp = mulFn a (φ.toLp)` for `a` of temperate growth and bounded. -/
theorem k2b_smulLeftCLM_toLp {a : Cn n → ℂ} (ha : Function.HasTemperateGrowth a) {C : ℝ}
    (hC : ∀ x, ‖a x‖ ≤ C) (φ : 𝓢(Cn n, ℂ)) :
    (SchwartzMap.smulLeftCLM ℂ a φ).toLp 2 volume = mulFn a (φ.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ a φ).coeFn_toLp 2 volume,
    coeFn_mulFn ha.1.continuous hC (φ.toLp 2 volume), φ.coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply ha, smul_eq_mul]

theorem k2b_isTanCoeff_smulLeftCLM_toLp {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a)
    (φ : 𝓢(Cn n, ℂ)) :
    (SchwartzMap.smulLeftCLM ℂ a φ).toLp 2 volume = mulFn a (φ.toLp 2 volume) := by
  obtain ⟨M, hM⟩ := ha.bounded
  exact k2b_smulLeftCLM_toLp ha.hasTemperateGrowth hM φ

/-! ### Pointwise `N`: `K2Coeff` (functions) versus `K2CoordsAlg` (vectors) -/

theorem k2b_k2NormSq_coeffC (S : ShearData n) (x : Cn n) :
    k2NormSq (fun k => S.coeffC k x) = (S.cNormSq x : ℂ) := by
  rw [k2NormSq_eq]
  rfl

theorem k2b_sum_Ncoef_mul_eq_k2ProjN (S : ShearData n) (x : Cn n) (z : Fin n → ℂ) (j : Fin n) :
    ∑ k, S.Ncoef j k x * z k = k2ProjN (fun k => S.coeffC k x) z j := by
  rw [S.sum_Ncoef_mul x j z, k2ProjN, k2b_k2NormSq_coeffC, ShearData.beta]
  simp only [Complex.star_def]
  ring

/-! ### Sets and test functions -/

/-- `H = slab e (Iio ⟨p,e⟩) = {y | ⟨y − p, e⟩ < 0}` (the second form is the one of `K2Shear`). -/
theorem k2b_slab_Iio_eq (e p : Cn n) :
    slab e (Set.Iio (inner ℝ p e)) = {y : Cn n | inner ℝ (y - p) e < 0} := by
  ext y
  simp only [slab, Set.mem_setOf_eq, Set.mem_Iio, inner_sub_left, sub_neg]

/-- `H_η = slab e (Iic (⟨p,e⟩ − η)) = {y | ⟨y − p, e⟩ ≤ −η}` (the second form is the one of
`tanBesselFn_eq_zero_of_lt_sub`). -/
theorem k2b_slab_Iic_eq (e p : Cn n) (η : ℝ) :
    slab e (Set.Iic (inner ℝ p e - η)) = {y : Cn n | inner ℝ (y - p) e ≤ -η} := by
  ext y
  simp only [slab, Set.mem_setOf_eq, Set.mem_Iic, inner_sub_left]
  constructor <;> intro h <;> linarith

/-- (S5) every function is `(φ ∘ Φ⁻¹) ∘ Φ`. -/
theorem k2b_comp_shear_symm_comp_shear (S : ShearData n) {α : Type*} (φ : Cn n → α) :
    (φ ∘ S.shear.symm) ∘ S.shear = φ := by
  rw [Function.comp_assoc, Homeomorph.symm_comp_self, Function.comp_id]

end CConvexGromov.Standard.KohnNirenberg
