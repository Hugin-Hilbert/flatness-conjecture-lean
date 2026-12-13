import CConvexGromov.Standard.KohnNirenberg.K2Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Unfolding and bridge lemmas for `K2Defs` (prefix `k2d_`)

Unfolding and application lemmas for `K2Defs`:

* sets: `k2d_H_eq`, `k2d_Heta_eq`, `k2d_chiY_comp_shear`, `k2d_coeFn_cutOmega`;
* coefficients: `k2d_isTanCoeffInv_rho/_mcoef/_IsubN/_IsubNbar`, `k2d_bddCont`;
* `dbarY`: `k2d_dbarPartial_comp_shear(_symm)` (33(a) unfolded);
* S1/S6 for forms: `k2d_pullForm_pushForm`, `k2d_pushForm_pullForm`, `k2d_inner_pushForm`,
 `k2d_inner_pullForm`, `k2d_norm_pushForm`, `k2d_norm_pullForm`,
 `k2d_supportedIn_pushForm_iff`, `k2d_supportedIn_pullForm_iff`,
 `k2d_supportedIn_pullForm_iff_image`, and the coordinate versions;
* `tanNormSqForm` in coordinates; X2/X3 with `pair2`; X4 lifted to `L²`
 (`k2d_pair2_wedgeL2`, `k2d_pair2_wedge_contrL2`);
* the CLMs of §2.5 agree with the `mulFn` formulas: `k2d_Ttilde_eq`, `k2d_Ttilde_apply`,
 `k2d_TtildeStar_eq`, `k2d_TtildeStar_apply`;
* `weakDeriv`: `k2d_weakDeriv_eq`, `k2d_isWeakDeriv_weakDeriv`, `k2d_weakDeriv_of_not`;
* Schwartz level: `k2d_coe_tanDbarS`, `k2d_coe_tanDzS`, `k2d_coe_dbarYS`, commutation with `Λ_S`,
 and an apply lemma for every operator of §2.7.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap LineDeriv ComplexConjugate

variable {n : ℕ}

/-! ### Sets -/

theorem k2d_H_eq (S : ShearData n) (p : Cn n) :
    k2H S p = {y : Cn n | inner ℝ (y - p) S.e < 0} :=
  k2b_slab_Iio_eq S.e p

theorem k2d_Heta_eq (S : ShearData n) (p : Cn n) (η : ℝ) :
    k2Heta S p η = {y : Cn n | inner ℝ (y - p) S.e ≤ -η} :=
  k2b_slab_Iic_eq S.e p η

theorem k2d_chiY_comp_shear (S : ShearData n) (χ : Cn n → ℂ) : k2ChiY S χ ∘ S.shear = χ :=
  k2b_comp_shear_symm_comp_shear S χ

theorem k2d_coeFn_cutOmega (S : ShearData n) {D : Set (Cn n)} (hΩ : MeasurableSet (k2Omega S D))
    (w : L2Fn n) :
    (k2CutOmega S D w : Cn n → ℂ) =ᵐ[volume]
      fun x => (k2Omega S D).indicator 1 x * (w : Cn n → ℂ) x := by
  refine coeFn_mulFn_of_bdd (aestronglyMeasurable_const.indicator hΩ) (C := 1) (fun x => ?_) w
  by_cases hx : x ∈ k2Omega S D
  · rw [Set.indicator_of_mem hx]
    exact (norm_one (α := ℂ)).le
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact zero_le_one

/-! ### Coefficients -/

theorem k2d_isTanCoeffInv_rho (S : ShearData n) : IsTanCoeffInv S.e S.rho :=
  S.isTanCoeffInv_inv_cNormSq

theorem k2d_isTanCoeffInv_mcoef (S : ShearData n) (k j : Fin n) :
    IsTanCoeffInv S.e (S.mcoef k j) :=
  k2b_isTanCoeffInv_mcoef S k j

theorem k2d_isTanCoeffInv_IsubN (S : ShearData n) (k j : Fin n) :
    IsTanCoeffInv S.e (S.IsubN k j) :=
  k2b_isTanCoeffInv_IsubN S k j

theorem k2d_isTanCoeffInv_IsubNbar (S : ShearData n) (k j : Fin n) :
    IsTanCoeffInv S.e (S.IsubNbar k j) :=
  k2b_isTanCoeffInv_IsubNbar S k j

/-- Coefficients of the invariant class are bounded and continuous (the hypothesis of the `mulFn`
lemmas). -/
theorem k2d_bddCont {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeffInv e a) :
    Continuous a ∧ ∃ C : ℝ, ∀ x, ‖a x‖ ≤ C :=
  ⟨ha.continuous, ha.isTanCoeff.bounded⟩

/-! ### `dbarY` -/

/-- 33(a) with `dbarY`: `∂̄_k (U ∘ Φ) = (Ď_k U) ∘ Φ`. -/
theorem k2d_dbarPartial_comp_shear (S : ShearData n) (U : Cn n → ℂ) (hU : Differentiable ℝ U)
    (k : Fin n) (x : Cn n) : dbarPartial k (U ∘ S.shear) x = dbarY S k U (S.shear x) :=
  S.k2sh_dbarPartial_comp_shear U hU k x

theorem k2d_dbarPartial_comp_shear_symm (S : ShearData n) (U : Cn n → ℂ)
    (hU : Differentiable ℝ U) (k : Fin n) (y : Cn n) :
    dbarPartial k (U ∘ S.shear) (S.shear.symm y) = dbarY S k U y :=
  S.k2sh_dbarPartial_comp_shear_symm U hU k y

/-! ### Push and pull of forms (S1, S6) -/

theorem k2d_pullForm_pushForm (S : ShearData n) {q : ℕ} (u : L2Form n q) :
    S.pullForm (S.pushForm u) = u := by
  apply WithLp.ofLp_injective 2
  funext I
  simp [S.k11_pull_push]

theorem k2d_pushForm_pullForm (S : ShearData n) {q : ℕ} (u : L2Form n q) :
    S.pushForm (S.pullForm u) = u := by
  apply WithLp.ofLp_injective 2
  funext I
  simp [S.k11_push_pull]

theorem k2d_inner_pushForm (S : ShearData n) {q : ℕ} (u u' : L2Form n q) :
    ⟪S.pushForm u, S.pushForm u'⟫_ℂ = ⟪u, u'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp [S.k11_inner_push]

theorem k2d_inner_pullForm (S : ShearData n) {q : ℕ} (u u' : L2Form n q) :
    ⟪S.pullForm u, S.pullForm u'⟫_ℂ = ⟪u, u'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp [S.k2sh_inner_pull]

theorem k2d_norm_pushForm (S : ShearData n) {q : ℕ} (u : L2Form n q) :
    ‖S.pushForm u‖ = ‖u‖ := by
  have h : ‖S.pushForm u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [L2Form.norm_sq_eq_sum, L2Form.norm_sq_eq_sum]
    simp [S.k2sh_norm_push]
  rw [← Real.sqrt_sq (norm_nonneg (S.pushForm u)), h, Real.sqrt_sq (norm_nonneg u)]

theorem k2d_norm_pullForm (S : ShearData n) {q : ℕ} (u : L2Form n q) :
    ‖S.pullForm u‖ = ‖u‖ := by
  have h : ‖S.pullForm u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [L2Form.norm_sq_eq_sum, L2Form.norm_sq_eq_sum]
    simp [S.k2sh_norm_pull]
  rw [← Real.sqrt_sq (norm_nonneg (S.pullForm u)), h, Real.sqrt_sq (norm_nonneg u)]

/-- S6 for forms: `push u` vanishes off `Φ(U)` iff `u` vanishes off `U`. -/
theorem k2d_supportedIn_pushForm_iff (S : ShearData n) {U : Set (Cn n)} {q : ℕ}
    {u : L2Form n q} : SupportedIn (S.shear '' U) (S.pushForm u) ↔ SupportedIn U u := by
  simp only [SupportedIn, k2d_pushForm_ofLp]
  exact forall_congr' fun _ => S.k2sh_push_ae_zero_iff

/-- S6 for forms: `pull u` vanishes off `Φ⁻¹(U)` iff `u` vanishes off `U`. -/
theorem k2d_supportedIn_pullForm_iff (S : ShearData n) {U : Set (Cn n)} {q : ℕ}
    {u : L2Form n q} : SupportedIn (S.shear ⁻¹' U) (S.pullForm u) ↔ SupportedIn U u := by
  simp only [SupportedIn, k2d_pullForm_ofLp]
  exact forall_congr' fun _ => S.k2sh_pull_ae_zero_iff

/-- S6 for forms, the form used with `Ω = Φ '' D`: `pull z` vanishes off `U` iff `z` vanishes off
`Φ(U)`. -/
theorem k2d_supportedIn_pullForm_iff_image (S : ShearData n) {U : Set (Cn n)} {q : ℕ}
    {u : L2Form n q} : SupportedIn U (S.pullForm u) ↔ SupportedIn (S.shear '' U) u := by
  have h := k2d_supportedIn_pullForm_iff S (U := S.shear '' U) (u := u)
  rwa [Homeomorph.preimage_image] at h

@[simp] theorem k2d_pullForm_k2Form0 (S : ShearData n) (W : L2Fn n) :
    S.pullForm (k2Form0 W) = k2Form0 (S.pull W) := rfl

@[simp] theorem k2d_pushForm_k2Form0 (S : ShearData n) (W : L2Fn n) :
    S.pushForm (k2Form0 W) = k2Form0 (S.push W) := rfl

@[simp] theorem k2d_pullForm_k2Form1 (S : ShearData n) (F : Fin n → L2Fn n) :
    S.pullForm (k2Form1 F) = k2Form1 fun k => S.pull (F k) := rfl

@[simp] theorem k2d_pushForm_k2Form1 (S : ShearData n) (F : Fin n → L2Fn n) :
    S.pushForm (k2Form1 F) = k2Form1 fun k => S.push (F k) := rfl

@[simp] theorem k2d_k2Coeff2_pullForm (S : ShearData n) (ζ : L2Form n 2) (j k : Fin n) :
    k2Coeff2 (S.pullForm ζ) j k = S.pull (k2Coeff2 ζ j k) := by
  unfold k2Coeff2
  split_ifs <;> simp

@[simp] theorem k2d_k2Coeff2_pushForm (S : ShearData n) (ζ : L2Form n 2) (j k : Fin n) :
    k2Coeff2 (S.pushForm ζ) j k = S.push (k2Coeff2 ζ j k) := by
  unfold k2Coeff2
  split_ifs <;> simp

/-! ### `tanNormSqForm` in coordinates -/

theorem k2d_tanNormSqForm_zero (e : Cn n) (s : ℝ) (w : L2Form n 0) :
    tanNormSqForm e s w = tanNormSq e s (w.ofLp default) := by
  rw [tanNormSqForm, Fintype.sum_unique]

theorem k2d_tanNormSqForm_one (e : Cn n) (s : ℝ) (z : L2Form n 1) :
    tanNormSqForm e s z = ∑ k, tanNormSq e s (z.ofLp (singleIdx k)) :=
  k2_sum_multiIdx_one _

theorem k2d_tanNormSqForm_two (e : Cn n) (s : ℝ) (ζ : L2Form n 2) :
    tanNormSqForm e s ζ = ∑ j, ∑ k, if j < k then tanNormSq e s (k2Coeff2 ζ j k) else 0 := by
  rw [tanNormSqForm, k2_sum_multiIdx_two]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [k2Coeff2_of_lt ζ h]
  · rfl

/-! ### Pairings (X2, X3) -/

theorem k2d_pair1_k2Form1 (F : Fin n → L2Fn n) (Ψ : Fin n → Cn n → ℂ) :
    pair1 (k2Form1 F) Ψ = ∑ k, (∫ x, (F k : Cn n → ℂ) x * Ψ k x) := by
  simp [pair1]

/-- X3 with `pair2`: `pair2 (form2 A) Θ = Σ_{j<k} (∫ A_{jk} Θ_{jk})`. -/
theorem k2d_pair2_k2Form2 (A : Fin n → Fin n → L2Fn n) (Θ : Fin n → Fin n → Cn n → ℂ) :
    pair2 (k2Form2 A) Θ = ∑ j, ∑ k, if j < k then (∫ x, (A j k : Cn n → ℂ) x * Θ j k x) else 0 :=
  k2b_sum_lt_integral_k2Form2 A Θ

/-- X2 with `pair1`, `pair2`. -/
theorem k2d_isDbar_one_iff_pair2 {D : Set (Cn n)} {u : L2Form n 1} {ζ : L2Form n 2} :
    IsDbar D u ζ ↔ SupportedIn D ζ ∧ ∀ Θ : Fin n → Fin n → Cn n → ℂ,
      (∀ j k, IsTestFn D (Θ j k)) → (∀ j k, Θ k j = -Θ j k) →
      pair2 ζ Θ = -pair1 u (fun k x => ∑ j, dbarPartial j (Θ j k) x) :=
  k2b_isDbar_one_iff_testForm_lt

/-! ### X4 lifted to `L²` -/

theorem k2d_integrable_mul_coef {a : Cn n → ℂ} (ha : Continuous a ∧ ∃ C : ℝ, ∀ x, ‖a x‖ ≤ C)
    (f : L2Fn n) (g : 𝓢(Cn n, ℂ)) :
    Integrable (fun x => (f : Cn n → ℂ) x * (a x * g x)) volume := by
  obtain ⟨hc, C, hC⟩ := ha
  refine (k2b_integrable_l2Fn_mul_schwartz (mulFn a f) g).congr ?_
  filter_upwards [coeFn_mulFn hc hC f] with x hx
  rw [hx]
  ring

theorem k2d_integral_mulFn_mul {a : Cn n → ℂ} (ha : Continuous a ∧ ∃ C : ℝ, ∀ x, ‖a x‖ ≤ C)
    (f : L2Fn n) (g : 𝓢(Cn n, ℂ)) :
    (∫ x, (mulFn a f : Cn n → ℂ) x * g x) = ∫ x, (f : Cn n → ℂ) x * (a x * g x) := by
  obtain ⟨hc, C, hC⟩ := ha
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulFn hc hC f] with x hx
  rw [hx]
  ring

theorem k2d_integral_finsetSum_mul {ι : Type*} (s : Finset ι) (F : ι → L2Fn n)
    (g : 𝓢(Cn n, ℂ)) :
    (∫ x, ((∑ i ∈ s, F i : L2Fn n) : Cn n → ℂ) x * g x) =
      ∑ i ∈ s, ∫ x, (F i : Cn n → ℂ) x * g x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · have h0 : ((0 : L2Fn n) : Cn n → ℂ) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
      filter_upwards [h0] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih,
      ← integral_add (k2b_integrable_l2Fn_mul_schwartz _ g)
        (k2b_integrable_l2Fn_mul_schwartz _ g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (F i) (∑ j ∈ s, F j)] with x hx
    rw [hx, Pi.add_apply, add_mul]

private theorem k2d_schwartz_diag_zero (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ))
    (hΘ : ∀ j k, Θ k j = -Θ j k) (j : Fin n) (x : Cn n) : Θ j j x = 0 := by
  have h : Θ j j x = -Θ j j x := by
    conv_lhs => rw [hΘ j j]
    rfl
  linear_combination (1 / 2 : ℂ) * h

/-- X4(iii) on `L²`, first form: `pair2 (a ∧ y) Θ = pair1 y (a ⌟ Θ)` for bounded continuous `a`
and an antisymmetric Schwartz matrix `Θ` (`(a⌟Θ)_k = Σ_j a_j Θ_{jk}`). -/
theorem k2d_pair2_wedgeL2 (a : Fin n → Cn n → ℂ)
    (ha : ∀ j, Continuous (a j) ∧ ∃ C : ℝ, ∀ x, ‖a j x‖ ≤ C) (y : L2Form n 1)
    (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (hΘ : ∀ j k, Θ k j = -Θ j k) :
    pair2 (k2WedgeL2 a y) (fun j k => ⇑(Θ j k)) =
      pair1 y (fun k x => ∑ j, a j x * Θ j k x) := by
  set X : Fin n → Fin n → ℂ := fun j k =>
    ∫ x, ((y.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * (a j x * Θ j k x) with hX
  have hL : ∀ j k, (∫ x, ((mulFn (a j) (y.ofLp (singleIdx k)) -
      mulFn (a k) (y.ofLp (singleIdx j)) : L2Fn n) : Cn n → ℂ) x * Θ j k x) = X j k + X k j := by
    intro j k
    have h1 := k2d_integrable_mul_coef (ha j) (y.ofLp (singleIdx k)) (Θ j k)
    have h2 := k2d_integrable_mul_coef (ha k) (y.ofLp (singleIdx j)) (Θ k j)
    obtain ⟨hcj, Cj, hCj⟩ := ha j
    obtain ⟨hck, Ck, hCk⟩ := ha k
    simp only [hX]
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mulFn (a j) (y.ofLp (singleIdx k)))
        (mulFn (a k) (y.ofLp (singleIdx j))), coeFn_mulFn hcj hCj (y.ofLp (singleIdx k)),
      coeFn_mulFn hck hCk (y.ofLp (singleIdx j))] with x hx h1x h2x
    have hkj : Θ k j x = -Θ j k x := by rw [hΘ j k]; rfl
    rw [hx, Pi.sub_apply, h1x, h2x, hkj]
    ring
  have hR : ∀ k, (∫ x, ((y.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x *
      ∑ j, a j x * Θ j k x) = ∑ j, X j k := by
    intro k
    simp only [hX, Finset.mul_sum]
    exact integral_finsetSum _ fun j _ => k2d_integrable_mul_coef (ha j) _ (Θ j k)
  have hd : ∑ j, X j j = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hX, k2d_schwartz_diag_zero Θ hΘ]
  simp only [pair2, pair1, k2WedgeL2]
  rw [k2b_sum_lt_integral_k2Form2]
  simp only [hL, hR]
  rw [Finset.sum_comm (f := fun k j => X j k), k2_sum_sum_eq_diag_add_lt X, hd, zero_add]

/-- X4(iii) on `L²`, second form: `pair2 ζ (a ∧ γ) = pair1 (a ⌟ ζ) γ` for bounded continuous `a`
and a Schwartz vector `γ` (`(a ∧ γ)_{jk} = a_j γ_k − a_k γ_j`). -/
theorem k2d_pair2_wedge_contrL2 (a : Fin n → Cn n → ℂ)
    (ha : ∀ j, Continuous (a j) ∧ ∃ C : ℝ, ∀ x, ‖a j x‖ ≤ C) (ζ : L2Form n 2)
    (γ : Fin n → 𝓢(Cn n, ℂ)) :
    pair2 ζ (fun j k x => a j x * γ k x - a k x * γ j x) =
      pair1 (k2ContrL2 a ζ) (fun k => ⇑(γ k)) := by
  set W : Fin n → Fin n → ℂ := fun j k =>
    ∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * (a j x * γ k x) with hW
  have hL : ∀ j k, (∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x *
      (a j x * γ k x - a k x * γ j x)) = W j k + W k j := by
    intro j k
    have h1 := k2d_integrable_mul_coef (ha j) (k2Coeff2 ζ j k) (γ k)
    have h2 := k2d_integrable_mul_coef (ha k) (k2Coeff2 ζ k j) (γ j)
    simp only [hW]
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    have hswap := k2Coeff2_swap ζ j k
    filter_upwards [Lp.coeFn_neg (k2Coeff2 ζ j k)] with x hx
    rw [hswap, hx, Pi.neg_apply]
    ring
  have hR : ∀ k, (∫ x, (((∑ j, mulFn (a j) (k2Coeff2 ζ j k)) : L2Fn n) : Cn n → ℂ) x * γ k x) =
      ∑ j, W j k := by
    intro k
    rw [k2d_integral_finsetSum_mul]
    exact Finset.sum_congr rfl fun j _ => k2d_integral_mulFn_mul (ha j) _ _
  have hd : ∑ j, W j j = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [hW, k2Coeff2_self]
    rw [integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · have h0 : ((0 : L2Fn n) : Cn n → ℂ) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
      filter_upwards [h0] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
  simp only [pair2, pair1, k2ContrL2, k2Form1_ofLp_single]
  simp only [hL, hR]
  rw [Finset.sum_comm (f := fun k j => W j k), k2_sum_sum_eq_diag_add_lt W, hd, zero_add]

/-! ### §2.4 unfolding -/

@[simp] theorem k2d_smulL2_ofLp (a : Fin n → Cn n → ℂ) (w : L2Fn n) (k : Fin n) :
    (k2SmulL2 a w).ofLp (singleIdx k) = mulFn (a k) w := by
  simp [k2SmulL2]

@[simp] theorem k2d_matL2_ofLp (A : Fin n → Fin n → Cn n → ℂ) (z : L2Form n 1) (k : Fin n) :
    (k2MatL2 A z).ofLp (singleIdx k) = ∑ l, mulFn (A k l) (z.ofLp (singleIdx l)) := by
  simp [k2MatL2]

@[simp] theorem k2d_contrL2_ofLp (a : Fin n → Cn n → ℂ) (ζ : L2Form n 2) (k : Fin n) :
    (k2ContrL2 a ζ).ofLp (singleIdx k) = ∑ j, mulFn (a j) (k2Coeff2 ζ j k) := by
  simp [k2ContrL2]

@[simp] theorem k2d_lamVec_ofLp (e : Cn n) (s δ : ℝ) (z : L2Form n 1) (k : Fin n) :
    (k2LamVec e s δ z).ofLp (singleIdx k) = tanBessel e s δ (z.ofLp (singleIdx k)) := by
  simp [k2LamVec]

@[simp] theorem k2d_k2Coeff2_wedgeL2 (a : Fin n → Cn n → ℂ) (z : L2Form n 1) (j k : Fin n) :
    k2Coeff2 (k2WedgeL2 a z) j k =
      mulFn (a j) (z.ofLp (singleIdx k)) - mulFn (a k) (z.ofLp (singleIdx j)) :=
  k2Coeff2_k2Form2 _ (fun _ _ => (neg_sub _ _).symm) j k

@[simp] theorem k2d_k2Coeff2_lamForm2 (e : Cn n) (s δ : ℝ) (ζ : L2Form n 2) (j k : Fin n) :
    k2Coeff2 (k2LamForm2 e s δ ζ) j k = tanBessel e s δ (k2Coeff2 ζ j k) :=
  k2Coeff2_k2Form2 _ (fun j k => by rw [k2Coeff2_swap, map_neg]) j k

/-! ### §2.5: the CLMs agree with the `mulFn` formulas -/

theorem k2d_dotCLM_apply (a : Fin n → Cn n → ℂ)
    (ha : ∀ k, Continuous (a k) ∧ ∃ C : ℝ, ∀ x, ‖a k x‖ ≤ C) (z : L2Form n 1) :
    k2DotCLM a z = k2DotL2 a z := by
  simp only [k2DotCLM, k2DotL2, sum_apply, ContinuousLinearMap.comp_apply,
    k2d_coordCLM_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨hc, C, hC⟩ := ha k
  exact (k17_mulFn_eq_mulLinf hc hC _).symm

theorem k2d_smulCLM_apply (a : Fin n → Cn n → ℂ)
    (ha : ∀ k, Continuous (a k) ∧ ∃ C : ℝ, ∀ x, ‖a k x‖ ≤ C) (w : L2Fn n) :
    k2SmulCLM a w = k2SmulL2 a w := by
  simp only [k2SmulCLM, k2SmulL2, ContinuousLinearMap.comp_apply, k2d_form1CLM_apply]
  congr 1
  funext k
  obtain ⟨hc, C, hC⟩ := ha k
  exact (k17_mulFn_eq_mulLinf hc hC _).symm

theorem k2d_matCLM_apply (A : Fin n → Fin n → Cn n → ℂ)
    (hA : ∀ k l, Continuous (A k l) ∧ ∃ C : ℝ, ∀ x, ‖A k l x‖ ≤ C) (z : L2Form n 1) :
    k2MatCLM A z = k2MatL2 A z := by
  simp only [k2MatCLM, k2MatL2, ContinuousLinearMap.comp_apply, k2d_form1CLM_apply]
  congr 1
  funext k
  simp only [ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, k2d_coordCLM_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨hc, C, hC⟩ := hA k l
  exact (k17_mulFn_eq_mulLinf hc hC _).symm

theorem k2d_lamVecCLM_apply (e : Cn n) (s δ : ℝ) (z : L2Form n 1) :
    k2LamVecCLM e s δ z = k2LamVec e s δ z := rfl

theorem k2d_bddCont_IsubN (S : ShearData n) (k l : Fin n) :
    Continuous (S.IsubN k l) ∧ ∃ C : ℝ, ∀ x, ‖S.IsubN k l x‖ ≤ C :=
  k2d_bddCont (k2d_isTanCoeffInv_IsubN S k l)

/-- `T̃ = (I−N)Λ(I−N) + βΛ(c^*·)` with the `L²` operations of §2.4. -/
theorem k2d_Ttilde_eq (S : ShearData n) (s δ : ℝ) (z : L2Form n 1) :
    k2Ttilde S s δ z =
      k2MatL2 S.IsubN (k2LamVec S.e s δ (k2MatL2 S.IsubN z)) +
        k2SmulL2 S.beta (tanBessel S.e s δ (k2DotL2 (fun l x => star (S.coeffC l x)) z)) := by
  simp only [k2Ttilde, add_apply, ContinuousLinearMap.comp_apply]
  rw [k2d_matCLM_apply _ (k2d_bddCont_IsubN S), k2d_lamVecCLM_apply,
    k2d_matCLM_apply _ (k2d_bddCont_IsubN S),
    k2d_dotCLM_apply _ (fun l => k2d_bddCont (S.isTanCoeffInv_star_coeffC l)),
    k2d_smulCLM_apply _ (fun k => k2d_bddCont (S.isTanCoeffInv_beta k))]

/-- v2 line 183 literally:
`(T̃ z)_k = Σ_j M_{(I−N)_{kj}} Λ(Σ_l M_{(I−N)_{jl}} z_l) + M_{β_k} Λ(Σ_l M_{conj c_l} z_l)`. -/
theorem k2d_Ttilde_apply (S : ShearData n) (s δ : ℝ) (z : L2Form n 1) (k : Fin n) :
    (k2Ttilde S s δ z).ofLp (singleIdx k) =
      ∑ j, mulFn (S.IsubN k j)
          (tanBessel S.e s δ (∑ l, mulFn (S.IsubN j l) (z.ofLp (singleIdx l)))) +
        mulFn (S.beta k) (tanBessel S.e s δ
          (∑ l, mulFn (fun x => star (S.coeffC l x)) (z.ofLp (singleIdx l)))) := by
  rw [k2d_Ttilde_eq]
  simp [k2DotL2]

/-- `T̃^* = (I−N)Λ(I−N) + cΛ(b·)` with the `L²` operations of §2.4. -/
theorem k2d_TtildeStar_eq (S : ShearData n) (s δ : ℝ) (z : L2Form n 1) :
    k2TtildeStar S s δ z =
      k2MatL2 S.IsubN (k2LamVec S.e s δ (k2MatL2 S.IsubN z)) +
        k2SmulL2 S.coeffC (tanBessel S.e s δ (k2DotL2 S.bcoef z)) := by
  simp only [k2TtildeStar, add_apply, ContinuousLinearMap.comp_apply]
  rw [k2d_matCLM_apply _ (k2d_bddCont_IsubN S), k2d_lamVecCLM_apply,
    k2d_matCLM_apply _ (k2d_bddCont_IsubN S),
    k2d_dotCLM_apply _ (fun l => k2d_bddCont (S.isTanCoeffInv_bcoef l)),
    k2d_smulCLM_apply _ (fun k => k2d_bddCont (S.isTanCoeffInv_coeffC k))]

/-- v2 line 184 literally:
`(T̃^* F)_k = Σ_j M_{(I−N)_{kj}} Λ(Σ_l M_{(I−N)_{jl}} F_l) + M_{c_k} Λ(Σ_l M_{b_l} F_l)`. -/
theorem k2d_TtildeStar_apply (S : ShearData n) (s δ : ℝ) (F : L2Form n 1) (k : Fin n) :
    (k2TtildeStar S s δ F).ofLp (singleIdx k) =
      ∑ j, mulFn (S.IsubN k j)
          (tanBessel S.e s δ (∑ l, mulFn (S.IsubN j l) (F.ofLp (singleIdx l)))) +
        mulFn (S.coeffC k) (tanBessel S.e s δ
          (∑ l, mulFn (S.bcoef l) (F.ofLp (singleIdx l)))) := by
  rw [k2d_TtildeStar_eq]
  simp [k2DotL2]

/-! ### §2.6: `weakDeriv` -/

theorem k2d_isWeakDeriv_weakDeriv {v : Cn n} {f : L2Fn n} (h : ∃ G, IsWeakDeriv v f G) :
    IsWeakDeriv v f (weakDeriv v f) := by
  unfold weakDeriv
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- Specification of `weakDeriv`: it is the weak derivative whenever one exists. -/
theorem k2d_weakDeriv_eq {v : Cn n} {f G : L2Fn n} (h : IsWeakDeriv v f G) :
    weakDeriv v f = G :=
  (k2d_isWeakDeriv_weakDeriv ⟨G, h⟩).unique h

theorem k2d_weakDeriv_of_not {v : Cn n} {f : L2Fn n} (h : ¬∃ G, IsWeakDeriv v f G) :
    weakDeriv v f = 0 := by
  unfold weakDeriv
  simp only [h, ↓reduceDIte]

/-! ### §2.7: Schwartz level -/

theorem k2d_tanDbarS_apply (e : Cn n) (k : Fin n) (φ : 𝓢(Cn n, ℂ)) :
    tanDbarS e k φ = (1 / 2 : ℂ) • (∂_{tanPart e (EuclideanSpace.single k 1)} φ +
      Complex.I • ∂_{tanPart e (EuclideanSpace.single k Complex.I)} φ) := rfl

theorem k2d_tanDzS_apply (e : Cn n) (k : Fin n) (φ : 𝓢(Cn n, ℂ)) :
    tanDzS e k φ = (1 / 2 : ℂ) • (∂_{tanPart e (EuclideanSpace.single k 1)} φ -
      Complex.I • ∂_{tanPart e (EuclideanSpace.single k Complex.I)} φ) := rfl

/-- `⇑(P^S_k φ) = P_k ⇑φ` (`P_k = tanDbar e k`). -/
theorem k2d_coe_tanDbarS (e : Cn n) (k : Fin n) (φ : 𝓢(Cn n, ℂ)) :
    ⇑(tanDbarS e k φ) = tanDbar e k ⇑φ := by
  rw [k2d_tanDbarS_apply, ← k2s_coe_comb_add]
  rfl

/-- `⇑(P̄^S_k φ) = P̄_k ⇑φ` (`P̄_k = tanDz e k`). -/
theorem k2d_coe_tanDzS (e : Cn n) (k : Fin n) (φ : 𝓢(Cn n, ℂ)) :
    ⇑(tanDzS e k φ) = tanDz e k ⇑φ := by
  rw [k2d_tanDzS_apply, ← k2s_coe_comb_sub]
  rfl

/-- M2 for `P^S_k`: `Λ_S P^S_k = P^S_k Λ_S`. -/
theorem k2d_tanBesselSchwartz_tanDbarS (e e' : Cn n) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : Fin n)
    (φ : 𝓢(Cn n, ℂ)) :
    tanBesselSchwartz e s δ (tanDbarS e' k φ) = tanDbarS e' k (tanBesselSchwartz e s δ φ) := by
  rw [k2d_tanDbarS_apply, k2d_tanDbarS_apply, k2s_tanBesselSchwartz_comb_add hδ]

/-- M2 for `P̄^S_k`. -/
theorem k2d_tanBesselSchwartz_tanDzS (e e' : Cn n) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : Fin n)
    (φ : 𝓢(Cn n, ℂ)) :
    tanBesselSchwartz e s δ (tanDzS e' k φ) = tanDzS e' k (tanBesselSchwartz e s δ φ) := by
  rw [k2d_tanDzS_apply, k2d_tanDzS_apply, k2s_tanBesselSchwartz_comb_sub hδ]

theorem k2d_dbarYS_apply (S : ShearData n) (k : Fin n) (φ : 𝓢(Cn n, ℂ)) :
    dbarYS S k φ = tanDbarS S.e k φ + SchwartzMap.smulLeftCLM ℂ (S.coeffC k) (∂_{S.e} φ) := rfl

/-- `⇑(Ď^S_k φ) = Ď_k ⇑φ`. -/
theorem k2d_coe_dbarYS (S : ShearData n) (k : Fin n) (φ : 𝓢(Cn n, ℂ)) :
    ⇑(dbarYS S k φ) = dbarY S k ⇑φ := by
  funext y
  have h := congrFun (k2d_coe_tanDbarS S.e k φ) y
  rw [k2d_dbarYS_apply, add_apply, h,
    SchwartzMap.smulLeftCLM_apply_apply (S.isTanCoeffInv_coeffC k).hasTemperateGrowth,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
  rfl

@[simp] theorem k2d_toSchwartz_real (e v : Cn n) :
    K2Dir.toSchwartz e (.real v) = LineDeriv.lineDerivOpCLM ℂ 𝓢(Cn n, ℂ) v := rfl
@[simp] theorem k2d_toSchwartz_P (e : Cn n) (k : Fin n) :
    K2Dir.toSchwartz e (.P k) = tanDbarS e k := rfl
@[simp] theorem k2d_toSchwartz_Pbar (e : Cn n) (k : Fin n) :
    K2Dir.toSchwartz e (.Pbar k) = tanDzS e k := rfl

theorem k2d_commS_apply (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (φ : 𝓢(Cn n, ℂ)) :
    k2CommS e s δ a φ = tanBesselSchwartz e s δ (SchwartzMap.smulLeftCLM ℂ a φ) -
      SchwartzMap.smulLeftCLM ℂ a (tanBesselSchwartz e s δ φ) := rfl

theorem k2d_tau0_apply (e : Cn n) (s δ : ℝ) (a₁ a₂ a₃ : Cn n → ℂ) (φ : 𝓢(Cn n, ℂ)) :
    k2Tau0 e s δ a₁ a₂ a₃ φ =
      SchwartzMap.smulLeftCLM ℂ a₁ (k2CommS e s δ a₂ (SchwartzMap.smulLeftCLM ℂ a₃ φ)) := rfl

theorem k2d_tau1_apply (e : Cn n) (s δ : ℝ) (a₁ a₂ : Cn n → ℂ) (X : K2Dir n) (a₃ : Cn n → ℂ)
    (φ : 𝓢(Cn n, ℂ)) :
    k2Tau1 e s δ a₁ a₂ X a₃ φ = SchwartzMap.smulLeftCLM ℂ a₁
      (X.toSchwartz e (k2CommS e s δ a₂ (SchwartzMap.smulLeftCLM ℂ a₃ φ))) := rfl

theorem k2d_divbarYS_apply (S : ShearData n) (Ψ : Fin n → 𝓢(Cn n, ℂ)) :
    divbarYS S Ψ = ∑ k, dbarYS S k (Ψ k) := by
  simp [divbarYS]

theorem k2d_coe_divbarYS (S : ShearData n) (Ψ : Fin n → 𝓢(Cn n, ℂ)) :
    ⇑(divbarYS S Ψ) = divbarY S fun k => ⇑(Ψ k) := by
  funext y
  rw [k2d_divbarYS_apply, divbarY]
  simp [k2d_coe_dbarYS]

theorem k2d_dotS_apply (a : Fin n → Cn n → ℂ) (Ψ : Fin n → 𝓢(Cn n, ℂ)) :
    k2DotS a Ψ = ∑ k, SchwartzMap.smulLeftCLM ℂ (a k) (Ψ k) := by
  simp [k2DotS]

theorem k2d_matS_apply (A : Fin n → Fin n → Cn n → ℂ) (Ψ : Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2MatS A Ψ k = ∑ l, SchwartzMap.smulLeftCLM ℂ (A k l) (Ψ l) := by
  simp [k2MatS]

theorem k2d_smulS_apply (a : Fin n → Cn n → ℂ) (φ : 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2SmulS a φ k = SchwartzMap.smulLeftCLM ℂ (a k) φ := rfl

theorem k2d_lamS_apply (e : Cn n) (s δ : ℝ) (Ψ : Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2LamS e s δ Ψ k = tanBesselSchwartz e s δ (Ψ k) := rfl

theorem k2d_contrS_apply (a : Fin n → Cn n → ℂ) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2ContrS a Θ k = ∑ j, SchwartzMap.smulLeftCLM ℂ (a j) (Θ j k) := by
  simp [k2ContrS]

theorem k2d_PContrS_apply (e : Cn n) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2PContrS e Θ k = ∑ j, tanDbarS e j (Θ j k) := by
  simp [k2PContrS]

theorem k2d_deltaTildeYS_apply (S : ShearData n) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    deltaTildeYS S Θ k = ∑ j, dbarYS S j (Θ j k) := by
  simp [deltaTildeYS]

theorem k2d_coe_deltaTildeYS (S : ShearData n) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    ⇑(deltaTildeYS S Θ k) = deltaTildeY S (fun i j => ⇑(Θ i j)) k := by
  funext y
  rw [k2d_deltaTildeYS_apply, deltaTildeY]
  simp [k2d_coe_dbarYS]

theorem k2d_wedgeS_apply (a : Fin n → Cn n → ℂ) (y : Fin n → 𝓢(Cn n, ℂ)) (j k : Fin n) :
    k2WedgeS a y j k =
      SchwartzMap.smulLeftCLM ℂ (a j) (y k) - SchwartzMap.smulLeftCLM ℂ (a k) (y j) := rfl

theorem k2d_commContrS_apply (e : Cn n) (s δ : ℝ) (a : Fin n → Cn n → ℂ)
    (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2CommContrS e s δ a Θ k = ∑ j, k2CommS e s δ (a j) (Θ j k) := by
  simp [k2CommContrS]

theorem k2d_lamS2_apply (e : Cn n) (s δ : ℝ) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (j k : Fin n) :
    k2LamS2 e s δ Θ j k = tanBesselSchwartz e s δ (Θ j k) := rfl

/-- v2 line 213 literally. -/
theorem k2d_TcCl_apply (S : ShearData n) (s δ : ℝ) (Ψ : Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2TcCl S s δ Ψ k =
      ∑ j, SchwartzMap.smulLeftCLM ℂ (S.IsubNbar k j) (tanBesselSchwartz S.e s δ
          (∑ l, SchwartzMap.smulLeftCLM ℂ (S.IsubNbar j l) (Ψ l))) +
        SchwartzMap.smulLeftCLM ℂ (S.bcoef k) (tanBesselSchwartz S.e s δ
          (∑ l, SchwartzMap.smulLeftCLM ℂ (S.coeffC l) (Ψ l))) := by
  simp [k2TcCl, k2MatS, k2LamS, k2SmulS, k2DotS]

/-- v2 line 214 literally. -/
theorem k2d_TtCl_apply (S : ShearData n) (s δ : ℝ) (α : Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2TtCl S s δ α k =
      ∑ j, SchwartzMap.smulLeftCLM ℂ (S.IsubNbar k j) (tanBesselSchwartz S.e s δ
          (∑ l, SchwartzMap.smulLeftCLM ℂ (S.IsubNbar j l) (α l))) +
        SchwartzMap.smulLeftCLM ℂ (fun x => star (S.coeffC k x)) (tanBesselSchwartz S.e s δ
          (∑ l, SchwartzMap.smulLeftCLM ℂ (S.beta l) (α l))) := by
  simp [k2TtCl, k2MatS, k2LamS, k2SmulS, k2DotS]

/-- v2 line 215 literally. -/
theorem k2d_EcCl_apply (S : ShearData n) (s δ : ℝ) (Ψ : Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2EcCl S s δ Ψ k =
      ∑ l, k2Tau0 S.e s δ (S.bcoef k) (S.coeffC l) (fun _ => 1) (Ψ l) +
        ∑ j, ∑ l, k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x)) (fun _ => 1)
          (Ψ l) := by
  simp only [k2EcCl, ContinuousLinearMap.pi_apply, add_apply,
    sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- v2 line 216 literally. -/
theorem k2d_EtCl_apply (S : ShearData n) (s δ : ℝ) (α : Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2EtCl S s δ α k =
      ∑ l, k2Tau0 S.e s δ (fun x => star (S.coeffC k x)) (S.beta l) (fun _ => 1) (α l) +
        ∑ j, ∑ l, k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x)) (fun _ => 1)
          (α l) := by
  simp only [k2EtCl, ContinuousLinearMap.pi_apply, add_apply,
    sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- v2 line 219: `γ(Θ) = T̃^t_cl (c⌟Θ) − c⌟(Λ_S Θ)`. -/
theorem k2d_gammaS_apply (S : ShearData n) (s δ : ℝ) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) :
    k2GammaS S s δ Θ = k2TtCl S s δ (k2ContrS S.coeffC Θ) -
      k2ContrS S.coeffC (k2LamS2 S.e s δ Θ) := rfl

/-- v2 line 219: `Θ'(Θ) = Λ_S Θ + b ∧ γ(Θ)`. -/
theorem k2d_thetaPrimeS_apply (S : ShearData n) (s δ : ℝ) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) :
    k2ThetaPrimeS S s δ Θ = k2LamS2 S.e s δ Θ + k2WedgeS S.bcoef (k2GammaS S s δ Θ) := rfl

end CConvexGromov.Standard.KohnNirenberg
