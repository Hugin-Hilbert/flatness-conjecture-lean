import CConvexGromov.Standard.KohnNirenberg.K11Shear
import CConvexGromov.Standard.KohnNirenberg.K13Gagliardo
import CConvexGromov.Standard.KohnNirenberg.K16Slab

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The algebra of the shear chart on `L²` (library file for the hard block of Theorem 18.27)

For shear data `S` with `Φ = S.shear` (`Φ x = x - h(x) e`, `Φ⁻¹ y = y + h(y) e`):

* `push w =ᵐ w ∘ Φ⁻¹`, `pull w =ᵐ w ∘ Φ`; norms, inner products, `push`/`pull` adjoint to each
 other (`k2sh_coeFn_push`, …, `k2sh_inner_push_left`).
* change of variables `∫ g (Φ x) = ∫ g`, the bilinear pairing and its mixed and test-function
 forms (`k2sh_integral_push_mul`: `∫ (push u) φ = ∫ u (φ ∘ Φ)` for every `φ`).
* `push`/`pull` commute with `star` and turn `mulFn a` into `mulFn (a ∘ Φ⁻¹)`, `mulFn (a ∘ Φ)`
 (for every `a`, no boundedness needed); for `e`-invariant `a` they commute with `mulFn a`.
* test functions: `φ ↦ φ ∘ Φ`, `φ ↦ φ ∘ Φ⁻¹` preserve smoothness, compact support, and
 `tsupport (φ ∘ Ψ) = Ψ ⁻¹' tsupport φ`; `IsTestFn U (ψ ∘ Φ) ↔ IsTestFn (Φ '' U) ψ`.
* supports: `w` vanishes a.e. off `U` iff `push w` vanishes a.e. off `Φ '' U`.
* graph charts: `Φ '' (D ∩ K) = {⟨y - p, e⟩ < 0} ∩ Φ '' K` for `K ⊆ B(p, r)`, and the support
 statements derived from it.
* derivatives: `c_k ∘ Φ = c_k = c_k ∘ Φ⁻¹`, `∂̄_k` and `∂_k` of `U ∘ Φ` in the variable `y = Φ x`
 (`tanDz e k = ½ (∂_{(e_k)'} - i ∂_{(i e_k)'})` is the tangential part of `∂/∂z_k`), and the
 transported integrals `∫ u ∂̄_k(ψ ∘ Φ) = ∫ (push u) (P⁰_k ψ + c_k ∂_e ψ)`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-! ### Composition with a volume preserving homeomorphism -/

/-- Composition commutes with complex conjugation. -/
theorem k2sh_compL2_star {T : Cn n → Cn n} (hT : MeasurePreserving T volume volume)
    (w : L2Fn n) : compL2 T (star w) = star (compL2 T w) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_compL2 hT (star w),
    hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star w),
    Lp.coeFn_star (compL2 T w), coeFn_compL2 hT w] with x h1 h2 h3 h4
  rw [h1, h3, Pi.star_apply, h4]
  exact h2

/-- Composition turns multiplication by `a` into multiplication by `a ∘ Ψ`; no hypothesis on `a`
(both sides are the junk value `0` exactly when `a w ∉ L²`). -/
theorem k2sh_compL2_mulFn (Ψ : Cn n ≃ₜ Cn n) (hΨ : MeasurePreserving Ψ volume volume)
    (hΨ' : MeasurePreserving Ψ.symm volume volume) (a : Cn n → ℂ) (w : L2Fn n) :
    compL2 Ψ (mulFn a w) = mulFn (a ∘ Ψ) (compL2 Ψ w) := by
  have key : (fun x => (a ∘ Ψ) x * (compL2 Ψ w : Cn n → ℂ) x) =ᵐ[volume]
      (fun x => a x * (w : Cn n → ℂ) x) ∘ Ψ := by
    filter_upwards [coeFn_compL2 hΨ w] with x hx
    simp only [Function.comp_apply, hx]
  by_cases h : MemLp (fun x => a x * (w : Cn n → ℂ) x) 2 volume
  · have h2 : MemLp (fun x => (a ∘ Ψ) x * (compL2 Ψ w : Cn n → ℂ) x) 2 volume :=
      (h.comp_measurePreserving hΨ).ae_eq key.symm
    simp only [mulFn, h, h2, ↓reduceDIte]
    refine Lp.ext ?_
    filter_upwards [coeFn_compL2 hΨ (h.toLp _),
      hΨ.quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp, h2.coeFn_toLp, key]
      with x h3 h4 h5 h6
    rw [h3, h5, h6]
    exact h4
  · have h2 : ¬ MemLp (fun x => (a ∘ Ψ) x * (compL2 Ψ w : Cn n → ℂ) x) 2 volume := by
      intro h2
      apply h
      have h3 := (h2.ae_eq key).comp_measurePreserving hΨ'
      refine h3.ae_eq (Filter.Eventually.of_forall fun y => ?_)
      simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    simp only [mulFn, h, h2, ↓reduceDIte, map_zero]

/-- Composition with `Ψ` maps functions vanishing a.e. off `U` to functions vanishing a.e. off
`Ψ ⁻¹' U` (no measurability of `U` needed). -/
theorem k2sh_compL2_ae_zero (Ψ : Cn n ≃ₜ Cn n) (hΨ : MeasurePreserving Ψ volume volume)
    {U : Set (Cn n)} {w : L2Fn n} (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0) :
    (compL2 Ψ w : Cn n → ℂ) =ᵐ[volume.restrict (Ψ ⁻¹' U)ᶜ] 0 := by
  have h1 := (hΨ.restrict_preimage_emb Ψ.measurableEmbedding Uᶜ).quasiMeasurePreserving.ae_eq_comp
    hw
  rw [Set.preimage_compl] at h1
  filter_upwards [ae_restrict_of_ae (coeFn_compL2 hΨ w), h1] with x hx h1x
  rw [hx]
  exact h1x

/-- `tsupport (φ ∘ Ψ) = Ψ ⁻¹' tsupport φ` for a homeomorphism `Ψ`. -/
theorem k2sh_tsupport_comp_homeomorph {M : Type*} [Zero M] (Ψ : Cn n ≃ₜ Cn n) (φ : Cn n → M) :
    tsupport (φ ∘ Ψ) = Ψ ⁻¹' tsupport φ := by
  simp only [tsupport, Function.support_comp_eq_preimage, Homeomorph.preimage_closure]

/-- The tangential part `P̄⁰_k = ∂_k - conj(c⁰_k) ∂_e = ½ (∂_{(e_k)'} - i ∂_{(i e_k)'})` of
`∂/∂z_k` (compare `tanDbar`). -/
noncomputable def tanDz (e : Cn n) (k : Fin n) (U : Cn n → ℂ) (y : Cn n) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ U y (tanPart e (EuclideanSpace.single k 1)) -
    Complex.I * fderiv ℝ U y (tanPart e (EuclideanSpace.single k Complex.I)))

/-- `∂̄_k = P⁰_k + c⁰_k ∂_e` (any `e`, any `U`). -/
theorem k2sh_dbarPartial_eq_tanDbar (e : Cn n) (k : Fin n) (U : Cn n → ℂ) (y : Cn n) :
    dbarPartial k U y = tanDbar e k U y + dbarNormalCoeff e k * fderiv ℝ U y e := by
  simp only [dbarPartial, tanDbar, dbarNormalCoeff, tanPart, map_sub, map_smul,
    Complex.real_smul]
  ring

/-- `∂_k = P̄⁰_k + conj(c⁰_k) ∂_e` (any `e`, any `U`). -/
theorem k2sh_dPartial_eq_tanDz (e : Cn n) (k : Fin n) (U : Cn n → ℂ) (y : Cn n) :
    dPartial k U y = tanDz e k U y + star (dbarNormalCoeff e k) * fderiv ℝ U y e := by
  simp only [dPartial, tanDz, dbarNormalCoeff, tanPart, map_sub, map_smul, Complex.real_smul,
    Complex.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one,
    map_ofNat]
  ring

namespace ShearData

variable (S : ShearData n)

/-! ### Pointwise form, norms, inner products -/

theorem k2sh_coeFn_push (w : L2Fn n) :
    (S.push w : Cn n → ℂ) =ᵐ[volume] (w : Cn n → ℂ) ∘ S.shear.symm :=
  coeFn_compL2 S.k11_measurePreserving_shear_symm w

theorem k2sh_coeFn_pull (w : L2Fn n) :
    (S.pull w : Cn n → ℂ) =ᵐ[volume] (w : Cn n → ℂ) ∘ S.shear :=
  coeFn_compL2 S.k11_measurePreserving_shear w

theorem k2sh_norm_push (w : L2Fn n) : ‖S.push w‖ = ‖w‖ :=
  norm_compL2 S.k11_measurePreserving_shear_symm w

theorem k2sh_norm_pull (w : L2Fn n) : ‖S.pull w‖ = ‖w‖ :=
  norm_compL2 S.k11_measurePreserving_shear w

theorem k2sh_inner_pull (v w : L2Fn n) : ⟪S.pull v, S.pull w⟫_ℂ = ⟪v, w⟫_ℂ := by
  simp only [ShearData.pull, compL2, S.k11_measurePreserving_shear, ↓reduceDIte,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.inner_map_map]

/-- `push` and `pull` are adjoint (they are mutually inverse unitaries). -/
theorem k2sh_inner_push_left (u v : L2Fn n) : ⟪S.push u, v⟫_ℂ = ⟪u, S.pull v⟫_ℂ := by
  conv_lhs => rw [← S.k11_push_pull v]
  exact S.k11_inner_push u (S.pull v)

theorem k2sh_inner_pull_left (u v : L2Fn n) : ⟪S.pull u, v⟫_ℂ = ⟪u, S.push v⟫_ℂ := by
  conv_lhs => rw [← S.k11_pull_push v]
  exact S.k2sh_inner_pull u (S.push v)

/-! ### Change of variables and the bilinear pairing -/

theorem k2sh_integral_comp_shear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Cn n → E) : ∫ x, g (S.shear x) = ∫ y, g y :=
  S.k11_measurePreserving_shear.integral_comp S.shear.measurableEmbedding g

theorem k2sh_integral_comp_shear_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Cn n → E) : ∫ y, g (S.shear.symm y) = ∫ x, g x :=
  S.k11_measurePreserving_shear_symm.integral_comp S.shear.symm.measurableEmbedding g

/-- `∫ (push u) φ = ∫ u (φ ∘ Φ)` for every `φ` (in particular test functions and bounded
functions; integrability plays no role). -/
theorem k2sh_integral_push_mul (u : L2Fn n) (φ : Cn n → ℂ) :
    ∫ y, (S.push u : Cn n → ℂ) y * φ y = ∫ x, (u : Cn n → ℂ) x * φ (S.shear x) := by
  rw [← S.k2sh_integral_comp_shear_symm (fun x => (u : Cn n → ℂ) x * φ (S.shear x))]
  refine integral_congr_ae ?_
  filter_upwards [S.k2sh_coeFn_push u] with y hy
  simp only [hy, Function.comp_apply, Homeomorph.apply_symm_apply]

/-- `∫ (pull u) φ = ∫ u (φ ∘ Φ⁻¹)` for every `φ`. -/
theorem k2sh_integral_pull_mul (u : L2Fn n) (φ : Cn n → ℂ) :
    ∫ x, (S.pull u : Cn n → ℂ) x * φ x = ∫ y, (u : Cn n → ℂ) y * φ (S.shear.symm y) := by
  rw [← S.k2sh_integral_comp_shear (fun y => (u : Cn n → ℂ) y * φ (S.shear.symm y))]
  refine integral_congr_ae ?_
  filter_upwards [S.k2sh_coeFn_pull u] with x hx
  simp only [hx, Function.comp_apply, Homeomorph.symm_apply_apply]

theorem k2sh_integral_push_mul_push (u v : L2Fn n) :
    ∫ y, (S.push u : Cn n → ℂ) y * (S.push v : Cn n → ℂ) y =
      ∫ x, (u : Cn n → ℂ) x * (v : Cn n → ℂ) x := by
  rw [← S.k2sh_integral_comp_shear_symm (fun x => (u : Cn n → ℂ) x * (v : Cn n → ℂ) x)]
  refine integral_congr_ae ?_
  filter_upwards [S.k2sh_coeFn_push u, S.k2sh_coeFn_push v] with y hu hv
  simp only [hu, hv, Function.comp_apply]

theorem k2sh_integral_pull_mul_pull (u v : L2Fn n) :
    ∫ x, (S.pull u : Cn n → ℂ) x * (S.pull v : Cn n → ℂ) x =
      ∫ y, (u : Cn n → ℂ) y * (v : Cn n → ℂ) y := by
  rw [← S.k2sh_integral_comp_shear (fun y => (u : Cn n → ℂ) y * (v : Cn n → ℂ) y)]
  refine integral_congr_ae ?_
  filter_upwards [S.k2sh_coeFn_pull u, S.k2sh_coeFn_pull v] with x hu hv
  simp only [hu, hv, Function.comp_apply]

/-- Mixed form: `push` and `pull` are transposes of each other for the bilinear pairing. -/
theorem k2sh_integral_push_mul_eq (u v : L2Fn n) :
    ∫ y, (S.push u : Cn n → ℂ) y * (v : Cn n → ℂ) y =
      ∫ x, (u : Cn n → ℂ) x * (S.pull v : Cn n → ℂ) x := by
  rw [S.k2sh_integral_push_mul]
  refine integral_congr_ae ?_
  filter_upwards [S.k2sh_coeFn_pull v] with x hx
  simp only [hx, Function.comp_apply]

/-! ### Conjugation and multiplication -/

theorem k2sh_push_star (w : L2Fn n) : S.push (star w) = star (S.push w) :=
  k2sh_compL2_star S.k11_measurePreserving_shear_symm w

theorem k2sh_pull_star (w : L2Fn n) : S.pull (star w) = star (S.pull w) :=
  k2sh_compL2_star S.k11_measurePreserving_shear w

/-- `push (a w) = (a ∘ Φ⁻¹) push w`, for every `a : ℂⁿ → ℂ`. -/
theorem k2sh_push_mulFn (a : Cn n → ℂ) (w : L2Fn n) :
    S.push (mulFn a w) = mulFn (a ∘ S.shear.symm) (S.push w) := by
  have h := k2sh_compL2_mulFn S.shear.symm S.k11_measurePreserving_shear_symm
    (by rw [Homeomorph.symm_symm]; exact S.k11_measurePreserving_shear) a w
  exact h

/-- `pull (a w) = (a ∘ Φ) pull w`, for every `a : ℂⁿ → ℂ`. -/
theorem k2sh_pull_mulFn (a : Cn n → ℂ) (w : L2Fn n) :
    S.pull (mulFn a w) = mulFn (a ∘ S.shear) (S.pull w) :=
  k2sh_compL2_mulFn S.shear S.k11_measurePreserving_shear S.k11_measurePreserving_shear_symm a w

theorem k2sh_comp_shear_of_invariant {α : Type*} {a : Cn n → α}
    (ha : ∀ (x : Cn n) (t : ℝ), a (x + t • S.e) = a x) : a ∘ S.shear = a := by
  funext x
  rw [Function.comp_apply, shear_apply, sub_eq_add_neg, ← neg_smul, ha]

theorem k2sh_comp_shear_symm_of_invariant {α : Type*} {a : Cn n → α}
    (ha : ∀ (x : Cn n) (t : ℝ), a (x + t • S.e) = a x) : a ∘ S.shear.symm = a := by
  funext y
  rw [Function.comp_apply, shear_symm_apply, ha]

/-- For `e`-invariant `a`, `push` commutes with multiplication by `a`. -/
theorem k2sh_push_mulFn_of_invariant {a : Cn n → ℂ}
    (ha : ∀ (x : Cn n) (t : ℝ), a (x + t • S.e) = a x) (w : L2Fn n) :
    S.push (mulFn a w) = mulFn a (S.push w) := by
  rw [S.k2sh_push_mulFn, S.k2sh_comp_shear_symm_of_invariant ha]

/-- For `e`-invariant `a`, `pull` commutes with multiplication by `a`. -/
theorem k2sh_pull_mulFn_of_invariant {a : Cn n → ℂ}
    (ha : ∀ (x : Cn n) (t : ℝ), a (x + t • S.e) = a x) (w : L2Fn n) :
    S.pull (mulFn a w) = mulFn a (S.pull w) := by
  rw [S.k2sh_pull_mulFn, S.k2sh_comp_shear_of_invariant ha]

/-! ### Test functions -/

theorem k2sh_contDiff_comp_shear {m : WithTop ℕ∞} (hm : m ≤ ∞) {φ : Cn n → ℂ}
    (hφ : ContDiff ℝ m φ) : ContDiff ℝ m (φ ∘ S.shear) :=
  hφ.comp (S.k11_contDiff_shear.of_le hm)

theorem k2sh_contDiff_comp_shear_symm {m : WithTop ℕ∞} (hm : m ≤ ∞) {φ : Cn n → ℂ}
    (hφ : ContDiff ℝ m φ) : ContDiff ℝ m (φ ∘ S.shear.symm) :=
  hφ.comp (S.k11_contDiff_shear_symm.of_le hm)

theorem k2sh_hasCompactSupport_comp_shear {φ : Cn n → ℂ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ S.shear) :=
  hφ.comp_homeomorph S.shear

theorem k2sh_hasCompactSupport_comp_shear_symm {φ : Cn n → ℂ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ S.shear.symm) :=
  hφ.comp_homeomorph S.shear.symm

theorem k2sh_tsupport_comp_shear (φ : Cn n → ℂ) :
    tsupport (φ ∘ S.shear) = S.shear ⁻¹' tsupport φ :=
  k2sh_tsupport_comp_homeomorph S.shear φ

theorem k2sh_tsupport_comp_shear_symm (φ : Cn n → ℂ) :
    tsupport (φ ∘ S.shear.symm) = S.shear '' tsupport φ := by
  rw [k2sh_tsupport_comp_homeomorph, Homeomorph.preimage_symm]

theorem k2sh_isTestFn_comp_shear {U : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn U φ) :
    IsTestFn (S.shear ⁻¹' U) (φ ∘ S.shear) :=
  ⟨S.k2sh_contDiff_comp_shear le_rfl hφ.1, S.k2sh_hasCompactSupport_comp_shear hφ.2.1, by
    rw [k2sh_tsupport_comp_shear]; exact Set.preimage_mono hφ.2.2⟩

theorem k2sh_isTestFn_comp_shear_symm {U : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn U φ) :
    IsTestFn (S.shear '' U) (φ ∘ S.shear.symm) :=
  ⟨S.k2sh_contDiff_comp_shear_symm le_rfl hφ.1, S.k2sh_hasCompactSupport_comp_shear_symm hφ.2.1,
    by rw [k2sh_tsupport_comp_shear_symm]; exact Set.image_mono hφ.2.2⟩

/-- `ψ ↦ ψ ∘ Φ` is a bijection from the test functions on `Φ '' U` onto those on `U`. -/
theorem k2sh_isTestFn_comp_shear_iff {U : Set (Cn n)} {ψ : Cn n → ℂ} :
    IsTestFn U (ψ ∘ S.shear) ↔ IsTestFn (S.shear '' U) ψ := by
  constructor
  · intro h
    have h' := S.k2sh_isTestFn_comp_shear_symm h
    rwa [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id] at h'
  · intro h
    have h' := S.k2sh_isTestFn_comp_shear h
    rwa [Homeomorph.preimage_image] at h'

theorem k2sh_isTestFn_comp_shear_symm_iff {U : Set (Cn n)} {φ : Cn n → ℂ} :
    IsTestFn (S.shear '' U) (φ ∘ S.shear.symm) ↔ IsTestFn U φ := by
  rw [← S.k2sh_isTestFn_comp_shear_iff, Function.comp_assoc, Homeomorph.symm_comp_self,
    Function.comp_id]

/-! ### Supports -/

theorem k2sh_push_ae_zero {U : Set (Cn n)} {w : L2Fn n}
    (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0) :
    (S.push w : Cn n → ℂ) =ᵐ[volume.restrict (S.shear '' U)ᶜ] 0 := by
  have h := k2sh_compL2_ae_zero S.shear.symm S.k11_measurePreserving_shear_symm hw
  rwa [Homeomorph.preimage_symm] at h

theorem k2sh_pull_ae_zero {U : Set (Cn n)} {w : L2Fn n}
    (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0) :
    (S.pull w : Cn n → ℂ) =ᵐ[volume.restrict (S.shear ⁻¹' U)ᶜ] 0 :=
  k2sh_compL2_ae_zero S.shear S.k11_measurePreserving_shear hw

theorem k2sh_push_ae_zero_iff {U : Set (Cn n)} {w : L2Fn n} :
    (S.push w : Cn n → ℂ) =ᵐ[volume.restrict (S.shear '' U)ᶜ] 0 ↔
      (w : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0 := by
  refine ⟨fun h => ?_, S.k2sh_push_ae_zero⟩
  have h' := S.k2sh_pull_ae_zero h
  rwa [S.k11_pull_push, Homeomorph.preimage_image] at h'

theorem k2sh_pull_ae_zero_iff {U : Set (Cn n)} {w : L2Fn n} :
    (S.pull w : Cn n → ℂ) =ᵐ[volume.restrict (S.shear ⁻¹' U)ᶜ] 0 ↔
      (w : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0 := by
  refine ⟨fun h => ?_, S.k2sh_pull_ae_zero⟩
  have h' := S.k2sh_push_ae_zero h
  rwa [S.k11_push_pull, Homeomorph.image_preimage] at h'

/-! ### Graph charts -/

theorem k2sh_graphChart_mem_iff {D : Set (Cn n)} {p : Cn n} (χ : GraphChart D p)
    (hχ : χ.toShearData = S) {x : Cn n} (hx : x ∈ Metric.ball p χ.r) :
    x ∈ D ↔ S.shear x ∈ {y : Cn n | inner ℝ (y - p) S.e < 0} :=
  k11_graphChart_mem_iff S D p χ hχ x hx

theorem k2sh_graphChart_image_inter {D : Set (Cn n)} {p : Cn n} (χ : GraphChart D p)
    (hχ : χ.toShearData = S) {K : Set (Cn n)} (hK : K ⊆ Metric.ball p χ.r) :
    S.shear '' (D ∩ K) = {y : Cn n | inner ℝ (y - p) S.e < 0} ∩ S.shear '' K := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxD, hxK⟩, rfl⟩
    exact ⟨(S.k2sh_graphChart_mem_iff χ hχ (hK hxK)).mp hxD, x, hxK, rfl⟩
  · rintro ⟨hy, x, hxK, rfl⟩
    exact ⟨x, ⟨(S.k2sh_graphChart_mem_iff χ hχ (hK hxK)).mpr hy, hxK⟩, rfl⟩

theorem k2sh_graphChart_image_ball {D : Set (Cn n)} {p : Cn n} (χ : GraphChart D p)
    (hχ : χ.toShearData = S) :
    S.shear '' (D ∩ Metric.ball p χ.r) =
      {y : Cn n | inner ℝ (y - p) S.e < 0} ∩ S.shear '' Metric.ball p χ.r :=
  S.k2sh_graphChart_image_inter χ hχ subset_rfl

theorem k2sh_graphChart_image_diff {D : Set (Cn n)} {p : Cn n} (χ : GraphChart D p)
    (hχ : χ.toShearData = S) {K : Set (Cn n)} (hK : K ⊆ Metric.ball p χ.r) :
    S.shear '' (K \ D) = {y : Cn n | inner ℝ (y - p) S.e < 0}ᶜ ∩ S.shear '' K := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxK, hxD⟩, rfl⟩
    exact ⟨fun h => hxD ((S.k2sh_graphChart_mem_iff χ hχ (hK hxK)).mpr h), x, hxK, rfl⟩
  · rintro ⟨hy, x, hxK, rfl⟩
    exact ⟨x, ⟨hxK, fun h => hy ((S.k2sh_graphChart_mem_iff χ hχ (hK hxK)).mp h)⟩, rfl⟩

theorem k2sh_isOpen_image (U : Set (Cn n)) (hU : IsOpen U) : IsOpen (S.shear '' U) :=
  S.shear.isOpenMap U hU

/-- A function vanishing a.e. off `D ∩ K`, `K ⊆ B(p, r)`, is pushed to a function vanishing a.e.
off `{⟨y - p, e⟩ < 0} ∩ Φ '' K`. -/
theorem k2sh_graphChart_push_ae_zero {D : Set (Cn n)} {p : Cn n} (χ : GraphChart D p)
    (hχ : χ.toShearData = S) {K : Set (Cn n)} (hK : K ⊆ Metric.ball p χ.r) {w : L2Fn n}
    (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict (D ∩ K)ᶜ] 0) :
    (S.push w : Cn n → ℂ) =ᵐ[volume.restrict
      ({y : Cn n | inner ℝ (y - p) S.e < 0} ∩ S.shear '' K)ᶜ] 0 := by
  rw [← S.k2sh_graphChart_image_inter χ hχ hK]
  exact S.k2sh_push_ae_zero hw

/-- Conversely, a function vanishing a.e. off `{⟨y - p, e⟩ < 0} ∩ Φ '' K`, `K ⊆ B(p, r)`, is
pulled back to a function vanishing a.e. off `D ∩ K`. -/
theorem k2sh_graphChart_pull_ae_zero {D : Set (Cn n)} {p : Cn n} (χ : GraphChart D p)
    (hχ : χ.toShearData = S) {K : Set (Cn n)} (hK : K ⊆ Metric.ball p χ.r) {w : L2Fn n}
    (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict
      ({y : Cn n | inner ℝ (y - p) S.e < 0} ∩ S.shear '' K)ᶜ] 0) :
    (S.pull w : Cn n → ℂ) =ᵐ[volume.restrict (D ∩ K)ᶜ] 0 := by
  rw [← S.k2sh_graphChart_image_inter χ hχ hK] at hw
  have h := S.k2sh_pull_ae_zero hw
  rwa [Homeomorph.preimage_image] at h

/-! ### Derivatives in the sheared variable -/

theorem k2sh_coeffC_shear (k : Fin n) (x : Cn n) : S.coeffC k (S.shear x) = S.coeffC k x := by
  rw [shear_apply, sub_eq_add_neg, ← neg_smul, S.k11_coeffC_add]

theorem k2sh_coeffC_shear_symm (k : Fin n) (y : Cn n) :
    S.coeffC k (S.shear.symm y) = S.coeffC k y := by
  rw [shear_symm_apply, S.k11_coeffC_add]

/-- Node 11's chain rule with the coefficient evaluated at `Φ x`. -/
theorem k2sh_dbarPartial_comp_shear (U : Cn n → ℂ) (hU : Differentiable ℝ U) (k : Fin n)
    (x : Cn n) :
    dbarPartial k (U ∘ S.shear) x =
      tanDbar S.e k U (S.shear x) + S.coeffC k (S.shear x) * fderiv ℝ U (S.shear x) S.e := by
  rw [S.k11_dbar_comp U hU, S.k2sh_coeffC_shear]

/-- The chain rule in the sheared variable `y = Φ x`: `∂̄_k (U ∘ Φ) ∘ Φ⁻¹ = Ď_k U`. -/
theorem k2sh_dbarPartial_comp_shear_symm (U : Cn n → ℂ) (hU : Differentiable ℝ U) (k : Fin n)
    (y : Cn n) :
    dbarPartial k (U ∘ S.shear) (S.shear.symm y) =
      tanDbar S.e k U y + S.coeffC k y * fderiv ℝ U y S.e := by
  rw [S.k2sh_dbarPartial_comp_shear U hU, Homeomorph.apply_symm_apply]

/-- The chain rule for `∂/∂z_k`: `∂_k (U ∘ Φ) = (P̄⁰_k U) ∘ Φ + conj(c_k) (∂_e U) ∘ Φ`. -/
theorem k2sh_dPartial_comp_shear (U : Cn n → ℂ) (hU : Differentiable ℝ U) (k : Fin n)
    (x : Cn n) :
    dPartial k (U ∘ S.shear) x =
      tanDz S.e k U (S.shear x) + star (S.coeffC k x) * fderiv ℝ U (S.shear x) S.e := by
  have htan : ∀ w, fderiv ℝ U (S.shear x) (tanPart S.e w) =
      fderiv ℝ U (S.shear x) w - (inner ℝ w S.e : ℂ) * fderiv ℝ U (S.shear x) S.e := by
    intro w
    simp [tanPart, map_sub, Complex.real_smul]
  rw [S.k11_coeffC_eq]
  simp only [dPartial, tanDz, dbarNormalCoeff, S.k11_fderiv_comp_shear U hU, htan,
    Complex.star_def, map_sub, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_div₀,
    map_one, map_ofNat]
  ring

/-- The `∂_k` chain rule in the sheared variable `y = Φ x`. -/
theorem k2sh_dPartial_comp_shear_symm (U : Cn n → ℂ) (hU : Differentiable ℝ U) (k : Fin n)
    (y : Cn n) :
    dPartial k (U ∘ S.shear) (S.shear.symm y) =
      tanDz S.e k U y + star (S.coeffC k y) * fderiv ℝ U y S.e := by
  rw [S.k2sh_dPartial_comp_shear U hU, Homeomorph.apply_symm_apply, S.k2sh_coeffC_shear_symm]

/-- Transport of the `∂̄_k` pairing: `∫ u ∂̄_k(ψ ∘ Φ) = ∫ (push u) (P⁰_k ψ + c_k ∂_e ψ)`. -/
theorem k2sh_integral_mul_dbarPartial_comp (u : L2Fn n) {ψ : Cn n → ℂ}
    (hψ : Differentiable ℝ ψ) (k : Fin n) :
    ∫ x, (u : Cn n → ℂ) x * dbarPartial k (ψ ∘ S.shear) x =
      ∫ y, (S.push u : Cn n → ℂ) y * (tanDbar S.e k ψ y + S.coeffC k y * fderiv ℝ ψ y S.e) := by
  rw [S.k2sh_integral_push_mul]
  simp only [S.k2sh_dbarPartial_comp_shear ψ hψ]

/-- Transport of the `∂_k` pairing: `∫ u ∂_k(ψ ∘ Φ) = ∫ (push u) (P̄⁰_k ψ + conj(c_k) ∂_e ψ)`. -/
theorem k2sh_integral_mul_dPartial_comp (u : L2Fn n) {ψ : Cn n → ℂ}
    (hψ : Differentiable ℝ ψ) (k : Fin n) :
    ∫ x, (u : Cn n → ℂ) x * dPartial k (ψ ∘ S.shear) x =
      ∫ y, (S.push u : Cn n → ℂ) y *
        (tanDz S.e k ψ y + star (S.coeffC k y) * fderiv ℝ ψ y S.e) := by
  rw [S.k2sh_integral_push_mul]
  simp only [S.k2sh_dPartial_comp_shear ψ hψ, S.k2sh_coeffC_shear]

end ShearData

end CConvexGromov.Standard.KohnNirenberg
