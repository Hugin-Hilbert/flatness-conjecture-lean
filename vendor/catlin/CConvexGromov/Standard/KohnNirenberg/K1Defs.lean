import CConvexGromov.Standard.KohnNirenberg.WeakDeriv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Distribution.FourierMultiplier

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Shared definitions for the boundary estimate of Theorem 18.27

Used by the nodes 18.27.10–17 and 18.27.25 and by the later nodes 18.27.18–26.

`Cn n` carries the real inner product `inner ℝ x y = Re ⟪x, y⟫_ℂ` (`real_inner_cn`). Fourier
transforms are Mathlib's `𝓕` on `L2Fn n` (kernel `e^{-2πi⟨x,ξ⟩}`, no `2π` in the weights), so a
derivative `∂_a` becomes the factor `2πi⟨a, ξ⟩` (node 18.27.9).

* `tanPart e ξ = ξ - ⟨ξ, e⟩ e`: the tangential part of `ξ` for a real unit vector `e`;
 `tanWeight e s ξ = (1 + ‖ξ'‖²)^s`, `tanNormSq e s w = |||w|||_s² = ∫ (1+|ξ'|²)^s |ŵ|²` (`ℝ≥0∞`).
 Compare `sobolevWeight s 0 ξ = (1 + ‖ξ‖²)^s` and `sobolevNormSqFn s 0`.
* `mulLinf m`: multiplication by `m ∈ L^∞` on `L²` (the zero operator if `m ∉ L^∞`);
 `fourierMult m = 𝓕⁻¹ ∘ mulLinf m ∘ 𝓕`: the Fourier multiplier with symbol `m`.
* `tanSymbol e s δ ξ = (1 + |ξ'|²)^{s/2} (1 + δ(1 + |ξ'|²))^{-1/2}` and `tanBessel e s δ = Λ_δ`
 (on `L²`), `tanBesselSchwartz e s δ` (the same multiplier on Schwartz functions);
 `memLp_tanSymbol`: the symbol is in `L^∞` for `s ≤ 1`, `δ > 0`, so `Λ_δ` is not a junk value.
* `tanCommutator e s δ a w = Λ_δ (a w) - a Λ_δ w`; `IsTanCoeff e a`: constant plus a smooth
 `e`-invariant function vanishing for large `|x'|` plus a Schwartz function.
* `slab e A = {y | ⟨y, e⟩ ∈ A}`, `slabMul e A w = 1_{slab e A} · w`.
* `compL2 T w = w ∘ T` for measure-preserving `T` (the zero operator otherwise);
 `halfReflect e b`: the reflection in the hyperplane `{⟨y, e⟩ = b}`.
* `ShearData`: a unit vector `e` and a smooth `e`-invariant `h`, vanishing for large `|x'|`;
 `S.shear x = x - h(x) e` (a homeomorphism with inverse `y ↦ y + h(y) e`);
 `S.push w = w ∘ Φ⁻¹ = C_Φ w`, `S.pull w = w ∘ Φ = C_Φ⁻¹ w`;
 `S.field v = ∂_v + (∂_v h) ∂_e` (`= X_v`); `S.coeffC k = c_k = c⁰_k - ∂̄_k h`.
* `dbarNormalCoeff e k = c⁰_k = ∂̄_k ⟨·, e⟩`, `tanDbar e k = P⁰_k = ∂̄_k - c⁰_k ∂_e`, written as a
 constant-coefficient combination of the tangential directions `(e_k)'`, `(i e_k)'`.
* `GraphChart D p`: shear data with `h p = 0` and `D ∩ B(p, r) = {⟨x - p, e⟩ < h(x)} ∩ B(p, r)`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace ContDiff SchwartzMap

variable {n : ℕ}

/-! ### Tangential frequencies and the tangential norm -/

/-- The tangential part `ξ' = ξ - ⟨ξ, e⟩ e` (the orthogonal projection onto `e^⊥` when
`‖e‖ = 1`). -/
noncomputable def tanPart (e ξ : Cn n) : Cn n := ξ - inner ℝ ξ e • e

/-- The tangential weight `(1 + |ξ'|²)^s`. -/
noncomputable def tanWeight (e : Cn n) (s : ℝ) (ξ : Cn n) : ℝ :=
  (1 + ‖tanPart e ξ‖ ^ 2) ^ s

/-- The tangential Sobolev norm squared `|||w|||_s² = ∫ (1 + |ξ'|²)^s |ŵ(ξ)|² dξ` (possibly `∞`). -/
noncomputable def tanNormSq (e : Cn n) (s : ℝ) (w : L2Fn n) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (tanWeight e s ξ) * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2

/-! ### Multiplication operators and Fourier multipliers on `L²` -/

/-- Multiplication by an essentially bounded function `m` as an operator on `L²`
(the zero operator if `m ∉ L^∞`). -/
noncomputable def mulLinf (m : Cn n → ℂ) : L2Fn n →L[ℂ] L2Fn n :=
  open Classical in
  if hm : MemLp m ∞ volume then
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (hm.toLp m)
  else 0

/-- The Fourier multiplier `𝓕⁻¹ (m · 𝓕 w)` on `L²` with an `L^∞` symbol `m`. -/
noncomputable def fourierMult (m : Cn n → ℂ) : L2Fn n →L[ℂ] L2Fn n :=
  (Lp.fourierTransformₗᵢ (Cn n) ℂ).symm.toLinearIsometry.toContinuousLinearMap ∘L mulLinf m ∘L
    (Lp.fourierTransformₗᵢ (Cn n) ℂ).toLinearIsometry.toContinuousLinearMap

/-- The symbol `m_δ(ξ) = (1 + |ξ'|²)^{s/2} (1 + δ (1 + |ξ'|²))^{-1/2}`. -/
noncomputable def tanSymbol (e : Cn n) (s δ : ℝ) (ξ : Cn n) : ℝ :=
  (1 + ‖tanPart e ξ‖ ^ 2) ^ (s / 2) * (1 + δ * (1 + ‖tanPart e ξ‖ ^ 2)) ^ (-(1 / 2 : ℝ))

/-- The regularised tangential Bessel operator `Λ_δ = 𝓕⁻¹ m_δ 𝓕` on `L²`. -/
noncomputable def tanBessel (e : Cn n) (s δ : ℝ) : L2Fn n →L[ℂ] L2Fn n :=
  fourierMult fun ξ => (tanSymbol e s δ ξ : ℂ)

/-- The same Fourier multiplier on Schwartz functions. -/
noncomputable def tanBesselSchwartz (e : Cn n) (s δ : ℝ) : 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ fun ξ => (tanSymbol e s δ ξ : ℂ)

/-- The commutator `[Λ_δ, a] w = Λ_δ (a w) - a Λ_δ w`. -/
noncomputable def tanCommutator (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (w : L2Fn n) : L2Fn n :=
  tanBessel e s δ (mulFn a w) - mulFn a (tanBessel e s δ w)

/-- Coefficients for the commutator estimate: `a = a₀ + a₁ + a₂` with `a₀` constant, `a₁` smooth,
invariant along `e` and vanishing for large `|x'|` (compact support modulo `ℝ e`), and `a₂`
Schwartz. -/
def IsTanCoeff (e : Cn n) (a : Cn n → ℂ) : Prop :=
  ∃ (a₀ : ℂ) (a₁ : Cn n → ℂ) (a₂ : 𝓢(Cn n, ℂ)), ContDiff ℝ ∞ a₁ ∧
    (∀ (x : Cn n) (t : ℝ), a₁ (x + t • e) = a₁ x) ∧
    (∃ R : ℝ, ∀ x, R ≤ ‖tanPart e x‖ → a₁ x = 0) ∧
    ∀ x, a x = a₀ + a₁ x + a₂ x

/-! ### Slabs, composition, reflection -/

/-- The slab `{y | ⟨y, e⟩ ∈ A}`. -/
def slab (e : Cn n) (A : Set ℝ) : Set (Cn n) := {y | inner ℝ y e ∈ A}

/-- Multiplication by the indicator of a slab. -/
noncomputable def slabMul (e : Cn n) (A : Set ℝ) (w : L2Fn n) : L2Fn n :=
  mulFn ((slab e A).indicator fun _ => (1 : ℂ)) w

/-- Composition `w ↦ w ∘ T` on `L²` for a measure-preserving `T` (the zero operator otherwise). -/
noncomputable def compL2 (T : Cn n → Cn n) : L2Fn n →L[ℂ] L2Fn n :=
  open Classical in
  if hT : MeasurePreserving T volume volume then
    (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap
  else 0

/-- The reflection `y ↦ y - 2(⟨y, e⟩ - b) e` in the hyperplane `{⟨y, e⟩ = b}`. -/
noncomputable def halfReflect (e : Cn n) (b : ℝ) (y : Cn n) : Cn n :=
  y - (2 * (inner ℝ y e - b)) • e

/-! ### The shear chart -/

/-- Data of a shear: a real unit vector `e` and a smooth function `h`, invariant along `e` and
vanishing for large `|x'|` (compact support modulo `ℝ e`). -/
structure ShearData (n : ℕ) where
  e : Cn n
  h : Cn n → ℝ
  norm_e : ‖e‖ = 1
  smooth : ContDiff ℝ ∞ h
  invariant : ∀ (x : Cn n) (t : ℝ), h (x + t • e) = h x
  tanSupport : ∃ R : ℝ, ∀ x, R ≤ ‖tanPart e x‖ → h x = 0

namespace ShearData

lemma h_sub_smul (S : ShearData n) (x : Cn n) (t : ℝ) : S.h (x - t • S.e) = S.h x := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact S.invariant x (-t)

/-- The shear `Φ(x) = x - h(x) e`, with inverse `y ↦ y + h(y) e`. -/
noncomputable def shear (S : ShearData n) : Cn n ≃ₜ Cn n where
  toFun x := x - S.h x • S.e
  invFun y := y + S.h y • S.e
  left_inv x := by
    simp only
    rw [S.h_sub_smul, sub_add_cancel]
  right_inv y := by
    simp only
    rw [S.invariant, add_sub_cancel_right]
  continuous_toFun := continuous_id.sub (S.smooth.continuous.smul continuous_const)
  continuous_invFun := continuous_id.add (S.smooth.continuous.smul continuous_const)

@[simp] lemma shear_apply (S : ShearData n) (x : Cn n) : S.shear x = x - S.h x • S.e := rfl

@[simp] lemma shear_symm_apply (S : ShearData n) (y : Cn n) :
    S.shear.symm y = y + S.h y • S.e := rfl

/-- `C_Φ w = w ∘ Φ⁻¹`. -/
noncomputable def push (S : ShearData n) : L2Fn n →L[ℂ] L2Fn n := compL2 S.shear.symm

/-- `C_Φ⁻¹ w = w ∘ Φ`. -/
noncomputable def pull (S : ShearData n) : L2Fn n →L[ℂ] L2Fn n := compL2 S.shear

/-- The vector field `X_v = ∂_v + (∂_v h) ∂_e` (so that `X_v (U ∘ Φ) = (∂_v U) ∘ Φ`). -/
noncomputable def field (S : ShearData n) (v : Cn n) (u : Cn n → ℂ) (x : Cn n) : ℂ :=
  fderiv ℝ u x v + (fderiv ℝ S.h x v : ℂ) * fderiv ℝ u x S.e

end ShearData

/-- `c⁰_k = ∂̄_k ⟨·, e⟩ = ½ (⟨e_k, e⟩ + i ⟨i e_k, e⟩)`. -/
noncomputable def dbarNormalCoeff (e : Cn n) (k : Fin n) : ℂ :=
  (1 / 2 : ℂ) * ((inner ℝ (EuclideanSpace.single k (1 : ℂ)) e : ℂ) +
    Complex.I * (inner ℝ (EuclideanSpace.single k Complex.I) e : ℂ))

/-- The tangential part `P⁰_k = ∂̄_k - c⁰_k ∂_e = ½ (∂_{(e_k)'} + i ∂_{(i e_k)'})` of `∂̄_k`: a
constant-coefficient combination of derivatives in directions orthogonal to `e`. -/
noncomputable def tanDbar (e : Cn n) (k : Fin n) (U : Cn n → ℂ) (y : Cn n) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ U y (tanPart e (EuclideanSpace.single k 1)) +
    Complex.I * fderiv ℝ U y (tanPart e (EuclideanSpace.single k Complex.I)))

/-- The coefficient `c_k = ∂̄_k (⟨·, e⟩ - h) = c⁰_k - ∂̄_k h` of `∂_e` in `∂̄_k = P_k + c_k ∂_e`. -/
noncomputable def ShearData.coeffC (S : ShearData n) (k : Fin n) (x : Cn n) : ℂ :=
  dbarNormalCoeff S.e k - dbarPartial k (fun y => (S.h y : ℂ)) x

/-- A smooth graph chart of `D` at `p`: `h(p) = 0` and, on `B(p, r)`, `D = {⟨x - p, e⟩ < h(x)}`. -/
structure GraphChart (D : Set (Cn n)) (p : Cn n) extends ShearData n where
  r : ℝ
  r_pos : 0 < r
  h_p : h p = 0
  mem_iff : ∀ x ∈ Metric.ball p r, x ∈ D ↔ inner ℝ (x - p) e < h x

/-! ### Basic facts proved here -/

lemma continuous_tanPart (e : Cn n) : Continuous (tanPart e) := by
  unfold tanPart
  fun_prop

lemma tanSymbol_nonneg (e : Cn n) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (ξ : Cn n) :
    0 ≤ tanSymbol e s δ ξ := by
  unfold tanSymbol
  have h1 : (0 : ℝ) ≤ 1 + ‖tanPart e ξ‖ ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ 1 + δ * (1 + ‖tanPart e ξ‖ ^ 2) := by positivity
  exact mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _)

lemma tanSymbol_le (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (ξ : Cn n) :
    tanSymbol e s δ ξ ≤ δ ^ (-(1 / 2 : ℝ)) := by
  unfold tanSymbol
  set t : ℝ := 1 + ‖tanPart e ξ‖ ^ 2 with ht
  have ht1 : 1 ≤ t := by rw [ht]; nlinarith [sq_nonneg ‖tanPart e ξ‖]
  set u : ℝ := 1 + δ * t with hu
  have hu0 : 0 < u := by positivity
  have htu : t ≤ u / δ := by
    rw [le_div_iff₀ hδ, hu]; nlinarith
  have e1 : t ^ (s / 2) ≤ t ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have e2 : t ^ (1 / 2 : ℝ) ≤ (u / δ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) htu (by norm_num)
  have e3 : (u / δ) ^ (1 / 2 : ℝ) = u ^ (1 / 2 : ℝ) * δ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.div_rpow hu0.le hδ.le, Real.rpow_neg hδ.le, div_eq_mul_inv]
  have e4 : u ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hu0]; norm_num
  have hpos : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
  calc t ^ (s / 2) * u ^ (-(1 / 2 : ℝ))
      ≤ (u ^ (1 / 2 : ℝ) * δ ^ (-(1 / 2 : ℝ))) * u ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (e1.trans (e2.trans e3.le)) hpos
    _ = δ ^ (-(1 / 2 : ℝ)) := by
        rw [mul_comm (u ^ (1 / 2 : ℝ)), mul_assoc, e4, mul_one]

lemma measurable_tanSymbol (e : Cn n) (s δ : ℝ) : Measurable (tanSymbol e s δ) := by
  have hc : Continuous fun ξ : Cn n => 1 + ‖tanPart e ξ‖ ^ 2 :=
    continuous_const.add ((continuous_tanPart e).norm.pow 2)
  unfold tanSymbol
  exact (hc.measurable.pow_const _).mul
    ((continuous_const.add (continuous_const.mul hc)).measurable.pow_const _)

/-- For `s ≤ 1` and `δ > 0` the symbol `m_δ` is bounded by `δ^{-1/2}`, so `Λ_δ` is the genuine
Fourier multiplier (not the junk value of `mulLinf`). -/
theorem memLp_tanSymbol (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) :
    MemLp (fun ξ => (tanSymbol e s δ ξ : ℂ)) ∞ volume := by
  refine memLp_top_of_bound
    (Complex.measurable_ofReal.comp (measurable_tanSymbol e s δ)).aestronglyMeasurable
    (δ ^ (-(1 / 2 : ℝ))) (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (tanSymbol_nonneg e s hδ.le ξ)]
  exact tanSymbol_le e hs1 hδ ξ

/-- The Fourier transform of a Fourier multiplier with an `L^∞` symbol. -/
theorem fourier_fourierMult {m : Cn n → ℂ} (hm : MemLp m ∞ volume) (w : L2Fn n) :
    ((𝓕 (fourierMult m w) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ => m ξ * ((𝓕 w : L2Fn n) : Cn n → ℂ) ξ := by
  have h1 : (𝓕 (fourierMult m w) : L2Fn n) = mulLinf m (𝓕 w) := by
    change Lp.fourierTransformₗᵢ (Cn n) ℂ ((Lp.fourierTransformₗᵢ (Cn n) ℂ).symm
      (mulLinf m (Lp.fourierTransformₗᵢ (Cn n) ℂ w))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [h1]
  unfold mulLinf
  simp only [hm, ↓reduceDIte]
  filter_upwards [ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.mul ℂ ℂ) (r := 2)
    (hm.toLp m) (𝓕 w : L2Fn n), hm.coeFn_toLp] with ξ h2 h3
  rw [ContinuousLinearMap.holderL_apply_apply, h2, ContinuousLinearMap.mul_apply', h3]

end CConvexGromov.Standard.KohnNirenberg
