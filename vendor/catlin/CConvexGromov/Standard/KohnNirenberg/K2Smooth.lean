-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.KohnNirenberg.K16Slab
import CConvexGromov.Standard.KohnNirenberg.K27Conj

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `Λ_δ` on smooth compactly supported functions, classically (tool T6 of the K0 audit)

For a Schwartz function (in particular a test function) `φ`, the `L²` class `Λ_δ φ` has the smooth
Schwartz representative `tanBesselFn e s δ φ = ⇑(tanBesselSchwartz e s δ φ)`. This file collects
what the blueprint lemma K2.6(b, c, e) and its uses in K2.13–K2.15 need about it, in classical
(pointwise) form.

* `tanBesselFn e s δ φ`: `⇑(tanBesselSchwartz e s δ g)` if `φ = ⇑g` for a Schwartz map `g`, and
 `0` otherwise (no proof terms to carry around). `tanBesselFn_coe`, `tanBesselFn_eq_of_test`.
* Regularity: `contDiff_tanBesselFn`, `exists_schwartz_tanBesselFn`,
 `bounded_iteratedFDeriv_tanBesselFn`, `memLp_tanBesselFn`, `integrable_tanBesselFn`.
* The `L²` class: `tanBessel_ae_eq_tanBesselFn`, `tanBessel_toLp_eq`.
* Derivatives: `fderiv_tanBesselFn`, `dbarPartial_tanBesselFn`, `dPartial_tanBesselFn`,
 `tanDbar_tanBesselFn`.
* Linearity and conjugation: `tanBesselFn_add`, `tanBesselFn_sub`, `tanBesselFn_const_mul`,
 `tanBesselFn_star`.
* Slab supports: `tanBesselFn_eq_zero_of_notMem_slab`, `tsupport_tanBesselFn_subset_slab` and the
 half-space / closed-slab cases.
* Bilinear symmetry: `integral_tanBesselFn_mul`, `integral_tanBessel_mul_test`.
* Cut-offs: `isTestFn_mul_tanBesselFn` and its ingredients.

Each statement comes in a version for Schwartz maps (`_coe`, about `tanBesselFn e s δ ⇑g`) and a
version for test functions (`ContDiff ℝ ∞ φ`, `HasCompactSupport φ`).
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap LineDeriv

variable {n : ℕ}

/-! ### The definition -/

/-- The smooth representative of `Λ_δ φ` for a Schwartz function `φ`:
`⇑(tanBesselSchwartz e s δ g)` when `φ = ⇑g` with `g : 𝓢(Cn n, ℂ)`, and `0` if `φ` is not a
Schwartz function (a junk value never used: every lemma below assumes `φ` Schwartz). -/
noncomputable def tanBesselFn (e : Cn n) (s δ : ℝ) (φ : Cn n → ℂ) : Cn n → ℂ :=
  open Classical in
  if h : ∃ g : 𝓢(Cn n, ℂ), ⇑g = φ then ⇑(tanBesselSchwartz e s δ h.choose) else 0

variable {e : Cn n} {s δ : ℝ}

theorem tanBesselFn_coe (g : 𝓢(Cn n, ℂ)) :
    tanBesselFn e s δ ⇑g = ⇑(tanBesselSchwartz e s δ g) := by
  unfold tanBesselFn
  split_ifs with h
  · rw [DFunLike.coe_injective h.choose_spec]
  · exact absurd ⟨g, rfl⟩ h

/-- A test function is a Schwartz function. -/
theorem k2s_exists_schwartz_of_test {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) : ∃ g : 𝓢(Cn n, ℂ), ⇑g = φ :=
  ⟨hφc.toSchwartzMap hφ, rfl⟩

theorem tanBesselFn_eq_of_test {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    tanBesselFn e s δ φ = ⇑(tanBesselSchwartz e s δ (hφc.toSchwartzMap hφ)) :=
  tanBesselFn_coe (hφc.toSchwartzMap hφ)

/-! ### Regularity -/

theorem exists_schwartz_tanBesselFn_coe (g : 𝓢(Cn n, ℂ)) :
    ∃ g' : 𝓢(Cn n, ℂ), ⇑g' = tanBesselFn e s δ ⇑g :=
  ⟨tanBesselSchwartz e s δ g, (tanBesselFn_coe g).symm⟩

theorem exists_schwartz_tanBesselFn {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∃ g' : 𝓢(Cn n, ℂ), ⇑g' = tanBesselFn e s δ φ := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  exact exists_schwartz_tanBesselFn_coe g

theorem contDiff_tanBesselFn_coe (g : 𝓢(Cn n, ℂ)) : ContDiff ℝ ∞ (tanBesselFn e s δ ⇑g) := by
  rw [tanBesselFn_coe]
  exact (tanBesselSchwartz e s δ g).smooth ⊤

theorem contDiff_tanBesselFn {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (tanBesselFn e s δ φ) := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  exact contDiff_tanBesselFn_coe g

theorem continuous_tanBesselFn_coe (g : 𝓢(Cn n, ℂ)) : Continuous (tanBesselFn e s δ ⇑g) :=
  (contDiff_tanBesselFn_coe g).continuous

theorem continuous_tanBesselFn {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) : Continuous (tanBesselFn e s δ φ) :=
  (contDiff_tanBesselFn hφ hφc).continuous

/-- All derivatives of `Λ_δ φ` are bounded (`k = 0`: `Λ_δ φ` itself is bounded). -/
theorem bounded_iteratedFDeriv_tanBesselFn_coe (g : 𝓢(Cn n, ℂ)) (k : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (tanBesselFn e s δ ⇑g) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (tanBesselSchwartz e s δ g).decay 0 k
  refine ⟨C, fun x => ?_⟩
  have := hC.2 x
  rw [pow_zero, one_mul] at this
  rwa [tanBesselFn_coe]

theorem bounded_iteratedFDeriv_tanBesselFn {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (k : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (tanBesselFn e s δ φ) x‖ ≤ C := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  exact bounded_iteratedFDeriv_tanBesselFn_coe g k

theorem memLp_tanBesselFn_coe (g : 𝓢(Cn n, ℂ)) (p : ℝ≥0∞) :
    MemLp (tanBesselFn e s δ ⇑g) p volume := by
  rw [tanBesselFn_coe]
  exact (tanBesselSchwartz e s δ g).memLp p volume

theorem memLp_tanBesselFn {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (p : ℝ≥0∞) : MemLp (tanBesselFn e s δ φ) p volume := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  exact memLp_tanBesselFn_coe g p

theorem integrable_tanBesselFn_coe (g : 𝓢(Cn n, ℂ)) :
    Integrable (tanBesselFn e s δ ⇑g) volume :=
  memLp_one_iff_integrable.mp (memLp_tanBesselFn_coe g 1)

theorem integrable_tanBesselFn {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) : Integrable (tanBesselFn e s δ φ) volume :=
  memLp_one_iff_integrable.mp (memLp_tanBesselFn hφ hφc 1)

/-! ### The `L²` class -/

/-- If `w ∈ L²` is represented by the Schwartz function `g`, then `Λ_δ w` is represented by
`tanBesselFn e s δ g`. -/
theorem tanBessel_ae_eq_tanBesselFn_coe (hs1 : s ≤ 1) (hδ : 0 < δ) (g : 𝓢(Cn n, ℂ))
    {w : L2Fn n} (hw : (w : Cn n → ℂ) =ᵐ[volume] ⇑g) :
    ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume] tanBesselFn e s δ ⇑g := by
  have hw' : w = g.toLp 2 volume := Lp.ext (hw.trans (g.coeFn_toLp 2 volume).symm)
  rw [hw', k15_schwartz e hs1 hδ g, tanBesselFn_coe]
  exact (tanBesselSchwartz e s δ g).coeFn_toLp 2 volume

/-- If `w ∈ L²` is represented by the test function `φ`, then `Λ_δ w` is represented by
`tanBesselFn e s δ φ`. -/
theorem tanBessel_ae_eq_tanBesselFn (hs1 : s ≤ 1) (hδ : 0 < δ) {φ : Cn n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {w : L2Fn n}
    (hw : (w : Cn n → ℂ) =ᵐ[volume] φ) :
    ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume] tanBesselFn e s δ φ := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  exact tanBessel_ae_eq_tanBesselFn_coe hs1 hδ g hw

/-- `Λ_δ (toLp φ) = toLp (tanBesselFn e s δ φ)` for a test function `φ`. -/
theorem tanBessel_toLp_eq (hs1 : s ≤ 1) (hδ : 0 < δ) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφ2 : MemLp φ 2 volume) :
    tanBessel e s δ (hφ2.toLp φ) =
      (memLp_tanBesselFn (e := e) (s := s) (δ := δ) hφ hφc 2).toLp (tanBesselFn e s δ φ) :=
  Lp.ext ((tanBessel_ae_eq_tanBesselFn hs1 hδ hφ hφc hφ2.coeFn_toLp).trans
    (MemLp.coeFn_toLp _).symm)

/-! ### Derivatives -/

/-- `∂_a (Λ_δ φ) = Λ_δ (∂_a φ)` classically, for every real direction `a`. -/
theorem fderiv_tanBesselFn_coe (hδ : 0 < δ) (g : 𝓢(Cn n, ℂ)) (x a : Cn n) :
    fderiv ℝ (tanBesselFn e s δ ⇑g) x a = tanBesselFn e s δ (fun y => fderiv ℝ g y a) x := by
  have h1 : (fun y => fderiv ℝ g y a) = ⇑(∂_{a} g : 𝓢(Cn n, ℂ)) := rfl
  rw [h1, tanBesselFn_coe, tanBesselFn_coe, k15_lineDeriv e s hδ a g,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]

theorem fderiv_tanBesselFn (hδ : 0 < δ) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (x a : Cn n) :
    fderiv ℝ (tanBesselFn e s δ φ) x a = tanBesselFn e s δ (fun y => fderiv ℝ φ y a) x := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  exact fderiv_tanBesselFn_coe hδ g x a

/-- The directional derivative of a test function is a test function. -/
theorem k2s_contDiff_fderiv_apply {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (a : Cn n) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ φ y a) :=
  (hφ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem k2s_hasCompactSupport_fderiv_apply {φ : Cn n → ℂ} (hφc : HasCompactSupport φ)
    (a : Cn n) : HasCompactSupport (fun y => fderiv ℝ φ y a) :=
  hφc.fderiv_apply (𝕜 := ℝ) a

lemma k2s_coe_comb_add (g : 𝓢(Cn n, ℂ)) (c d : ℂ) (a b : Cn n) :
    (fun y => c * (fderiv ℝ g y a + d * fderiv ℝ g y b)) = ⇑(c • (∂_{a} g + d • ∂_{b} g)) := by
  funext y
  simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
  ring

lemma k2s_coe_comb_sub (g : 𝓢(Cn n, ℂ)) (c d : ℂ) (a b : Cn n) :
    (fun y => c * (fderiv ℝ g y a - d * fderiv ℝ g y b)) = ⇑(c • (∂_{a} g - d • ∂_{b} g)) := by
  funext y
  simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]

lemma k2s_tanBesselSchwartz_comb_add (hδ : 0 < δ) (g : 𝓢(Cn n, ℂ)) (c d : ℂ) (a b : Cn n) :
    tanBesselSchwartz e s δ (c • (∂_{a} g + d • ∂_{b} g)) =
      c • (∂_{a} (tanBesselSchwartz e s δ g) + d • ∂_{b} (tanBesselSchwartz e s δ g)) := by
  rw [map_smul, map_add, map_smul, k15_lineDeriv e s hδ, k15_lineDeriv e s hδ]

lemma k2s_tanBesselSchwartz_comb_sub (hδ : 0 < δ) (g : 𝓢(Cn n, ℂ)) (c d : ℂ) (a b : Cn n) :
    tanBesselSchwartz e s δ (c • (∂_{a} g - d • ∂_{b} g)) =
      c • (∂_{a} (tanBesselSchwartz e s δ g) - d • ∂_{b} (tanBesselSchwartz e s δ g)) := by
  rw [map_smul, map_sub, map_smul, k15_lineDeriv e s hδ, k15_lineDeriv e s hδ]

theorem dbarPartial_tanBesselFn_coe (hδ : 0 < δ) (g : 𝓢(Cn n, ℂ)) (k : Fin n) :
    dbarPartial k (tanBesselFn e s δ ⇑g) = tanBesselFn e s δ (dbarPartial k ⇑g) := by
  have h1 : dbarPartial k ⇑g = fun y => (1 / 2 : ℂ) * (fderiv ℝ g y (EuclideanSpace.single k 1) +
      Complex.I * fderiv ℝ g y (EuclideanSpace.single k Complex.I)) := rfl
  have h2 : dbarPartial k ⇑(tanBesselSchwartz e s δ g) = fun y => (1 / 2 : ℂ) *
      (fderiv ℝ (tanBesselSchwartz e s δ g) y (EuclideanSpace.single k 1) +
        Complex.I * fderiv ℝ (tanBesselSchwartz e s δ g) y (EuclideanSpace.single k Complex.I)) :=
    rfl
  rw [h1, k2s_coe_comb_add, tanBesselFn_coe, tanBesselFn_coe, h2, k2s_coe_comb_add,
    k2s_tanBesselSchwartz_comb_add hδ]

theorem dbarPartial_tanBesselFn (hδ : 0 < δ) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (k : Fin n) :
    dbarPartial k (tanBesselFn e s δ φ) = tanBesselFn e s δ (dbarPartial k φ) := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  exact dbarPartial_tanBesselFn_coe hδ g k

theorem dPartial_tanBesselFn_coe (hδ : 0 < δ) (g : 𝓢(Cn n, ℂ)) (k : Fin n) :
    dPartial k (tanBesselFn e s δ ⇑g) = tanBesselFn e s δ (dPartial k ⇑g) := by
  have h1 : dPartial k ⇑g = fun y => (1 / 2 : ℂ) * (fderiv ℝ g y (EuclideanSpace.single k 1) -
      Complex.I * fderiv ℝ g y (EuclideanSpace.single k Complex.I)) := rfl
  have h2 : dPartial k ⇑(tanBesselSchwartz e s δ g) = fun y => (1 / 2 : ℂ) *
      (fderiv ℝ (tanBesselSchwartz e s δ g) y (EuclideanSpace.single k 1) -
        Complex.I * fderiv ℝ (tanBesselSchwartz e s δ g) y (EuclideanSpace.single k Complex.I)) :=
    rfl
  rw [h1, k2s_coe_comb_sub, tanBesselFn_coe, tanBesselFn_coe, h2, k2s_coe_comb_sub,
    k2s_tanBesselSchwartz_comb_sub hδ]

theorem dPartial_tanBesselFn (hδ : 0 < δ) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (k : Fin n) :
    dPartial k (tanBesselFn e s δ φ) = tanBesselFn e s δ (dPartial k φ) := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  exact dPartial_tanBesselFn_coe hδ g k

theorem tanDbar_tanBesselFn_coe (hδ : 0 < δ) (g : 𝓢(Cn n, ℂ)) (e' : Cn n) (k : Fin n) :
    tanDbar e' k (tanBesselFn e s δ ⇑g) = tanBesselFn e s δ (tanDbar e' k ⇑g) := by
  have h1 : tanDbar e' k ⇑g = fun y => (1 / 2 : ℂ) *
      (fderiv ℝ g y (tanPart e' (EuclideanSpace.single k 1)) +
        Complex.I * fderiv ℝ g y (tanPart e' (EuclideanSpace.single k Complex.I))) := rfl
  have h2 : tanDbar e' k ⇑(tanBesselSchwartz e s δ g) = fun y => (1 / 2 : ℂ) *
      (fderiv ℝ (tanBesselSchwartz e s δ g) y (tanPart e' (EuclideanSpace.single k 1)) +
        Complex.I * fderiv ℝ (tanBesselSchwartz e s δ g) y
          (tanPart e' (EuclideanSpace.single k Complex.I))) := rfl
  rw [h1, k2s_coe_comb_add, tanBesselFn_coe, tanBesselFn_coe, h2, k2s_coe_comb_add,
    k2s_tanBesselSchwartz_comb_add hδ]

theorem tanDbar_tanBesselFn (hδ : 0 < δ) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (e' : Cn n) (k : Fin n) :
    tanDbar e' k (tanBesselFn e s δ φ) = tanBesselFn e s δ (tanDbar e' k φ) := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  exact tanDbar_tanBesselFn_coe hδ g e' k

/-- `∂_e (Λ_δ φ) = Λ_δ (∂_e φ)`, as functions (the direction `a` is arbitrary). -/
theorem fderiv_apply_tanBesselFn (hδ : 0 < δ) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (a : Cn n) :
    (fun y => fderiv ℝ (tanBesselFn e s δ φ) y a) =
      tanBesselFn e s δ (fun y => fderiv ℝ φ y a) :=
  funext fun y => fderiv_tanBesselFn hδ hφ hφc y a

/-! ### Linearity and conjugation -/

theorem tanBesselFn_add {φ ψ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    tanBesselFn e s δ (fun x => φ x + ψ x) =
      fun x => tanBesselFn e s δ φ x + tanBesselFn e s δ ψ x := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  obtain ⟨h, rfl⟩ := k2s_exists_schwartz_of_test hψ hψc
  have : (fun x => g x + h x) = ⇑(g + h) := rfl
  rw [this, tanBesselFn_coe, tanBesselFn_coe, tanBesselFn_coe, map_add]
  rfl

theorem tanBesselFn_sub {φ ψ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    tanBesselFn e s δ (fun x => φ x - ψ x) =
      fun x => tanBesselFn e s δ φ x - tanBesselFn e s δ ψ x := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  obtain ⟨h, rfl⟩ := k2s_exists_schwartz_of_test hψ hψc
  have : (fun x => g x - h x) = ⇑(g - h) := rfl
  rw [this, tanBesselFn_coe, tanBesselFn_coe, tanBesselFn_coe, map_sub]
  rfl

theorem tanBesselFn_const_mul (c : ℂ) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    tanBesselFn e s δ (fun x => c * φ x) = fun x => c * tanBesselFn e s δ φ x := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  have : (fun x => c * g x) = ⇑(c • g) := rfl
  rw [this, tanBesselFn_coe, tanBesselFn_coe, map_smul]
  rfl

theorem k2s_contDiff_star {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x => star (φ x)) :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφ

theorem k2s_hasCompactSupport_star {φ : Cn n → ℂ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun x => star (φ x)) :=
  hφc.comp_left (star_zero ℂ)

/-- `Λ_δ` commutes with complex conjugation, pointwise on test functions. -/
theorem tanBesselFn_star (hs1 : s ≤ 1) (hδ : 0 < δ) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    tanBesselFn e s δ (fun x => star (φ x)) = fun x => star (tanBesselFn e s δ φ x) := by
  have hφ2 : MemLp φ 2 volume := (hφc.toSchwartzMap hφ).memLp 2 volume
  set w : L2Fn n := hφ2.toLp φ
  have hw : (w : Cn n → ℂ) =ᵐ[volume] φ := hφ2.coeFn_toLp
  have hsw : ((star w : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun x => star (φ x) := by
    filter_upwards [Lp.coeFn_star w, hw] with x h1 h2
    rw [h1, Pi.star_apply, h2]
  have h1 := tanBessel_ae_eq_tanBesselFn (e := e) hs1 hδ (k2s_contDiff_star hφ)
    (k2s_hasCompactSupport_star hφc) hsw
  have h2 := tanBessel_ae_eq_tanBesselFn (e := e) hs1 hδ hφ hφc hw
  rw [k27_star e hs1 hδ w] at h1
  have h3 : (fun x => star (tanBesselFn e s δ φ x)) =ᵐ[volume] tanBesselFn e s δ
      (fun x => star (φ x)) := by
    filter_upwards [h1, h2, Lp.coeFn_star (tanBessel e s δ w)] with x h1 h2 h4
    rw [← h1, h4, Pi.star_apply, h2]
  refine ((Continuous.ae_eq_iff_eq volume ?_ ?_).mp h3).symm
  · exact (continuous_tanBesselFn hφ hφc).star
  · exact continuous_tanBesselFn (k2s_contDiff_star hφ) (k2s_hasCompactSupport_star hφc)

/-! ### Slab supports -/

lemma k2s_isClosed_slab (e : Cn n) {A : Set ℝ} (hA : IsClosed A) : IsClosed (slab e A) :=
  hA.preimage (continuous_id.inner continuous_const)

/-- If the Schwartz function `g` vanishes outside the closed slab `{⟨y, e⟩ ∈ A}`, so does
`Λ_δ g`, at every point. -/
theorem tanBesselFn_coe_eq_zero_of_notMem_slab (he : ‖e‖ = 1) (hs1 : s ≤ 1) (hδ : 0 < δ)
    {A : Set ℝ} (hA : IsClosed A) (g : 𝓢(Cn n, ℂ)) (hg : ∀ y, y ∉ slab e A → g y = 0)
    {x : Cn n} (hx : x ∉ slab e A) : tanBesselFn e s δ ⇑g x = 0 := by
  have hAm : MeasurableSet A := hA.measurableSet
  set w : L2Fn n := g.toLp 2 volume
  have hw0 : (w : Cn n → ℂ) =ᵐ[volume] ⇑g := g.coeFn_toLp 2 volume
  have hw : (w : Cn n → ℂ) =ᵐ[volume.restrict (slab e A)ᶜ] 0 := by
    refine (ae_restrict_iff' (measurableSet_slab e hAm).compl).mpr ?_
    filter_upwards [hw0] with y hy hys
    rw [hy, hg y hys]
    rfl
  have hcomm := commute_slabMul_of_commute_char (tanBessel e s δ) e (k15_inner e hs1 hδ)
    (fun t w => k15_char he hs1 hδ t w) hAm w
  have hΛ : ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (slab e A)ᶜ] 0 := by
    rw [← slabMul_eq_self_of_ae e hAm hw, hcomm]
    exact slabMul_ae_eq_zero_compl e hAm _
  have hT : ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (slab e A)ᶜ]
      tanBesselFn e s δ ⇑g :=
    ae_restrict_of_ae (tanBessel_ae_eq_tanBesselFn_coe (e := e) hs1 hδ g hw0)
  have h0 : tanBesselFn e s δ ⇑g =ᵐ[volume.restrict (slab e A)ᶜ] (0 : Cn n → ℂ) :=
    Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hT) hΛ
  exact Measure.eqOn_open_of_ae_eq h0 (k2s_isClosed_slab e hA).isOpen_compl
    (continuous_tanBesselFn_coe g).continuousOn continuousOn_const hx

/-- If `tsupport φ` lies in the closed slab `{⟨y, e⟩ ∈ A}`, then `Λ_δ φ` vanishes at every point
outside the slab. -/
theorem tanBesselFn_eq_zero_of_notMem_slab (he : ‖e‖ = 1) (hs1 : s ≤ 1) (hδ : 0 < δ)
    {A : Set ℝ} (hA : IsClosed A) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφA : tsupport φ ⊆ slab e A) {x : Cn n} (hx : x ∉ slab e A) :
    tanBesselFn e s δ φ x = 0 := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  exact tanBesselFn_coe_eq_zero_of_notMem_slab he hs1 hδ hA g
    (fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hφA h)) hx

theorem tsupport_tanBesselFn_subset_slab (he : ‖e‖ = 1) (hs1 : s ≤ 1) (hδ : 0 < δ)
    {A : Set ℝ} (hA : IsClosed A) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφA : tsupport φ ⊆ slab e A) :
    tsupport (tanBesselFn e s δ φ) ⊆ slab e A := by
  refine closure_minimal (fun x hx => ?_) (k2s_isClosed_slab e hA)
  by_contra h
  exact hx (tanBesselFn_eq_zero_of_notMem_slab he hs1 hδ hA hφ hφc hφA h)

/-- Half-space `{⟨y, e⟩ ≤ b}`. -/
theorem tanBesselFn_eq_zero_of_lt (he : ‖e‖ = 1) (hs1 : s ≤ 1) (hδ : 0 < δ) {b : ℝ}
    {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφb : tsupport φ ⊆ {y | inner ℝ y e ≤ b}) {x : Cn n} (hx : b < inner ℝ x e) :
    tanBesselFn e s δ φ x = 0 :=
  tanBesselFn_eq_zero_of_notMem_slab (A := Set.Iic b) he hs1 hδ isClosed_Iic hφ hφc hφb
    (not_le.mpr hx)

/-- Half-space `{⟨y, e⟩ ≥ b}`. -/
theorem tanBesselFn_eq_zero_of_gt (he : ‖e‖ = 1) (hs1 : s ≤ 1) (hδ : 0 < δ) {b : ℝ}
    {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφb : tsupport φ ⊆ {y | b ≤ inner ℝ y e}) {x : Cn n} (hx : inner ℝ x e < b) :
    tanBesselFn e s δ φ x = 0 :=
  tanBesselFn_eq_zero_of_notMem_slab (A := Set.Ici b) he hs1 hδ isClosed_Ici hφ hφc hφb
    (not_le.mpr hx)

/-- Closed slab `{b₁ ≤ ⟨y, e⟩ ≤ b₂}`. -/
theorem tanBesselFn_eq_zero_of_notMem_Icc (he : ‖e‖ = 1) (hs1 : s ≤ 1) (hδ : 0 < δ)
    {b₁ b₂ : ℝ} {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφb : tsupport φ ⊆ {y | inner ℝ y e ∈ Set.Icc b₁ b₂}) {x : Cn n}
    (hx : inner ℝ x e ∉ Set.Icc b₁ b₂) : tanBesselFn e s δ φ x = 0 :=
  tanBesselFn_eq_zero_of_notMem_slab (A := Set.Icc b₁ b₂) he hs1 hδ isClosed_Icc hφ hφc hφb hx

/-- Half-space with a base point, `{⟨y - p, e⟩ ≤ b}` (the `H_η` of the blueprint). -/
theorem tanBesselFn_eq_zero_of_lt_sub (he : ‖e‖ = 1) (hs1 : s ≤ 1) (hδ : 0 < δ) {p : Cn n}
    {b : ℝ} {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφb : tsupport φ ⊆ {y | inner ℝ (y - p) e ≤ b}) {x : Cn n} (hx : b < inner ℝ (x - p) e) :
    tanBesselFn e s δ φ x = 0 := by
  refine tanBesselFn_eq_zero_of_lt he hs1 hδ (b := b + inner ℝ p e) hφ hφc
    (fun y hy => ?_) ?_
  · have := hφb hy
    simp only [Set.mem_setOf_eq, inner_sub_left] at this ⊢
    linarith
  · rw [inner_sub_left] at hx
    linarith

/-! ### Bilinear symmetry -/

/-- `∫ (Λ_δ φ) ψ = ∫ φ (Λ_δ ψ)` for Schwartz functions. -/
theorem integral_tanBesselFn_coe_mul (hs1 : s ≤ 1) (hδ : 0 < δ) (g h : 𝓢(Cn n, ℂ)) :
    ∫ x, tanBesselFn e s δ ⇑g x * h x = ∫ x, g x * tanBesselFn e s δ ⇑h x := by
  have hg := g.coeFn_toLp 2 volume
  have hh := h.coeFn_toLp 2 volume
  have key := k27_bilinear e hs1 hδ (g.toLp 2 volume) (h.toLp 2 volume)
  have L : ∫ x, ((tanBessel e s δ (g.toLp 2 volume) : L2Fn n) : Cn n → ℂ) x *
      ((h.toLp 2 volume : L2Fn n) : Cn n → ℂ) x = ∫ x, tanBesselFn e s δ ⇑g x * h x := by
    refine integral_congr_ae ?_
    filter_upwards [tanBessel_ae_eq_tanBesselFn_coe (e := e) hs1 hδ g hg, hh] with x h1 h2
    rw [h1, h2]
  have R : ∫ x, ((g.toLp 2 volume : L2Fn n) : Cn n → ℂ) x *
      ((tanBessel e s δ (h.toLp 2 volume) : L2Fn n) : Cn n → ℂ) x =
        ∫ x, g x * tanBesselFn e s δ ⇑h x := by
    refine integral_congr_ae ?_
    filter_upwards [tanBessel_ae_eq_tanBesselFn_coe (e := e) hs1 hδ h hh, hg] with x h1 h2
    rw [h1, h2]
  rw [← L, ← R, key]

/-- `∫ (Λ_δ φ) ψ = ∫ φ (Λ_δ ψ)` for test functions. -/
theorem integral_tanBesselFn_mul (hs1 : s ≤ 1) (hδ : 0 < δ) {φ ψ : Cn n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, tanBesselFn e s δ φ x * ψ x = ∫ x, φ x * tanBesselFn e s δ ψ x := by
  obtain ⟨g, rfl⟩ := k2s_exists_schwartz_of_test hφ hφc
  obtain ⟨h, rfl⟩ := k2s_exists_schwartz_of_test hψ hψc
  exact integral_tanBesselFn_coe_mul hs1 hδ g h

/-- `∫ (Λ_δ w) ψ = ∫ w (Λ_δ ψ)` for `w ∈ L²` and a Schwartz function `ψ`. -/
theorem integral_tanBessel_mul_coe (hs1 : s ≤ 1) (hδ : 0 < δ) (w : L2Fn n) (h : 𝓢(Cn n, ℂ)) :
    ∫ x, ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) x * h x =
      ∫ x, (w : Cn n → ℂ) x * tanBesselFn e s δ ⇑h x := by
  have hh := h.coeFn_toLp 2 volume
  have key := k27_bilinear e hs1 hδ w (h.toLp 2 volume)
  have L : ∫ x, ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) x *
      ((h.toLp 2 volume : L2Fn n) : Cn n → ℂ) x =
        ∫ x, ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) x * h x := by
    refine integral_congr_ae ?_
    filter_upwards [hh] with x h2
    rw [h2]
  have R : ∫ x, (w : Cn n → ℂ) x *
      ((tanBessel e s δ (h.toLp 2 volume) : L2Fn n) : Cn n → ℂ) x =
        ∫ x, (w : Cn n → ℂ) x * tanBesselFn e s δ ⇑h x := by
    refine integral_congr_ae ?_
    filter_upwards [tanBessel_ae_eq_tanBesselFn_coe (e := e) hs1 hδ h hh] with x h1
    rw [h1]
  rw [← L, ← R, key]

/-- `∫ (Λ_δ w) ψ = ∫ w (Λ_δ ψ)` for `w ∈ L²` and a test function `ψ`. -/
theorem integral_tanBessel_mul_test (hs1 : s ≤ 1) (hδ : 0 < δ) (w : L2Fn n) {ψ : Cn n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) x * ψ x =
      ∫ x, (w : Cn n → ℂ) x * tanBesselFn e s δ ψ x := by
  obtain ⟨h, rfl⟩ := k2s_exists_schwartz_of_test hψ hψc
  exact integral_tanBessel_mul_coe hs1 hδ w h

/-! ### Cut-offs -/

theorem contDiff_mul_tanBesselFn {θ φ : Cn n → ℂ} (hθ : ContDiff ℝ ∞ θ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (fun x => θ x * tanBesselFn e s δ φ x) :=
  hθ.mul (contDiff_tanBesselFn hφ hφc)

theorem hasCompactSupport_mul_tanBesselFn {θ : Cn n → ℂ} (hθc : HasCompactSupport θ)
    (φ : Cn n → ℂ) : HasCompactSupport (fun x => θ x * tanBesselFn e s δ φ x) :=
  hθc.mul_right

theorem tsupport_mul_tanBesselFn_subset (θ φ : Cn n → ℂ) :
    tsupport (fun x => θ x * tanBesselFn e s δ φ x) ⊆ tsupport θ :=
  tsupport_mul_subset_left

/-- `θ · Λ_δ φ` is a test function on `U` when `tsupport θ ∩ S ⊆ U`, `S` the closed slab
containing `tsupport φ`. -/
theorem isTestFn_mul_tanBesselFn (he : ‖e‖ = 1) (hs1 : s ≤ 1) (hδ : 0 < δ) {A : Set ℝ}
    (hA : IsClosed A) {θ φ : Cn n → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφA : tsupport φ ⊆ slab e A)
    {U : Set (Cn n)} (hU : tsupport θ ∩ slab e A ⊆ U) :
    IsTestFn U (fun x => θ x * tanBesselFn e s δ φ x) := by
  refine ⟨contDiff_mul_tanBesselFn hθ hφ hφc, hasCompactSupport_mul_tanBesselFn hθc φ, ?_⟩
  intro x hx
  exact hU ⟨tsupport_mul_subset_left hx, tsupport_tanBesselFn_subset_slab he hs1 hδ hA hφ hφc hφA
    (tsupport_mul_subset_right hx)⟩

end CConvexGromov.Standard.KohnNirenberg
