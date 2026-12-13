import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Signed distance to the boundary of an open set in a real inner product space

General definitions and elementary facts for tubular signed-distance regularity
(Gilbarg–Trudinger, Lemma 14.16), in Mathlib's vocabulary and independent of the project's
`Foundations`:

* `sdist Ω x`: the signed distance to `frontier Ω` (negative on `closure Ω`).
* `IsOuterNormal Ω p ν r`: `ν` is a unit vector such that the open ball of radius `r` centred at
 `p + r ν` misses `closure Ω` and the open ball of radius `r` centred at `p - r ν` lies in `Ω`.
* `IsLocalDefFun k Ω p ρ`: `ρ` is a `C^k` local defining function of `Ω` at `p`.
* `grad ρ`, `unitGrad ρ`: the gradient and the normalised gradient of a real function.
* `LocalData k Ω r L p ρ δ`: on `ball p δ` the function `ρ` is a `C^k` defining function with
 nonvanishing derivative, its normalised gradient is an outer normal of radius `r` at every
 boundary point and has derivative of norm at most `L`.
-/

noncomputable section

namespace CConvexGromov.Standard.SignedDistance

open Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open Classical in
/-- The signed distance to `frontier Ω`: `-dist(x, ∂Ω)` on `closure Ω`, `dist(x, ∂Ω)` outside. -/
def sdist (Ω : Set F) (x : F) : ℝ :=
  if x ∈ closure Ω then -infDist x (frontier Ω) else infDist x (frontier Ω)

/-- `ν` is a unit vector with two-sided tangent balls of radius `r` at `p`. -/
def IsOuterNormal (Ω : Set F) (p ν : F) (r : ℝ) : Prop :=
  ‖ν‖ = 1 ∧ ball (p + r • ν) r ⊆ (closure Ω)ᶜ ∧ ball (p - r • ν) r ⊆ Ω

/-- A `C^k` local defining function of `Ω` at `p`. -/
def IsLocalDefFun (k : WithTop ℕ∞) (Ω : Set F) (p : F) (ρ : F → ℝ) : Prop :=
  ∃ U ∈ 𝓝 p, ContDiffOn ℝ k ρ U ∧ (∀ x ∈ U, x ∈ Ω ↔ ρ x < 0) ∧ fderiv ℝ ρ p ≠ 0

lemma sdist_of_mem {Ω : Set F} {x : F} (hx : x ∈ closure Ω) :
    sdist Ω x = -infDist x (frontier Ω) := by
  simp [sdist, hx]

lemma sdist_of_notMem {Ω : Set F} {x : F} (hx : x ∉ closure Ω) :
    sdist Ω x = infDist x (frontier Ω) := by
  simp [sdist, hx]

lemma abs_sdist (Ω : Set F) (x : F) : |sdist Ω x| = infDist x (frontier Ω) := by
  by_cases hx : x ∈ closure Ω
  · rw [sdist_of_mem hx, abs_neg, abs_of_nonneg infDist_nonneg]
  · rw [sdist_of_notMem hx, abs_of_nonneg infDist_nonneg]

/-- A segment from a point of `closure Ω` to a point outside `closure Ω` meets `frontier Ω`. -/
lemma exists_mem_segment_frontier {Ω : Set F} {x y : F} (hx : x ∈ closure Ω)
    (hy : y ∉ closure Ω) : ∃ z ∈ segment ℝ x y, z ∈ frontier Ω := by
  by_contra hcon
  push Not at hcon
  have hpre : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  have hint : ∀ z ∈ segment ℝ x y, z ∈ closure Ω → z ∈ interior (closure Ω) := by
    intro z hz hzc
    by_contra hzi
    exact hcon z hz (frontier_closure_subset ⟨by rwa [closure_closure], hzi⟩)
  have hsub : segment ℝ x y ⊆ interior (closure Ω) ∪ (closure Ω)ᶜ := by
    intro z hz
    by_cases hzc : z ∈ closure Ω
    · exact Or.inl (hint z hz hzc)
    · exact Or.inr hzc
  obtain ⟨z, -, hz1, hz2⟩ := hpre _ _ isOpen_interior isClosed_closure.isOpen_compl hsub
    ⟨x, left_mem_segment ℝ x y, hint x (left_mem_segment ℝ x y) hx⟩
    ⟨y, right_mem_segment ℝ x y, hy⟩
  exact hz2 (interior_subset hz1)

/-- Equality case of the triangle inequality against a unit vector. -/
lemma eq_norm_smul_of_le_norm_add {u ν : F} (hν : ‖ν‖ = 1) {r : ℝ} (hr : 0 < r)
    (h : ‖u‖ + r ≤ ‖u + r • ν‖) : u = ‖u‖ • ν := by
  have h1 : (‖u‖ + r) ^ 2 ≤ ‖u + r • ν‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have h2 : ‖u + r • ν‖ ^ 2 = ‖u‖ ^ 2 + 2 * (r * ⟪u, ν⟫) + r ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hν, Real.norm_eq_abs, abs_of_pos hr]
    ring
  have h3 : ‖u‖ ≤ ⟪u, ν⟫ := by
    have : r * ‖u‖ ≤ r * ⟪u, ν⟫ := by nlinarith
    exact le_of_mul_le_mul_left this hr
  have h4 : ‖u - ‖u‖ • ν‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hν, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg u)]
    nlinarith [mul_nonneg (norm_nonneg u) (sub_nonneg.2 h3)]
  have h5 : ‖u - ‖u‖ • ν‖ = 0 := by
    have := sq_nonneg ‖u - ‖u‖ • ν‖
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 this)
  exact sub_eq_zero.mp (norm_eq_zero.mp h5)

/-- A defining function vanishes at boundary points. -/
lemma eq_zero_of_mem_frontier {Ω : Set F} (hΩ : IsOpen Ω) {ρ : F → ℝ} {q : F} {U : Set F}
    (hU : U ∈ 𝓝 q) (hiff : ∀ x ∈ U, (x ∈ Ω ↔ ρ x < 0)) (hc : ContinuousAt ρ q)
    (hq : q ∈ frontier Ω) : ρ q = 0 := by
  have hqU : q ∈ U := mem_of_mem_nhds hU
  have hqΩ : q ∉ Ω := by
    rw [hΩ.frontier_eq] at hq
    exact hq.2
  have h0 : 0 ≤ ρ q := not_lt.mp (fun h => hqΩ ((hiff q hqU).2 h))
  refine le_antisymm ?_ h0
  by_contra hpos
  push Not at hpos
  have hev : ∀ᶠ x in 𝓝 q, x ∉ Ω := by
    filter_upwards [hc.eventually (lt_mem_nhds hpos), hU] with x hx hxU hxΩ
    exact lt_asymm hx ((hiff x hxU).1 hxΩ)
  have hcl : q ∈ closure Ω := frontier_subset_closure hq
  rw [mem_closure_iff_frequently] at hcl
  exact hcl hev

/-- A zero of a defining function with nonvanishing derivative is a boundary point. -/
lemma mem_frontier_of_eq_zero {Ω : Set F} (hΩ : IsOpen Ω) {ρ : F → ℝ} {y : F} {U : Set F}
    (hU : U ∈ 𝓝 y) (hiff : ∀ x ∈ U, (x ∈ Ω ↔ ρ x < 0)) (h0 : ρ y = 0)
    (hne : fderiv ℝ ρ y ≠ 0) : y ∈ frontier Ω := by
  have hyΩ : y ∉ Ω := fun h => by
    have := (hiff y (mem_of_mem_nhds hU)).1 h
    linarith
  rw [hΩ.frontier_eq]
  refine ⟨?_, hyΩ⟩
  by_contra hcl
  have hev : ∀ᶠ x in 𝓝 y, ρ y ≤ ρ x := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl, hU] with x hx hxU
    rw [h0]
    exact not_lt.mp (fun h => hx (subset_closure ((hiff x hxU).2 h)))
  exact hne (IsLocalMin.fderiv_eq_zero hev)

/-- First-order Taylor bound for a function whose derivative is Lipschitz on a ball. -/
lemma taylor_bound {ρ : F → ℝ} {c : F} {η : ℝ} {K : ℝ≥0}
    (hd : ∀ x ∈ ball c η, DifferentiableAt ℝ ρ x)
    (hK : LipschitzOnWith K (fderiv ℝ ρ) (ball c η)) {q y : F} (hq : q ∈ ball c η)
    (hy : y ∈ ball c η) : |ρ y - ρ q - fderiv ℝ ρ q (y - q)| ≤ K * ‖y - q‖ ^ 2 := by
  have hseg : segment ℝ q y ⊆ ball c η := (convex_ball c η).segment_subset hq hy
  have hf : ∀ z ∈ segment ℝ q y, HasFDerivWithinAt (fun z => ρ z - fderiv ℝ ρ q z)
      (fderiv ℝ ρ z - fderiv ℝ ρ q) (segment ℝ q y) z := fun z hz =>
    ((hd z (hseg hz)).hasFDerivAt.sub (fderiv ℝ ρ q).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ q y, ‖fderiv ℝ ρ z - fderiv ℝ ρ q‖ ≤ K * ‖y - q‖ := by
    intro z hz
    have h1 := hK.dist_le_mul z (hseg hz) q hq
    rw [dist_eq_norm] at h1
    have h2 : dist z q ≤ ‖y - q‖ := by
      have := dist_add_dist_of_mem_segment hz
      rw [← dist_eq_norm, dist_comm z q, dist_comm y q]
      linarith [dist_nonneg (x := z) (y := y)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hbound (convex_segment q y)
    (left_mem_segment ℝ q y) (right_mem_segment ℝ q y)
  rw [Real.norm_eq_abs] at this
  have e : ρ y - fderiv ℝ ρ q y - (ρ q - fderiv ℝ ρ q q) = ρ y - ρ q - fderiv ℝ ρ q (y - q) := by
    rw [map_sub]; ring
  rw [e] at this
  calc _ ≤ K * ‖y - q‖ * ‖y - q‖ := this
    _ = K * ‖y - q‖ ^ 2 := by ring

section FiniteDimensional

variable [FiniteDimensional ℝ F]

/-- The Riesz vector of a functional, as a continuous linear map. -/
def gradVec : (F →L[ℝ] ℝ) →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => (InnerProductSpace.toDual ℝ F).symm L
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => by simp }

lemma inner_gradVec (L : F →L[ℝ] ℝ) (w : F) : ⟪gradVec L, w⟫ = L w :=
  InnerProductSpace.toDual_symm_apply

lemma norm_gradVec (L : F →L[ℝ] ℝ) : ‖gradVec L‖ = ‖L‖ :=
  (InnerProductSpace.toDual ℝ F).symm.norm_map L

/-- The functional `⟪v, ·⟫`, as a continuous linear map in `v`. -/
def innerCLM : F →L[ℝ] (F →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => innerSL ℝ v
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => by simp }

lemma innerCLM_apply (v : F) : innerCLM v = innerSL ℝ v := rfl

/-- The gradient of a real function. -/
def grad (ρ : F → ℝ) (x : F) : F := gradVec (fderiv ℝ ρ x)

/-- The normalised gradient of a real function. -/
def unitGrad (ρ : F → ℝ) (x : F) : F := ‖grad ρ x‖⁻¹ • grad ρ x

lemma norm_grad (ρ : F → ℝ) (x : F) : ‖grad ρ x‖ = ‖fderiv ℝ ρ x‖ := norm_gradVec _

lemma grad_ne_zero {ρ : F → ℝ} {x : F} (h : fderiv ℝ ρ x ≠ 0) : grad ρ x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_grad]
  exact norm_ne_zero_iff.2 h

lemma norm_unitGrad {ρ : F → ℝ} {x : F} (h : fderiv ℝ ρ x ≠ 0) : ‖unitGrad ρ x‖ = 1 := by
  rw [unitGrad, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (grad_ne_zero h))]

lemma fderiv_apply_eq (ρ : F → ℝ) (x w : F) :
    fderiv ℝ ρ x w = ‖fderiv ℝ ρ x‖ * ⟪unitGrad ρ x, w⟫ := by
  rw [unitGrad, real_inner_smul_left, norm_grad, grad, inner_gradVec]
  by_cases h : fderiv ℝ ρ x = 0
  · simp [h]
  · field_simp [norm_ne_zero_iff.2 h]

lemma contDiffAt_unitGrad {ρ : F → ℝ} {x : F} {m : ℕ}
    (hρ : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) ρ x) (hne : fderiv ℝ ρ x ≠ 0) :
    ContDiffAt ℝ m (unitGrad ρ) x := by
  have h1 : ContDiffAt ℝ m (fderiv ℝ ρ) x := hρ.fderiv_right (by norm_cast)
  have h2 : ContDiffAt ℝ m (grad ρ) x := gradVec.contDiff.contDiffAt.comp x h1
  exact ((h2.norm ℝ (grad_ne_zero hne)).inv (norm_ne_zero_iff.2 (grad_ne_zero hne))).smul h2

/-- Uniform local data of a `C^k` boundary on the ball `ball p δ`. -/
structure LocalData (k : WithTop ℕ∞) (Ω : Set F) (r L : ℝ) (p : F) (ρ : F → ℝ) (δ : ℝ) :
    Prop where
  pos : 0 < δ
  contDiffAt : ∀ x ∈ ball p δ, ContDiffAt ℝ k ρ x
  mem_iff : ∀ x ∈ ball p δ, (x ∈ Ω ↔ ρ x < 0)
  fderiv_ne : ∀ x ∈ ball p δ, fderiv ℝ ρ x ≠ 0
  isOuterNormal : ∀ q ∈ ball p δ, q ∈ frontier Ω → IsOuterNormal Ω q (unitGrad ρ q) r
  norm_fderiv_le : ∀ q ∈ ball p δ, ‖fderiv ℝ (unitGrad ρ) q‖ ≤ L

end FiniteDimensional

end CConvexGromov.Standard.SignedDistance

