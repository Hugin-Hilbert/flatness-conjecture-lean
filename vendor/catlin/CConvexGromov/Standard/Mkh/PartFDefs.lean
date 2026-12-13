-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Flat

/-!
# Part F: the tangential mollifier (plan of 13 November 2026, Definition 18.23.3)

`E` is a finite-dimensional real inner product space, `e : E` a unit vector.

* `tproj e`: the orthogonal projection `P τ = τ - ⟨τ,e⟩ e` onto `e^⊥`;
* `tavg L k v y = ∫ k(τ) • v(y - L τ) dτ`: the average of the translates of `v` along the linear map
 `L` with weight `k`. For `L = id` and `k = φ.normed volume` this is `mollify φ v`
 (`mollify_eq_tavg`);
* `tmoll e φ v = tavg (tproj e) (φ.normed volume) v`: the tangential mollifier `J_ε v`, where the
 kernel `η_ε` is the normalised bump `φ.normed volume` and `ε = φ.rOut`;
* `friedrichsConst φ = ∫ |τ| |∇η(τ)| dτ`: the scale-invariant constant in the Friedrichs commutator
 bound.

This file has no reference to the paper's definitions.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The orthogonal projection onto `e^⊥` (for a unit vector `e`): `P τ = τ - ⟨e,τ⟩ e`. -/
noncomputable def tproj (e : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tproj_apply (e τ : E) : tproj e τ = τ - inner ℝ e τ • e := rfl

/-- The average of the translates of `v` along the linear map `L` with weight `k`:
`(tavg L k v) y = ∫ k(τ) • v(y - L τ) dτ`. -/
noncomputable def tavg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] E) (k : E → ℝ) (v : E → F) (y : E) : F :=
  ∫ τ, k τ • v (y - L τ)

/-- The tangential mollifier `J_ε v (y) = ∫ v(y - Pτ) η_ε(τ) dτ` with `η_ε = φ.normed volume`,
`ε = φ.rOut`. -/
noncomputable def tmoll {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E) (φ : ContDiffBump (0 : E)) (v : E → F) : E → F :=
  tavg (tproj e) (φ.normed volume) v

/-- The constant `∫ |τ| |∇η(τ)| dτ` of the Friedrichs commutator bound, `η = φ.normed volume`.
It is invariant under the scaling `η_ε(τ) = ε^{-d} η(τ/ε)`. -/
noncomputable def friedrichsConst (φ : ContDiffBump (0 : E)) : ℝ :=
  ∫ τ, ‖τ‖ * ‖fderiv ℝ (φ.normed volume) τ‖

theorem mollify_eq_tavg (φ : ContDiffBump (0 : E)) (h : E → ℂ) :
    mollify φ h = tavg (ContinuousLinearMap.id ℝ E) (φ.normed volume) h := rfl

end CConvexGromov.Standard.Mkh
