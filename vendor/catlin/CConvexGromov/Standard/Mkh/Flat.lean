import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The flat setting of Part F (plan of 13 November 2026, Definition 18.23.3)

`E` is a finite-dimensional real inner product space with its volume measure. Functions are complex
valued.

* `HasWeakDeriv w v g`: `v, g ∈ L²` and `g` is the weak derivative of `v` in the direction `w`;
* `divB B ψ = div(B ∇ψ)` for a field `B` of symmetric linear maps and a `C²` function `ψ`, written
 with the standard orthonormal basis of `E`;
* `gradL2 ψ = ‖∇ψ‖_{L²}`.

This file has no reference to the paper's definitions.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `g` is the weak derivative of `v` in the direction `w`, both in `L²(E)`:
`∫ v D_w θ = -∫ g θ` for all `θ ∈ C_c^∞(E)`. -/
def HasWeakDeriv (w : E) (v g : E → ℂ) : Prop :=
  MemLp v 2 volume ∧ MemLp g 2 volume ∧
    ∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ y, v y * fderiv ℝ θ y w = -∫ y, g y * θ y

/-- `div(B ∇ψ) = ∑_i D_{b_i} (dψ (B b_i))` over the standard orthonormal basis `b` of `E`
(for symmetric `B`, `⟨B∇ψ, b_i⟩ = dψ(B b_i)`). -/
noncomputable def divB (B : E → E →L[ℝ] E) (ψ : E → ℂ) (y : E) : ℂ :=
  ∑ i, fderiv ℝ (fun z => fderiv ℝ ψ z (B z (stdOrthonormalBasis ℝ E i))) y
    (stdOrthonormalBasis ℝ E i)

/-- `‖∇ψ‖_{L²} = (∑_i ∫ |D_{b_i}ψ|²)^{1/2}` over the standard orthonormal basis. -/
noncomputable def gradL2 (ψ : E → ℂ) : ℝ :=
  Real.sqrt (∑ i, ∫ y, ‖fderiv ℝ ψ y (stdOrthonormalBasis ℝ E i)‖ ^ 2)

/-- The mollification `h * η` of `h` with the normalised bump `η = φ.normed volume`:
`(mollify φ h) x = ∫ η(t) h(x - t) dt`. -/
noncomputable def mollify (φ : ContDiffBump (0 : E)) (h : E → ℂ) : E → ℂ :=
  MeasureTheory.convolution (φ.normed volume) h (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- The open slab `S_δ = {-δ < ⟨y,e⟩ < 0}`. -/
def slab (e : E) (δ : ℝ) : Set E := {y | -δ < inner ℝ y e ∧ inner ℝ y e < 0}

end CConvexGromov.Standard.Mkh
