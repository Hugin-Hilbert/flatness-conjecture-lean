import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Regular levels after a small linear perturbation

General facts for Hörmander's smooth pseudoconvex exhaustion, in Mathlib's vocabulary.

* `exists_small_regular_value`: for a differentiable map `g : E → F` between real vector spaces of the
 same finite dimension, arbitrarily small `ℓ : F` are regular values (equidimensional Sard,
 `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`).
* `exists_regular_level`: for a `C²` function `w : E → ℝ`, a compact set `K`, an interval `(s, t)` and
 `ε > 0` there are a linear form `ℓ` with `‖ℓ‖ < ε` and a level `c ∈ (s, t)` such that `w - ℓ` has no
 critical point on `K ∩ {w - ℓ = c}`. (For a generic `ℓ` the function `w - ℓ` is a Morse function, so
 its critical points are isolated, hence finitely many in `K`.) This replaces the Morse–Sard theorem
 for real-valued functions in the construction of smoothly bounded sublevel sets.
-/

namespace CConvexGromov.Standard.HormanderExhaustion

open MeasureTheory Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Equidimensional Sard, in the form used here: a differentiable map `g : E → F` between real
normed spaces of the same finite dimension has regular values of arbitrarily small norm. -/
theorem exists_small_regular_value {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hEF : Module.finrank ℝ F = Module.finrank ℝ E)
    {g : E → F} (hg : Differentiable ℝ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : F, ‖ℓ‖ < ε ∧ ∀ z, g z = ℓ → Function.Injective (fderiv ℝ g z) := by
  borelize E
  let L : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hEF
  let μ : Measure E := Measure.addHaar
  let f : E → E := fun x => L (g x)
  let f' : E → E →L[ℝ] E := fun x => (L : F →L[ℝ] E).comp (fderiv ℝ g x)
  let S : Set E := {x | (f' x).det = 0}
  have hf' : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x := fun x _ =>
    ((L : F →L[ℝ] E).hasFDerivAt.comp x (hg x).hasFDerivAt).hasFDerivWithinAt
  have hμ : μ (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hf' (fun x hx => hx)
  let V : Set E := L.symm ⁻¹' Metric.ball 0 ε
  have hVo : IsOpen V := Metric.isOpen_ball.preimage L.symm.continuous
  have hV0 : (0 : E) ∈ V := by simp [V, hε]
  have hVpos : 0 < μ V := hVo.measure_pos μ ⟨0, hV0⟩
  obtain ⟨a, haV, haS⟩ : ∃ a ∈ V, a ∉ f '' S := by
    by_contra h
    push Not at h
    exact (hVpos.trans_le (measure_mono h)).ne' hμ
  refine ⟨L.symm a, by simpa [V] using haV, fun z hz => ?_⟩
  have hfz : f z = a := by simp [f, hz]
  have hzS : z ∉ S := fun h => haS ⟨z, h, hfz⟩
  have hdet : LinearMap.det (f' z : E →ₗ[ℝ] E) ≠ 0 := hzS
  have hker : LinearMap.ker (f' z : E →ₗ[ℝ] E) = ⊥ := by
    by_contra hk
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
  have hinj : Function.Injective (f' z) := LinearMap.ker_eq_bot.mp hker
  intro x y hxy
  apply hinj
  simp [f', hxy]

/-- The continuous dual of a finite-dimensional real normed space has the same dimension. -/
theorem finrank_continuousDual :
    Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
  exact Subspace.dual_finrank_eq

/-- **Regular level after a small linear perturbation.** For a `C²` function `w` on a
finite-dimensional real normed space, a compact set `K`, an interval `(s, t)` and `ε > 0` there are
a continuous linear form `ℓ` with `‖ℓ‖ < ε` and `c ∈ (s, t)` such that `d(w - ℓ) ≠ 0` at every
point of `K` on the level `{w - ℓ = c}`. -/
theorem exists_regular_level {w : E → ℝ} (hw : ContDiff ℝ 2 w) {K : Set E} (hK : IsCompact K)
    {s t ε : ℝ} (hst : s < t) (hε : 0 < ε) :
    ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ < ε ∧ ∃ c ∈ Ioo s t,
      ∀ z ∈ K, w z - ℓ z = c → fderiv ℝ w z ≠ ℓ := by
  have hg : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  have hgd : Differentiable ℝ (fderiv ℝ w) := hg.differentiable (by norm_num)
  obtain ⟨ℓ, hℓ, hreg⟩ := exists_small_regular_value finrank_continuousDual hgd hε
  refine ⟨ℓ, hℓ, ?_⟩
  let Z : Set E := K ∩ {z | fderiv ℝ w z = ℓ}
  have hZclosed : IsClosed Z := hK.isClosed.inter (isClosed_eq hg.continuous continuous_const)
  have hZfin : Z.Finite := by
    by_contra hinf
    obtain ⟨x, -, hacc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hinf hK inter_subset_left
    have hxZ : x ∈ Z := hZclosed.closure_subset hacc.clusterPt.mem_closure
    have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x := (hgd x).hasFDerivAt
    obtain ⟨C, -, hC⟩ := (LinearMap.injective_iff_antilipschitz
      (fderiv ℝ (fderiv ℝ w) x : E →ₗ[ℝ] (E →L[ℝ] ℝ))).mp (hreg x hxZ.2)
    have hev : ∀ᶠ y in 𝓝[≠] x, fderiv ℝ w y ≠ ℓ := hd.eventually_ne ⟨C, hC⟩
    have hfr : ∃ᶠ y in 𝓝[≠] x, y ∈ Z := accPt_iff_frequently_nhdsNE.mp hacc
    obtain ⟨y, hyZ, hy⟩ := (hfr.and_eventually hev).exists
    exact hy hyZ.2
  obtain ⟨c, hc, hcn⟩ : (Ioo s t \ (fun z => w z - ℓ z) '' Z).Nonempty :=
    ((Ioo_infinite hst).sdiff (hZfin.image _)).nonempty
  exact ⟨c, hc, fun z hzK hzc hd => hcn ⟨z, ⟨hzK, hd⟩, hzc⟩⟩

end CConvexGromov.Standard.HormanderExhaustion
