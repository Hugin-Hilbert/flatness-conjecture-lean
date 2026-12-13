import CConvexGromov.Standard.Mkh.PartFTang

/-!
# Part F: the coefficients of `div(B∇ψ)` in the standard orthonormal basis

`coefB B i j y = ⟨b_j, B(y) b_i⟩` (as a complex number), so that
`dψ(y)(B(y) b_i) = ∑_j coefB B i j y * D_{b_j} ψ(y)` and
`divB B ψ = ∑_i D_{b_i} (∑_j coefB B i j * D_{b_j} ψ)`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology Function
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The continuous linear functional `A ↦ ⟨b_j, A b_i⟩` on `E →L[ℝ] E`, complex valued. -/
noncomputable def coefCLM (i j : Fin (Module.finrank ℝ E)) : (E →L[ℝ] E) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((innerSL ℝ (stdOrthonormalBasis ℝ E j)).comp
    (ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E i)))

/-- `coefB B i j y = ⟨b_j, B(y) b_i⟩`. -/
noncomputable def coefB (B : E → E →L[ℝ] E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℂ :=
  ((inner ℝ (stdOrthonormalBasis ℝ E j) (B y (stdOrthonormalBasis ℝ E i)) : ℝ) : ℂ)

theorem coefB_eq (B : E → E →L[ℝ] E) (i j : Fin (Module.finrank ℝ E)) :
    coefB B i j = fun y => coefCLM i j (B y) := rfl

theorem norm_coefCLM_le (i j : Fin (Module.finrank ℝ E)) : ‖coefCLM (E := E) i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  have h1 : ‖coefCLM i j A‖ = |inner ℝ (stdOrthonormalBasis ℝ E j) (A (stdOrthonormalBasis ℝ E i))| := by
    simp [coefCLM]
  rw [h1, one_mul]
  calc |inner ℝ (stdOrthonormalBasis ℝ E j) (A (stdOrthonormalBasis ℝ E i))|
      ≤ ‖stdOrthonormalBasis ℝ E j‖ * ‖A (stdOrthonormalBasis ℝ E i)‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖A‖ * ‖stdOrthonormalBasis ℝ E i‖) := by
        rw [(stdOrthonormalBasis ℝ E).norm_eq_one j]
        gcongr
        exact A.le_opNorm _
    _ = ‖A‖ := by rw [(stdOrthonormalBasis ℝ E).norm_eq_one i]; ring

theorem contDiff_coefB {B : E → E →L[ℝ] E} (hB : ContDiff ℝ ∞ B)
    (i j : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (coefB B i j) :=
  (coefCLM i j).contDiff.comp hB

theorem norm_coefB_le {B : E → E →L[ℝ] E} {MB : ℝ} (hB1 : ∀ y, ‖B y‖ ≤ MB)
    (i j : Fin (Module.finrank ℝ E)) (y : E) : ‖coefB B i j y‖ ≤ MB := by
  rw [coefB_eq]
  calc ‖coefCLM i j (B y)‖ ≤ ‖coefCLM (E := E) i j‖ * ‖B y‖ := (coefCLM i j).le_opNorm _
    _ ≤ 1 * MB := mul_le_mul (norm_coefCLM_le i j) (hB1 y) (norm_nonneg (B y)) zero_le_one
    _ = MB := one_mul _

theorem norm_fderiv_coefB_le {B : E → E →L[ℝ] E} {MB : ℝ} (hB : ContDiff ℝ ∞ B)
    (hB2 : ∀ y, ‖fderiv ℝ B y‖ ≤ MB) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    ‖fderiv ℝ (coefB B i j) y‖ ≤ MB := by
  have hd : DifferentiableAt ℝ B y := (hB.differentiable (by simp)) y
  have h : fderiv ℝ (coefB B i j) y = (coefCLM i j).comp (fderiv ℝ B y) := by
    rw [coefB_eq]
    exact ((coefCLM i j).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  rw [h]
  calc ‖(coefCLM i j).comp (fderiv ℝ B y)‖ ≤ ‖coefCLM (E := E) i j‖ * ‖fderiv ℝ B y‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * MB := mul_le_mul (norm_coefCLM_le i j) (hB2 y) (norm_nonneg (fderiv ℝ B y)) zero_le_one
    _ = MB := one_mul _

/-- `dψ(z)(B(z) b_i) = ∑_j coefB B i j z * D_{b_j} ψ(z)`. -/
theorem fderiv_apply_B (ψ : E → ℂ) (B : E → E →L[ℝ] E) (z : E)
    (i : Fin (Module.finrank ℝ E)) :
    fderiv ℝ ψ z (B z (stdOrthonormalBasis ℝ E i)) =
      ∑ j, coefB B i j z * fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j) := by
  have h := (stdOrthonormalBasis ℝ E).sum_repr (B z (stdOrthonormalBasis ℝ E i))
  conv_lhs => rw [← h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, OrthonormalBasis.repr_apply_apply, coefB, Complex.real_smul]

/-- `divB B ψ = ∑_i D_{b_i} (∑_j coefB B i j * D_{b_j} ψ)`. -/
theorem divB_eq (B : E → E →L[ℝ] E) (ψ : E → ℂ) (y : E) :
    divB B ψ y = ∑ i, fderiv ℝ (fun z => ∑ j, coefB B i j z *
      fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) y (stdOrthonormalBasis ℝ E i) := by
  unfold divB
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext z
  exact fderiv_apply_B ψ B z i

end CConvexGromov.Standard.Mkh
