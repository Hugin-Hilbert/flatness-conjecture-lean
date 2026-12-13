import Flatness.BinData
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Real coordinates for the bin test. The Jacobian of the linear chart is
a positive constant, so changes between these coordinates preserve local
integrability without a numerical evaluation of the Jacobian. -/
noncomputable section
open MeasureTheory
namespace Flatness.Local
variable {n : ℕ}

theorem continuous_chartPoint (x : Point n) (r : ℝ) : Continuous (chartPoint x r) := by
  apply continuous_pi
  intro i
  unfold chartPoint
  fun_prop

/-- View the first and second blocks as real and imaginary parts. -/
def binLinear (n : ℕ) : V (n+n) ≃ₗ[ℝ] Point n where
  toFun y i := (y (Fin.castAdd n i) : ℂ) + (y (Fin.natAdd n i) : ℂ) * Complex.I
  invFun z := Fin.append (fun i => (z i).re) (fun i => (z i).im)
  left_inv y := by
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.add_im,Complex.mul_im,mul_zero,mul_one,zero_add,add_zero,
      sub_zero,Fin.append_castAdd_natAdd]
  right_inv z := by
    funext i
    simp only [Fin.append_left,Fin.append_right,Complex.re_add_im]
  map_add' y z := by
    funext i
    simp only [Pi.add_apply,Complex.ofReal_add]
    ring
  map_smul' r y := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
    ring

theorem chart_integral (x : Point n) {r : ℝ} (hr : 0 < r) (f : Point n → ℝ)
    (s : Set (Point n)) :
    IntegrableOn f s volume ↔
      IntegrableOn (fun y => f (chartPoint x r y)) (chartPoint x r ⁻¹' s) volume := by
  let e : V (n+n) ≃L[ℝ] Point n :=
    ((binLinear n).trans (LinearEquiv.smulOfNeZero ℝ (Point n) r hr.ne')).toContinuousLinearEquiv
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hx : MeasurableEmbedding (fun z => x+z) :=
    (MeasurableEquiv.addLeft x).measurableEmbedding
  haveI := e.isAddHaarMeasure_map volume
  have hchart : chartPoint x r = (fun z => x+z) ∘ e := by
    funext y i
    change x i + (r:ℂ) * (binLinear n y i) = x i + r • (binLinear n y i)
    rw [Complex.real_smul]
  rw [hchart,Set.preimage_comp]
  change IntegrableOn f s volume ↔ IntegrableOn ((f ∘ (fun z => x+z)) ∘ e)
    (e ⁻¹' ((fun z => x+z) ⁻¹' s)) volume
  rw [← he.integrableOn_map_iff, ← (measurePreserving_add_left volume x).integrableOn_comp_preimage hx]
  constructor
  · intro h
    rw [Measure.isAddLeftInvariant_eq_smul (volume.map e) volume,
      IntegrableOn,Measure.restrict_smul]
    exact Integrable.smul_measure_nnreal h
  · intro h
    rw [Measure.isAddLeftInvariant_eq_smul volume (volume.map e),
      IntegrableOn,Measure.restrict_smul]
    exact Integrable.smul_measure_nnreal h

end Flatness.Local
