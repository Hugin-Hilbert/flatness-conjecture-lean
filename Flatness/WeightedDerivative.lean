import Flatness.BarDeriv
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Flatness.WeightedChange
import CConvexGromov.Foundations.DbarComplex

/-! The coordinate Wirtinger derivative is unchanged by passage from
the supremum norm to the Euclidean norm. -/
noncomputable section
set_option autoImplicit false
open CConvexGromov MeasureTheory
namespace Flatness.Weighted
open Flatness.Local
variable {n : ℕ}

def coords (n : ℕ) : Cn n ≃L[ℂ] Point n :=
  PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)

lemma barDeriv_coord {g : Point n → ℂ} (hg : ContDiff ℝ 1 g)
    (z : Point n) (i : Fin n) :
    dbarPartial i (g ∘ coords n) (WithLp.toLp 2 z) = barDeriv g z i := by
  let e := (coords n).toContinuousLinearMap.restrictScalars ℝ
  have he : HasFDerivAt (g ∘ coords n) ((fderiv ℝ g z).comp e)
      (WithLp.toLp 2 z) :=
    (hg.differentiable one_ne_zero z).hasFDerivAt.comp _
      (e.hasFDerivAt (x := WithLp.toLp 2 z))
  have he' (b : ℂ) : e (EuclideanSpace.single i b) = Pi.single i b := by
    ext j
    change (EuclideanSpace.single i b : Cn n) j = _
    simp [PiLp.single_apply,Pi.single_apply]
  rw [dbarPartial,barDeriv,he.fderiv]
  simp only [ContinuousLinearMap.comp_apply,he']

lemma transfer_input {Φ : Cn n → EReal} {φ : Point n → ℝ}
    (he : ∀ᵐ z ∂(volume : Measure (Point n)), Φ (WithLp.toLp 2 z) = (φ z : EReal))
    {g : Point n → ℂ} (hg : ContDiff ℝ 1 g)
    (hf : (∫⁻ z, ENNReal.ofReal (∑ i, ‖barDeriv g z i‖^2) *
      ENNReal.ofReal (Real.exp (-φ z))) < ⊤) :
    (∫⁻ z in Set.univ, ENNReal.ofReal (∑ i, ‖dbarPartial i (g ∘ coords n) z‖^2) *
      EReal.exp (-Φ z)) < ⊤ := by
  rw [toLp_finite,Set.preimage_univ,setLIntegral_univ]
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hf
  filter_upwards [he] with z hz
  simp only [barDeriv_coord hg,hz,← EReal.coe_neg,EReal.exp_coe]

lemma transfer_output {Φ : Cn n → EReal} {φ : Point n → ℝ}
    (he : ∀ᵐ z ∂(volume : Measure (Point n)), Φ (WithLp.toLp 2 z) = (φ z : EReal))
    {g : Point n → ℂ} {H : Cn n → ℂ} (hd : DifferentiableOn ℂ H Set.univ)
    (hi : (∫⁻ z in Set.univ, ENNReal.ofReal (‖H z - (g ∘ coords n) z‖ ^ 2 *
      (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-Φ z)) < ⊤) :
    ∃ G : Point n → ℂ, Differentiable ℂ G ∧
      (∫⁻ z, ENNReal.ofReal (‖g z - G z‖ ^ 2 *
        (1 + ∑ i, ‖z i‖ ^ 2) ^ (-2 : ℝ)) * ENNReal.ofReal (Real.exp (-φ z))) < ⊤ := by
  refine ⟨H ∘ (coords n).symm, (differentiableOn_univ.mp hd).comp
    (coords n).symm.differentiable, ?_⟩
  rw [toLp_finite,Set.preimage_univ,setLIntegral_univ] at hi
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi
  filter_upwards [he] with z hz
  rw [norm_sub_rev,toLp_norm_sq,hz,← EReal.coe_neg,EReal.exp_coe]
  rfl

end Flatness.Weighted
