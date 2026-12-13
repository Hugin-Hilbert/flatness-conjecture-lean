import Flatness.WeightedCorrection
import Catlin.Standard.DbarTheory.W9Hormander

/-! Passing from Catlin's differential forms to scalar cutoff data. -/
noncomputable section
set_option autoImplicit false
open Catlin MeasureTheory
open scoped ContDiff
open Catlin.Standard.DbarTheory.Hormander
namespace Flatness.Weighted
variable {n : ℕ} {Ω : Set (Cn n)} {φ ρ : Cn n → EReal} {ε : ℝ} {χ : Cn n → ℂ}

def cutoffForm (χ : Cn n → ℂ) : PQForm n 0 1 :=
  PQForm.ofCoeff (fun _ J => dataCoeff χ J)

lemma cutoffForm_coeff (χ : Cn n → ℂ) (j : Fin n) :
    PQForm.coeff (cutoffForm χ) default (indexOne j) =
      CConvexGromov.dbarPartial j χ :=
  dataCoeff_singleton χ j

lemma cutoffForm_norm (χ : Cn n → ℂ) (z : Cn n) :
    ‖cutoffForm χ z‖ ^ 2 = ∑ j : Fin n, ‖CConvexGromov.dbarPartial j χ z‖ ^ 2 := by
  rw [FormFiber.norm_sq_eq,Fintype.sum_unique,sum_indexOne]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖dataCoeff χ (indexOne j) z‖ ^ 2 = _
  rw [dataCoeff_singleton]

lemma cutoffForm_closed (hΩ : IsOpen Ω) (hχ : ContDiff ℝ 1 χ) :
    IsDistributionalDbar Ω (cutoffForm χ) 0 := by
  intro I J ψ ht
  have he := data_closed hΩ hχ ht J
  have hdz (j : Fin n) : dzbar j ψ = CConvexGromov.dbarPartial j ψ :=
    funext fun z => dzbar_eq_dbarPartial j ψ z
  simp_rw [hdz]
  change (∫ z in Ω, (0:ℂ) * ψ z) =
    -(koszulSign 0 * ∑ i ∈ J.1.attach, wedgeSign J.1 i.1 *
        ∫ z in Ω, dataCoeff χ (MultiIdx.erase J i.1 i.2) z * CConvexGromov.dbarPartial i.1 ψ z)
  rw [he]
  simp

lemma cutoffForm_l2 (hχ : ContDiff ℝ 1 χ)
    (hf : (∫⁻ z in Ω, ENNReal.ofReal (∑ j : Fin n, ‖CConvexGromov.dbarPartial j χ z‖ ^ 2) *
      EReal.exp (-ρ z)) < ⊤) : MemWeightedL2Form Ω ρ (cutoffForm χ) := by
  refine ⟨?_,by simp_rw [cutoffForm_norm]; exact hf⟩
  have hc : Continuous (cutoffForm χ) := by
    refine (PiLp.continuous_toLp 2 (fun _ : FormIdx n 0 1 => ℂ)).comp
      (continuous_pi fun ij => ?_)
    exact continuous_finsetSum _ fun j _ =>
      (CConvexGromov.contDiff_dbarPartial hχ (by norm_num : (0:ℕ∞ω)+1 ≤ 1) j).continuous
  exact hc.aestronglyMeasurable

theorem solver_of_forms (hΩ : IsOpen Ω)
    (solver : ∀ f : PQForm n 0 1, MemWeightedL2Form Ω ρ f →
      IsDistributionalDbar Ω f 0 →
      ∃ θ : Cn n → ℂ, AEStronglyMeasurable θ (volume.restrict Ω) ∧
        (∀ K : Set (Cn n), IsCompact K → K ⊆ Ω → IntegrableOn (fun z => ‖θ z‖ ^ 2) K volume) ∧
        (∀ (j : Fin n) (ψ : Cn n → ℂ), CConvexGromov.IsTestFn Ω ψ →
          (∫ z in Ω, PQForm.coeff f default (indexOne j) z * ψ z) =
            -∫ z in Ω, θ z * dzbar j ψ z) ∧
        (∫⁻ z in Ω, ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
          EReal.exp (-φ z)) < ⊤) :
    ScalarSolver Ω φ ρ ε := by
  intro χ hχ hf
  obtain ⟨θ,hm,hl,hd,hi⟩ := solver _ (cutoffForm_l2 hχ hf) (cutoffForm_closed hΩ hχ)
  refine ⟨θ,hm,hl,?_,hi⟩
  intro j ψ ht
  simpa only [cutoffForm_coeff,dzbar_eq_dbarPartial] using hd j ψ ht

end Flatness.Weighted
