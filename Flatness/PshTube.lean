import Flatness.Psh
import Flatness.DivisionGrowth

/-! The logarithmic tube weight for division. Outside the null set of
the first coordinate of the normal map its logarithm is a maximum
of unrestricted logarithmic weights. -/
noncomputable section
open Catlin Catlin.Standard.Psh MeasureTheory Filter Real
namespace Flatness.Local
variable {n d k M : ℕ}

lemma tube_rep (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n)
    (M : ℕ) (hd : 0 < d) : PshRep (Division.tubeLog e x M) := by
  have hl := (LogForm.linear e x).rep
  have hr := (LogForm.radius x).rep.scale (Nat.cast_nonneg (α := ℝ) M)
  refine (hl.max hr).congr ?_
  let A := (LinearMap.fst ℂ (Point d) (Point k)).comp e.toLinearEquiv.toLinearMap
  have hA : Function.Surjective A := fun y => ⟨e.symm (y,0), by simp [A]⟩
  let i : Fin d := ⟨0,hd⟩
  filter_upwards [nullLoci n _ (ne_linearAtom A hA x i)] with z hz
  rw [eval_linearAtom] at hz
  have hu : (e (z-x)).1 ≠ 0 := fun h => hz (congrFun h i)
  have hv : z-x ≠ 0 := fun h => hu (by rw [h,map_zero]; rfl)
  unfold radial Division.tubeLog
  rw [← log_pow]
  rcases le_total ‖(e (z-x)).1‖ (‖z-x‖^M) with h|h
  · rw [max_eq_right h,max_eq_right (log_le_log (norm_pos_iff.mpr hu) h)]
  · rw [max_eq_left h,max_eq_left (log_le_log (pow_pos (norm_pos_iff.mpr hv) _) h)]

theorem tube_psh (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n)
    {ψ : Weight n} (hψ : LogForm ψ) (_hM : 0 < M) (_hn : 0 < n) (hd : 0 < d) :
    ∃ Φ : Cn n → EReal, IsERealPshOn Set.univ Φ ∧
      ∀ᵐ z ∂(volume : Measure (Point n)), Φ (WithLp.toLp 2 z) =
        ((2 * ψ z + (2*(d:ℝ)+1) * Division.tubeLog e x M z : ℝ) : EReal) :=
  ((hψ.rep.scale zero_le_two).add ((tube_rep e x M hd).scale
    (show 0 ≤ 2*(d:ℝ)+1 by positivity))).psh

end Flatness.Local
