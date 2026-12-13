import Flatness.PshAtoms
import Flatness.PshDomain
import Catlin.Standard.Psh.W9Basic

/-! Decreasing limits give singular plurisubharmonic representatives
of the real logarithmic weights, including the extra variable in the
proof of the maximum rule. -/
noncomputable section
open Catlin Catlin.Standard.Psh MeasureTheory Filter MvPolynomial
namespace Flatness.Local
variable {n : ℕ} {ψ u v : Weight n}

lemma OnLines.continuousPSH (h : OnLines ψ) :
    CConvexGromov.IsContinuousPSH Set.univ
      (fun z : Cn n => ψ (WithLp.ofLp z)) := by
  refine ⟨(h.1.comp (PiLp.continuous_ofLp _ _)).continuousOn, ?_⟩
  intro a b _
  have hc := h.2 (WithLp.ofLp a) (WithLp.ofLp b)
  simp only [Real.circleAverage_def, circleMap, Complex.ofReal_one, one_mul, zero_add, smul_eq_mul]
    at hc
  exact hc

theorem PshRep.psh (h : PshRep ψ) :
    ∃ φ : Cn n → EReal, IsERealPshOn Set.univ φ ∧
      ∀ᵐ z ∂(volume : Measure (Point n)), φ (WithLp.toLp 2 z) = (ψ z : EReal) := by
  obtain ⟨p,hp,ht,ha⟩ := h
  let F : ℕ → Cn n → EReal := fun m z => ((p m (WithLp.ofLp z) : ℝ) : EReal)
  have hF (m : ℕ) : IsERealPshOn Set.univ (F m) :=
    (isContinuousPSH_iff_isERealPshOn (hp m).continuousPSH.1).mp (hp m).continuousPSH
  have hanti (z : Cn n) : Antitone (fun m => F m z) :=
    fun i j hij => EReal.coe_le_coe_iff.mpr (ht hij _)
  refine ⟨fun z => ⨅ m, F m z,
    isERealPshOn_iInf_of_antitone hF (fun z _ => hanti z), ?_⟩
  filter_upwards [ha] with z hz
  refine tendsto_nhds_unique (tendsto_atTop_iInf (hanti (WithLp.toLp 2 z))) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hz] with m hm
  exact congrArg (fun t : ℝ => (t : EReal)) hm.symm

theorem LogForm.psh (h : LogForm ψ) :
    ∃ φ : Cn n → EReal, IsERealPshOn Set.univ φ ∧
      ∀ᵐ z ∂(volume : Measure (Point n)), φ (WithLp.toLp 2 z) = (ψ z : EReal) :=
  h.rep.psh

/-- The affine tail is the base variable and the zeroth coordinate is
the auxiliary complex variable. Both logarithmic poles are included. -/
theorem slice_psh (hψ : LogForm ψ) (hu : LogForm u) (hv : LogForm v)
    {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    ∃ φ : Cn (n+1) → EReal, IsERealPshOn Set.univ φ ∧
      ∀ᵐ y ∂(volume : Measure (Point (n+1))), φ (WithLp.toLp 2 y) =
        ((2 * (a * ψ (fun i => y i.succ) + max
          (a * u (fun i => y i.succ) + N * Real.log ‖y 0‖)
          (a * v (fun i => y i.succ))) + 2 * Real.log ‖y 0 - 1‖ : ℝ) : EReal) := by
  have ht : PshRep (fun y : Point (n+1) => Real.log ‖y 0‖) := by
    refine (PshRep.log_polynomial (n := n+1) (X 0)).congr (Eventually.of_forall fun y => ?_)
    rw [L,eval_X]
  have ht' : PshRep (fun y : Point (n+1) => Real.log ‖y 0 - 1‖) := by
    refine (PshRep.log_polynomial (n := n+1) (X 0 - 1)).congr (Eventually.of_forall fun y => ?_)
    rw [L,map_sub,eval_X,map_one]
  have hmax := ((hu.rep.tail.scale ha).add (ht.scale (Nat.cast_nonneg (α := ℝ) N))).max
    (hv.rep.tail.scale ha)
  exact ((((hψ.rep.tail.scale ha).add hmax).scale zero_le_two).add
    (ht'.scale zero_le_two)).psh

end Flatness.Local
