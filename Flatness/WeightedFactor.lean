import CConvexGromov.Foundations.Pluripotential
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The radial correction for a prescribed positive loss. The input is
weighted by the inverse Levi lower bound and the output by the corrected
weight itself. The logarithmic correction is finite even at the origin. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory CConvexGromov
open scoped ENNReal
namespace Flatness.Weighted
variable {n : ℕ} {ε : ℝ}

def correction (ε : ℝ) (z : Cn n) :=
  (2-ε) * Real.log (1 + ‖z‖^2)

def adjusted (ε : ℝ) (φ : Cn n → EReal) (z : Cn n) : EReal :=
  φ z - (correction ε z : EReal)

lemma correction_smooth (ε : ℝ) (n : ℕ) : ContDiff ℝ 2 (correction (n := n) ε) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ (n := 2))).log
    fun z => by positivity)

lemma adjusted_le (he : ε ≤ 1) (φ : Cn n → EReal) (z : Cn n) :
    adjusted ε φ z ≤ φ z := by
  have h : (0 : ℝ) ≤ correction ε z :=
    mul_nonneg (by linarith) (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
  have ht := EReal.sub_le_sub (le_refl (φ z)) (EReal.coe_nonneg.mpr h)
  simpa only [adjusted, sub_zero] using ht

lemma adjusted_mono {φ ψ : Cn n → EReal} {z : Cn n} (h : φ z ≤ ψ z) (ε : ℝ) :
    adjusted ε φ z ≤ adjusted ε ψ z :=
  EReal.sub_le_sub h le_rfl

lemma exp_neg_adjusted (ε : ℝ) (φ : Cn n → EReal) (z : Cn n) :
    EReal.exp (-(adjusted ε φ z)) =
      ENNReal.ofReal ((1 + ‖z‖^2) ^ (2-ε)) * EReal.exp (-φ z) := by
  rw [adjusted, EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)),
    EReal.exp_add, EReal.exp_coe, Real.rpow_def_of_pos (by positivity)]
  unfold correction
  rw [mul_comm (2-ε), mul_comm]

lemma smooth_output (ε : ℝ) (z : Cn n) (y : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-(y : EReal)) =
      ENNReal.ofReal (a * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
        EReal.exp (-((y - correction ε z : ℝ) : EReal)) := by
  have ht := exp_neg_adjusted ε (fun _ => (y : EReal)) z
  change EReal.exp (-((y - correction ε z : ℝ) : EReal)) = _ at ht
  rw [ht, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg ha (Real.rpow_nonneg (by positivity) _)),
    mul_assoc a ((1 + ‖z‖ ^ 2) ^ (-2 : ℝ)), ← Real.rpow_add (by positivity)]
  rw [show (-2:ℝ) + (2-ε) = -ε by ring]

lemma ennreal_weight_factor (ε : ℝ) {a : ℝ} (ha : 0 ≤ a) (z : Cn n) (y : ℝ) :
    ENNReal.ofReal (a * ((1 + ‖z‖ ^ 2) ^ (-ε/2) * Real.exp (-y / 2)) ^ 2) =
      ENNReal.ofReal (a * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) * EReal.exp (-(y : EReal)) := by
  have hp : (0:ℝ) < 1 + ‖z‖^2 := by positivity
  have h : ((1 + ‖z‖ ^ 2) ^ (-ε/2) * Real.exp (-y / 2)) ^ 2 =
      (1 + ‖z‖ ^ 2) ^ (-ε : ℝ) * Real.exp (-y) := by
    rw [mul_pow,sq,← Real.rpow_add hp,sq (Real.exp _),← Real.exp_add]
    ring_nf
  rw [h, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg ha (Real.rpow_nonneg hp.le _)),
    ← EReal.coe_neg, EReal.exp_coe]

lemma aestronglyMeasurable_weight_sqrt (ε : ℝ) {K : Set (Cn n)}
    {y : Cn n → ℝ} (hy : AEStronglyMeasurable y (volume.restrict K)) :
    AEStronglyMeasurable (fun z => (1 + ‖z‖ ^ 2) ^ (-ε/2) * Real.exp (-y z / 2))
      (volume.restrict K) := by
  have h1 : Continuous (fun z : Cn n => (1 + ‖z‖ ^ 2) ^ (-ε/2)) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun z =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
  have h2 : Continuous (fun t : ℝ => Real.exp (-t / 2)) :=
    Real.continuous_exp.comp (continuous_neg.div_const 2)
  exact h1.aestronglyMeasurable.mul (h2.comp_aestronglyMeasurable hy)

lemma root_weight_le_one (he : 0 < ε) (z : Cn n) :
    (1 + ‖z‖ ^ 2) ^ (-ε/2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)

lemma weight_antitone (he : 0 < ε) {R r : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    (1 + R ^ 2) ^ (-ε : ℝ) ≤ (1 + r ^ 2) ^ (-ε : ℝ) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)

lemma norm_coercive {x y : ℝ} {q : ℕ} (he : 0 < ε) (hy : 0 ≤ y)
    (h : ε * ((q:ℝ)+1) * x^2 ≤ y^2) : x ≤ Real.sqrt ε⁻¹ * y := by
  have ha : ε * x ^ 2 ≤ y ^ 2 := by
    have hq : ε ≤ ε * ((q:ℝ)+1) := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
    exact (mul_le_mul_of_nonneg_right hq (sq_nonneg x)).trans h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (le_inv_mul_iff₀ he).mpr ha

end Flatness.Weighted
