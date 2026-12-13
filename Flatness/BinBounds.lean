import Flatness.BinData
import Flatness.Tables

/-! The logarithm of the density on a bin differs by a bounded additive
constant from a linear form in its integer labels. -/
open MeasureTheory Set Real
open scoped Function
noncomputable section
namespace Flatness.Local
variable {n k : ℕ} {x : Point n} {ψ v : Weight n} {r : ℝ}

lemma binDot_add (u : V k) (m l : Fin k → ℕ) :
    binDot u (m+l) = binDot u m + binDot u l := by
  simp [binDot, mul_add, Finset.sum_add_distrib]

lemma binDot_smul (u : V k) (t : ℕ) (m : Fin k → ℕ) :
    binDot u (t • m) = t * binDot u m := by
  simp only [binDot, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

namespace BinData
variable (D : BinData x ψ v k)

def wt (u w : ℝ) (m : Fin k → ℕ) :=
  2*(u * binDot D.a m + w * binDot D.b m)

def piece (r u w : ℝ) (m : Fin k → ℕ) : ENNReal :=
  ENNReal.ofReal (exp (D.wt u w m)) * volume (binAt D.S r m)

lemma bin_meas (r : ℝ) (m : Fin k → ℕ) : MeasurableSet (binAt D.S r m) := by
  apply D.sa.measurableSet.preimage
  apply measurable_pi_lambda
  intro i
  cases i
  · exact measurable_const
  · exact measurable_pi_apply _

lemma bin_disjoint (hr : 0 < r) : Pairwise (Disjoint on binAt D.S r) := by
  intro i j hij
  apply disjoint_left.mpr
  intro y hi hj
  rcases D.partition r hr y with h|h
  · exact hij (h.1.unique hi hj)
  · exact h.1 _ hi

lemma bin_mem_ball (hr : 0 < r) {m} {y} (hy : y ∈ binAt D.S r m) :
    chartPoint x r y ∈ Metric.ball x r := by
  rcases D.partition r hr y with h|h
  · exact h.2
  · exact (h.1 _ hy).elim

lemma bin_union (hr : 0 < r) :
    ⋃ m, binAt D.S r m = chartPoint x r ⁻¹' Metric.ball x r := by
  ext y
  rw [mem_iUnion,mem_preimage]
  rcases D.partition r hr y with h|h
  · exact iff_of_true h.1.exists h.2
  · exact iff_of_false (not_exists.mpr h.1) h.2

def integrand (r u w : ℝ) (y : V (n+n)) :=
  ENNReal.ofReal (density (pair ψ v u w) (chartPoint x r y))

theorem comparison (hr : 0 < r) (u w : ℝ) :
    ∃ M : ENNReal, M < ⊤ ∧ ∀ m,
      D.piece r u w m ≤ M * (∫⁻ y in binAt D.S r m, integrand (ψ := ψ) (v := v) (x := x) r u w y) ∧
      (∫⁻ y in binAt D.S r m, integrand (ψ := ψ) (v := v) (x := x) r u w y) ≤ M * D.piece r u w m := by
  obtain ⟨C,hC,hb⟩ := D.approx r hr
  let t := 2*(|u| * C + |w| * C)
  let M := ENNReal.ofReal (exp t)
  refine ⟨M,ENNReal.ofReal_lt_top,fun m => ?_⟩
  have ht (y) (hy : y ∈ binAt D.S r m) :
      |(-2 * pair ψ v u w (chartPoint x r y)) - D.wt u w m| ≤ t := by
    rw [show -2 * pair ψ v u w (chartPoint x r y) - D.wt u w m =
      -2 * (u * (ψ (chartPoint x r y) + binDot D.a m) +
            w * (v (chartPoint x r y) + binDot D.b m)) by unfold pair wt; ring,
      abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb _ y hy).1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hb _ y hy).2 (abs_nonneg _))
  rw [piece,← setLIntegral_const]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (D.bin_meas r m)] with y hy
    unfold integrand density
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [(abs_le.mp (ht y hy)).1]))
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (D.bin_meas r m)] with y hy
    unfold integrand density
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [(abs_le.mp (ht y hy)).2]))

end BinData
end Flatness.Local
