import Flatness.BinCertificate
import Flatness.GridSeries

/-! Strict decrease along every ray implies finiteness of the integral. -/
noncomputable section
open MeasureTheory Real Set
namespace Flatness.Local.BinData
variable {n k : ℕ} {x : Point n} {ψ v : Weight n} {r : ℝ}
  {D : BinData x ψ v k} {T : Finset (Label k n)}

lemma charge_add (u w : ℝ) (z z' : Label k n) :
    D.charge u w (z+z') = D.charge u w z + D.charge u w z' := by
  simp only [charge,wt,show bin (z+z') = bin z + bin z' from rfl,binDot_add,
    depth,Pi.add_apply,Nat.cast_add,Finset.sum_add_distrib]
  ring

lemma charge_smul (u w : ℝ) (m : ℕ) (z : Label k n) :
    D.charge u w (m • z) = m * D.charge u w z := by
  simp only [charge,wt,show bin (m • z) = m • bin z from rfl,binDot_smul,depth,
    Pi.smul_apply,smul_eq_mul,Nat.cast_mul,← Finset.mul_sum]
  ring

theorem Certificate.sufficient (q : Certificate D r T) (hr : 0 < r)
    (hψ : LogForm ψ) (hv : LogForm v) {u w : ℝ}
    (hn : ∀ d ∈ T, D.charge u w d < 0) :
    IntegrableOn (density (pair ψ v u w)) (Metric.ball x r) volume := by
  obtain ⟨F,hF⟩ := q.spans
  obtain ⟨C,hC,hupper⟩ := q.upper
  have hsum := grid_series q.S T F hF (D.charge u w) (charge_add u w) hn
  let e := (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (n+n)) ℕ).symm
  rw [← e.tsum_eq,ENNReal.tsum_prod'] at hsum
  apply D.integral_of_parts hr hψ hv
  have hb := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r:=C)) hsum
  rw [← ENNReal.tsum_mul_left] at hb
  refine (ENNReal.tsum_le_tsum fun m => ?_).trans_lt hb
  rw [piece]
  refine (mul_le_mul_of_nonneg_left (hupper m) bot_le).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  change _ ≤ q.S.indicator (fun z => ENNReal.ofReal (exp (D.charge u w z))) (Sum.elim m j)
  by_cases h : Sum.elim m j ∈ q.S
  · rw [indicator_of_mem h,indicator_of_mem h,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    exact le_of_eq (by rw [charge, sub_eq_add_neg]; rfl)
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

end Flatness.Local.BinData
