import Flatness.Orders

/-! Both lower growth bounds hold without local analytic estimates. -/
open Real Filter Asymptotics
noncomputable section
namespace Flatness

theorem log_le_C_KL {n : ℕ} (hn : 0 < n) : log ((n:ℝ)+1) ≤ C_KL n :=
  (show log ((n:ℝ)+1) ≤ (harmonic n:ℝ) by
    simpa using log_add_one_le_harmonic n).trans (harmonic_le_C_KL hn)

theorem subspace_growth_lower : (fun n : ℕ => log (2 * n : ℝ)) =O[atTop] C_KL := by
  apply IsBigO.of_bound 2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hpos : (0:ℝ) < n := by linarith
  have hlog := log_le_C_KL hn
  have hl : 0 ≤ log (2*n : ℝ) := log_nonneg (by linarith)
  have hc := (log_nonneg (show (1:ℝ) ≤ n+1 by linarith)).trans hlog
  simp only [norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg hc]
  rw [log_mul (by norm_num) hpos.ne']
  exact (add_le_add ((log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ n+1 by linarith)).trans hlog)
    ((log_le_log hpos (show (n:ℝ) ≤ n+1 by linarith)).trans hlog)).trans_eq
      (two_mul _).symm

theorem classic_growth_lower : (fun n : ℕ => (n:ℝ)) =O[atTop] Flt := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hl := dimension_le_Flt hn
  simpa only [norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),one_mul,
    abs_of_nonneg ((Nat.cast_nonneg n).trans hl)] using hl

theorem subspace_growth :
    C_KL =Θ[atTop] (fun n : ℕ => log (2 * n : ℝ)) := by
  refine ⟨IsBigO.of_bound (6 * exp 1 ^ 3) ?_, subspace_growth_lower⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (exp 1)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n h hn
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : 1 ≤ log n := by
    rw [← Real.exp_le_exp, Real.exp_log hnp]
    exact hN.le.trans (by exact_mod_cast h)
  have h₂ : log n ≤ log (2*n : ℝ) := log_le_log hnp (by linarith)
  obtain ⟨hl,hu⟩ := logarithmic_bounds hn
  have hc := (log_nonneg (show (1:ℝ) ≤ n+1 by linarith)).trans hl
  simp only [norm_eq_abs,abs_of_nonneg hc,
    abs_of_nonneg (show 0 ≤ log (2*n : ℝ) by linarith)]
  apply hu.trans
  nlinarith [mul_le_mul_of_nonneg_left (show 1+log n ≤ 2*log (2*n:ℝ) by linarith)
    (show 0 ≤ 3 * exp 1 ^ 3 by positivity)]

theorem classic_growth :
    Flt =Θ[atTop] (fun n : ℕ => (n:ℝ)) := by
  refine ⟨IsBigO.of_bound (24 * exp 1 ^ 2 / π) ?_, classic_growth_lower⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨hl,hu⟩ := classic_orders hn
  simpa only [norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_nonneg ((Nat.cast_nonneg n).trans hl)] using hu

end Flatness
