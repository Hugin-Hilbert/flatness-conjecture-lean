import Flatness.Annulus
import Flatness.Torus

/-! A finite integral in the logarithmic radius rules out negative modes
and modes above N. Unlike a polynomial expansion, the initial angular
family can have arbitrary integer frequencies. -/
open Real MeasureTheory Set
noncomputable section
namespace Flatness.Local

def exponent (N : ℕ) (k : ℤ) (a p u v y : ℝ) : ℝ :=
  -2 * (a*p + max (a*u + N*y) (a*v)) + 2*((k:ℝ)+1)*y - 2*log (1+exp (2*y))

lemma exponent_left {N : ℕ} {k : ℤ} {y : ℝ} (hk : k < 0) (hy : y ≤ 0) (a p u v : ℝ) :
    -2*(a*p + max (a*u) (a*v)) - 2*log 2 ≤ exponent N k a p u v y := by
  have hm : max (a*u + N*y) (a*v) ≤ max (a*u) (a*v) :=
    max_le_max (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy)) le_rfl
  have hky := mul_nonneg_of_nonpos_of_nonpos
    (show (k:ℝ)+1 ≤ 0 by exact_mod_cast (show k+1 ≤ 0 by omega)) hy
  have hj := jacobian_log y
  rw [abs_of_nonpos hy] at hj
  unfold exponent
  linarith

lemma exponent_right {N : ℕ} {k : ℤ} {y : ℝ} (hk : (N:ℤ) < k) (hy : 0 ≤ y) (a p u v : ℝ) :
    -2*(a*p + max (a*u) (a*v)) - 2*log 2 ≤ exponent N k a p u v y := by
  have hm : max (a*u + N*y) (a*v) ≤ max (a*u) (a*v) + N*y :=
    max_le (add_le_add_left (le_max_left _ _) _)
      ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity)))
  have hky := mul_le_mul_of_nonneg_right
    (show (N:ℝ)+1 ≤ k by exact_mod_cast (show (N:ℤ)+1 ≤ k by omega)) hy
  have hj := jacobian_log y
  rw [abs_of_nonneg hy] at hj
  unfold exponent
  linarith

lemma divergence {f : ℝ → ℝ} {A : Set ℝ} (hm : MeasurableSet A) (hv : volume A = ⊤)
    {C : ℝ} (hc : 0 < C) (h : ∀ y ∈ A, C ≤ f y) :
    (∫⁻ y : ℝ, ENNReal.ofReal (f y)) = ⊤ := by
  have hb : (∫⁻ y : ℝ, A.indicator (fun _ => ENNReal.ofReal C) y) ≤
      ∫⁻ y : ℝ, ENNReal.ofReal (f y) := by
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (h y hy)
    · rw [indicator_of_notMem hy]
      exact bot_le
  rw [lintegral_indicator hm,setLIntegral_const,hv,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hb
  exact top_unique hb

lemma frequency_interval {N : ℕ} {k : ℤ} {a p u v c : ℝ} (hc : 0 < c)
    (h : (∫⁻ y : ℝ, ENNReal.ofReal (c * exp (exponent N k a p u v y))) < ⊤) :
    0 ≤ k ∧ k ≤ (N : ℤ) := by
  let C := c * exp (-2*(a*p + max (a*u) (a*v)) - 2*log 2)
  have hC : 0 < C := mul_pos hc (exp_pos _)
  constructor
  · by_contra! he
    exact h.ne (divergence measurableSet_Iic (volume_Iic (a := 0)) hC fun y hy =>
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (exponent_left he hy _ _ _ _)) hc.le)
  · by_contra! he
    exact h.ne (divergence measurableSet_Ici (volume_Ici (a := 0)) hC fun y hy =>
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (exponent_right he hy _ _ _ _)) hc.le)

def circleRadial (H : TorusFamily 1) (N : ℕ) (a p u v : ℝ) : ENNReal :=
  ∫⁻ y : ℝ, ENNReal.ofReal (energy (H.F (complexVec (fun _ => y))) *
     exp (logEnergy N 0 a p u v y))

theorem circle_mode (H : TorusFamily 1) (w : Z 1) (N : ℕ) (a p u v : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal (‖coeffL w (H.F 0)‖^2 * exp (exponent N (w 0) a p u v y)))
      ≤ circleRadial H N a p u v := by
  unfold circleRadial
  apply lintegral_mono
  intro y
  have he := coeff_le_energy w (H.F (complexVec (fun _ => y)))
  rw [H.propagate,norm_mul,mul_pow,Complex.norm_exp_ofReal] at he
  simp only [dot,Fin.sum_univ_one] at he
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  apply le_of_eq
  rw [mul_comm (exp _ ^ 2),mul_assoc,sq (exp _),← exp_add,← exp_add]
  congr 2
  unfold exponent logEnergy
  push_cast
  ring

end Flatness.Local
