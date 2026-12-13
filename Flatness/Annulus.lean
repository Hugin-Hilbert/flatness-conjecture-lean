import Flatness.TestLimit

/-! Split a maximum using one coefficient of a polynomial in the extra
complex variable. Write its radius as exp y. The moving interval in y
has length one, so the bound is uniform in the base point. -/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace Flatness.Local

def logEnergy (N k : ℕ) (a p u v y : ℝ) : ℝ :=
  -2 * (a*p + max (a*u + N*y) (a*v)) + 2*((k:ℝ)+1)*y - 2*log (1+exp (2*y))

def loss (N k : ℕ) (a M : ℝ) : ℝ :=
  2*k + 2 + 2*log 2 + 4*a*(N:ℝ)⁻¹*M

lemma jacobian_log (y : ℝ) : log (1+exp (2*y)) ≤ log 2 + (y+|y|) := by
  have h1 : 1 ≤ exp (y+|y|) := one_le_exp (by linarith [neg_le_abs y])
  have h2 : exp (2*y) ≤ exp (y+|y|) := exp_le_exp.mpr (by linarith [le_abs_self y])
  have h := log_le_log (by positivity : 0 < 1+exp (2*y))
    (show 1+exp (2*y) ≤ 2*exp (y+|y|) by linarith)
  rwa [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h

lemma logEnergy_lower {N k : ℕ} (hN : 0 < N) {a p u v y M : ℝ} (ha : 0 < a)
    (hu : u ≤ M) (hv : v ≤ M)
    (hy : y ∈ Set.Icc (a*(N:ℝ)⁻¹*(v-u)-1) (a*(N:ℝ)⁻¹*(v-u))) :
    let q := (k:ℝ)/N
    (-2)*(a*p + a*(q-(N:ℝ)⁻¹)*u + a*(1-q-(N:ℝ)⁻¹)*v) - loss N k a M
      ≤ logEnergy N k a p u v y := by
  let h := a*(N:ℝ)⁻¹
  have hp : 0 < h := by unfold h; positivity
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hmax : a*u + N*y ≤ a*v := by
    have h0 := mul_le_mul_of_nonneg_left hy.2 hn.le
    rw [show (N:ℝ)*(a*(N:ℝ)⁻¹*(v-u)) = a*(v-u) by field_simp] at h0
    linarith
  have habs : |y| ≤ h*(2*M-u-v)+1 := by
    change h*(v-u)-1 ≤ y ∧ y ≤ h*(v-u) at hy
    rw [abs_le]
    constructor <;> nlinarith
  have hk := mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg (α := ℝ) k)
  dsimp only
  unfold logEnergy loss
  rw [max_eq_right hmax,div_eq_mul_inv]
  unfold h at habs
  linarith only [jacobian_log y,habs,hk]

lemma coefficient_bound {N k : ℕ} (hN : 0 < N) {a p u v M b c : ℝ} (ha : 0 < a)
    (hu : u ≤ M) (hv : v ≤ M) (hb : 0 < b) (hc : b ≤ c) :
    let q := (k:ℝ)/N
    ENNReal.ofReal ((b^2 * exp (-loss N k a M)) *
      exp (-2*(a*p + a*(q-(N:ℝ)⁻¹)*u + a*(1-q-(N:ℝ)⁻¹)*v))) ≤
        ∫⁻ y : ℝ, ENNReal.ofReal (c^2 * exp (logEnergy N k a p u v y)) := by
  let A := a*(N:ℝ)⁻¹*(v-u)
  let I := Set.Icc (A-1) A
  have hm : MeasurableSet I := measurableSet_Icc
  have hvol : volume I = 1 := by simp [I,Real.volume_Icc]
  let q := (k:ℝ)/N
  let r := -2*(a*p + a*(q-(N:ℝ)⁻¹)*u + a*(1-q-(N:ℝ)⁻¹)*v)
  let D := ENNReal.ofReal ((b^2 * exp (-loss N k a M)) * exp r)
  change D ≤ _
  calc
    _ = ∫⁻ y : ℝ, I.indicator (fun _ => D) y := by
      rw [lintegral_indicator hm,setLIntegral_const,hvol,mul_one]
    _ ≤ _ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ I
      · rw [Set.indicator_of_mem hy]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc,← exp_add,add_comm (-loss N k a M),← sub_eq_add_neg]
        exact mul_le_mul (pow_le_pow_left₀ hb.le hc 2)
          (exp_le_exp.mpr (logEnergy_lower hN ha hu hv hy)) (exp_pos _).le (sq_nonneg _)
      · rw [Set.indicator_of_notMem hy]
        exact bot_le

end Flatness.Local
