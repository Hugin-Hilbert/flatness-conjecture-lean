import Flatness.Selection

/-! The cubic potential turns loss of radial threshold into rank cost. -/
noncomputable section
open Real
namespace Flatness

structure State (n : ℕ) where
  d : ℕ
  E : ℕ
  tau : ℝ
  dim_le : d ≤ E
  ambient : E ≤ n
  nonneg : 0 ≤ tau
  threshold : tau ≤ E
  at_end : d = 0 → tau = 0

namespace State
variable {n : ℕ}

def u (x : State n) := root 3 ((x.E:ℝ)^2 * x.tau)

theorem u_nonneg (x : State n) : 0 ≤ x.u :=
  Real.rpow_nonneg (mul_nonneg (sq_nonneg _) x.nonneg) _

theorem cube (x : State n) : x.u ^ 3 = (x.E : ℝ)^2 * x.tau :=
  root_pow (by decide) (mul_nonneg (sq_nonneg _) x.nonneg)

theorem u_le (x : State n) : x.u ≤ x.E := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [cube, pow_succ (x.E : ℝ) 2]
  exact mul_le_mul_of_nonneg_left x.threshold (sq_nonneg _)

theorem terminal {x : State n} (hx : x.d = 0) : x.u = 0 := by
  apply le_antisymm _ x.u_nonneg
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) le_rfl
  rw [cube, x.at_end hx]
  simp

theorem drop_le {x y : State n} (he : y.E = x.E) (ht : y.tau ≤ x.tau) :
    y.u ≤ x.u := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) x.u_nonneg
  rw [y.cube, x.cube, he]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

lemma cube_diff {v u d : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hud : u ≤ d) :
    u^3 - v^3 ≤ 3 * d^2 * (u-v) := by
  have hu := hv.trans hvu
  have hvd := hvu.trans hud
  have h₁ := pow_le_pow_left₀ hu hud 2
  have h₂ := pow_le_pow_left₀ hv hvd 2
  have h₃ := mul_le_mul hud hvd hv (hu.trans hud)
  calc
    _ = (u^2 + u*v + v^2) * (u-v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr hvu)

theorem local_cost {x y : State n} {γ s R : ℝ} {l m : ℕ}
    (hd : 0 < x.d) (hu : x.u ≤ x.d) (he : y.E = x.E)
    (hr : 0 ≤ R) (hs : 0 ≤ s) (hm : 0 < m)
    (hl : γ * m ≤ l * (density x.E x.d * R))
    (ht : y.tau + s * l / m ≤ x.tau) :
    y.u ≤ x.u ∧ γ * s ≤ 3 * exp 1 ^ 2 * ((x.u - y.u) * (R / scale x.d)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hd' : (0:ℝ) < x.d := by exact_mod_cast hd
  have hscale := scale_pos x.d
  have hsl : s * l / m ≤ x.tau - y.tau := by linarith
  have hτ : y.tau ≤ x.tau := by linarith [show 0 ≤ s*l/m by positivity]
  have hy := drop_le he hτ
  refine ⟨hy, ?_⟩
  have hc := cube_diff y.u_nonneg hy hu
  rw [x.cube, y.cube, he, ← mul_sub] at hc
  have hp := multiplicity_bound hd x.dim_le
  have hden := density_pos x.dim_le
  calc
    γ*s = (γ*m) * (s/m) := by field_simp
    _ ≤ l * (density x.E x.d * R) * (s/m) :=
        mul_le_mul_of_nonneg_right hl (by positivity)
    _ = s*l/m * (density x.E x.d * R) := by ring
    _ ≤ (x.tau-y.tau) * (density x.E x.d * R) :=
        mul_le_mul_of_nonneg_right hsl (by positivity)
    _ = root x.d (multiplicity x.E x.d) * ((x.tau-y.tau) * (R / scale x.d)) := by
        unfold density; ring
    _ ≤ (exp 1*x.E/x.d)^2 * ((x.tau-y.tau) * (R / scale x.d)) :=
        mul_le_mul_of_nonneg_right hp
          (mul_nonneg (sub_nonneg.mpr hτ) (by positivity))
    _ = ((x.E:ℝ)^2 * (x.tau-y.tau)) * ((exp 1 / x.d)^2 * (R / scale x.d)) := by ring
    _ ≤ 3 * (x.d:ℝ)^2 * (x.u-y.u) * ((exp 1 / x.d)^2 * (R / scale x.d)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

end State
end Flatness
