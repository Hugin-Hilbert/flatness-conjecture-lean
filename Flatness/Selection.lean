import Flatness.RankSum
import Mathlib.Algebra.Order.Floor.Semiring

/-! From asymptotic availability of independent monomials to one finite cut. -/
noncomputable section
open Filter
namespace Flatness

def abundance (D : ℕ → ℕ) (d : ℕ) (R : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → c * R < 1 → ∀ᶠ m : ℕ in atTop, (c * m)^d < (D m : ℝ)

def density (E d : ℕ) := root d (multiplicity E d) / scale d

lemma density_pos {E d : ℕ} (h : d ≤ E) : 0 < density E d :=
  div_pos (Real.rpow_pos_of_pos (by exact_mod_cast multiplicity_pos h) _) (scale_pos d)

lemma jetCount_le (E l : ℕ) {d : ℕ} (hd : 0 < d) :
    (jetCount E d l : ℝ) ≤ (density E d * ((l+d-1 : ℕ) : ℝ)) ^ d := by
  unfold jetCount density
  rw [Nat.cast_mul, mul_pow, div_pow, root_pow hd (by positivity),
      scale, root_pow hd (by positivity), div_mul_eq_mul_div]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div d (l+d-1)) (by positivity)

/-- Choose l by rounding up. The gap between γ and 1 absorbs all d rounding
terms for large m. No convergence assumption on the full sequence of dimensions
is necessary. -/
theorem select_orders {D : ℕ → ℕ} {E d : ℕ} {R γ : ℝ}
    (hd : 0 < d) (he : d ≤ E) (hr : 0 < R) (hg : 0 < γ) (hg' : γ < 1)
    (hD : abundance D d R) :
    ∃ m l : ℕ, 0 < m ∧ 0 < l ∧ jetCount E d l < D m ∧
      γ * m ≤ l * (density E d * R) := by
  let a := γ / (density E d * R)
  have hu := density_pos he
  have hden := mul_pos hu hr
  have ha : 0 < a := div_pos hg hden
  obtain ⟨b, hab, hb⟩ := exists_between
    (show a < 1 / (density E d * R) from div_lt_div_of_pos_right hg' hden)
  have hgap : 0 < b-a := sub_pos.mpr hab
  have hc : density E d * b * R < 1 := by
    rw [mul_comm (density E d), mul_assoc]
    exact (lt_div_iff₀ hden).mp hb
  obtain ⟨k,hk⟩ := exists_nat_gt ((d:ℝ)/(b-a))
  obtain ⟨m, hm, hkm, hm0⟩ := ((hD (density E d*b) (mul_pos hu (ha.trans hab)) hc).and
    ((eventually_ge_atTop k).and (eventually_gt_atTop 0))).exists
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hdk : (d : ℝ) < m * (b-a) :=
    (div_lt_iff₀ hgap).mp (hk.trans_le (by exact_mod_cast hkm))
  let l := ⌈a * m⌉₊
  have hlo : a * m ≤ l := Nat.le_ceil _
  have hhi : (l:ℝ) < a * m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hl : 0 < l := by exact_mod_cast ((mul_pos ha hm').trans_le hlo)
  refine ⟨m,l,hm0,hl,?_,?_⟩
  · have hbound : ((l+d-1:ℕ):ℝ) ≤ b*m := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    have hjet : (jetCount E d l : ℝ) < D m := by
      refine (jetCount_le E l hd).trans_lt (lt_of_le_of_lt ?_ hm)
      rw [mul_assoc (density E d) b]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hbound hu.le) _
    exact_mod_cast hjet
  · apply (div_le_iff₀ hden).mp
    rwa [mul_div_right_comm]
end Flatness
