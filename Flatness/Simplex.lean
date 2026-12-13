import Flatness.Volume

/-! The two lower-bound examples in Section 1. -/
open Finset
noncomputable section
namespace Flatness
variable {n : ℕ}

/-- A simplex in intercept form, with coordinate intercepts 1/aᵢ. -/
def diagonal (a : V n) : Set (V n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, a i * x i ≤ 1}

/-- The least nonnegative representative in every coordinate is a fractional part. -/
theorem diagonal_radius (hn : 0 < n) {a : V n} (ha : ∀ i, 0 < a i) :
    radius (diagonal a) = ∑ i, a i := by
  let s := ∑ i, a i
  have hs : 0 < s := sum_pos (fun i _ => ha i) ⟨⟨0,hn⟩,mem_univ _⟩
  have hc : Covers (diagonal a) s := by
    refine ⟨hs.le,fun b => ⟨fun i => Int.fract (-b i)/s, ⟨?_,?_⟩, fun i => -⌊-b i⌋,?_⟩⟩
    · intro i
      exact div_nonneg (Int.fract_nonneg _) hs.le
    · simp_rw [← mul_div_assoc, ← sum_div]
      rw [div_le_iff₀ hs, one_mul]
      exact sum_le_sum fun i _ => mul_le_of_le_one_right (ha i).le (Int.fract_lt_one _).le
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hs.ne',
        grid, Int.cast_neg]
      linarith [Int.floor_add_fract (-b i)]
  refine le_antisymm (radius_le_of_cover hc) (le_csInf ⟨s,hc⟩ ?_)
  intro r hr
  change Covers (diagonal a) r at hr
  change s ≤ r
  by_contra! hlt
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_one hs).mpr hlt)
  obtain ⟨x,⟨hx,hx'⟩,z,hz⟩ := hr.2 (fun _ => -t)
  have he (i : Fin n) : -t + r*x i = (z i:ℝ) := congrFun hz i
  have hi (i : Fin n) : t ≤ r*x i := by
    have hi : (-1:ℝ) < z i := by linarith [he i, mul_nonneg hr.1 (hx i)]
    have hi' : 0 ≤ z i := by
      have : (-1:ℤ) < z i := by exact_mod_cast hi
      omega
    linarith [he i, show (0:ℝ) ≤ z i by exact_mod_cast hi']
  have hbound : t*s ≤ r := by
    calc
      _ = ∑ i, a i*t := by rw [mul_comm, show s = _ from rfl, sum_mul]
      _ ≤ ∑ i, a i*(r*x i) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (ha i).le
      _ = r * ∑ i, a i*x i := by simp_rw [mul_sum, mul_left_comm r]
      _ ≤ r := mul_le_of_le_one_right hr.1 hx'
  exact (not_lt.mpr hbound) ((div_lt_iff₀ hs).mp ht)

def harmonicBody (n : ℕ) : Set (V n) := diagonal (fun i => ((i.val+1 : ℕ) : ℝ)⁻¹)

theorem harmonic_radius (hn : 0 < n) :
    radius (harmonicBody n) = (harmonic n : ℝ) := by
  rw [harmonicBody, diagonal_radius hn (fun i => by positivity)]
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact Fin.sum_univ_eq_sum_range (fun i => ((i+1:ℕ):ℝ)⁻¹) n

def wide (n : ℕ) : Set (V n) := {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ n}

theorem wide_hollow (hn : 0 < n) : Hollow (wide n) := by
  intro z hz
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hmove (t : ℝ) (ht : |t| < ε) : (fun i => (z i:ℝ)+t) ∈ wide n := by
    apply hb
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    simpa [Real.dist_eq, grid] using ht
  have hm := (hmove (-(ε/2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)).1
  have hp := (hmove (ε/2) (by rw [abs_of_pos (by positivity)]; linarith)).2
  have hone (i : Fin n) : (1:ℝ) ≤ z i := by
    have h : (0:ℝ) < z i := by linarith [hm i]
    have h' : 0 < z i := by exact_mod_cast h
    exact_mod_cast (show (1:ℤ) ≤ z i by omega)
  have hsum : (n:ℝ) ≤ ∑ i, (z i:ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ => hone i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
  linarith [show 0 < (n:ℝ) * (ε/2) by positivity]

lemma wide_vertex (i : Fin n) : Pi.single i (n : ℝ) ∈ wide n := by
  constructor
  · intro j
    by_cases h : j = i <;> simp [h]
  · simp [Pi.single_apply]

theorem wide_lower (n : ℕ) : WidthAtLeast (wide n) n := by
  intro a ha
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have h0 : (0 : V n) ∈ wide n := by simp [wide]
  have hev : evaluates a (Pi.single i (n:ℝ)) = (a i:ℝ) * n := by
    simp [evaluates, Pi.single_apply]
  rcases lt_or_gt_of_ne hi with h|h
  · refine ⟨0,h0,_,wide_vertex i,?_⟩
    rw [hev, show evaluates a 0 = 0 by simp [evaluates]]
    have h' : (a i:ℝ) ≤ -1 := by exact_mod_cast (show a i ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) n)]
  · refine ⟨_,wide_vertex i,0,h0,?_⟩
    rw [hev, show evaluates a 0 = 0 by simp [evaluates], sub_zero]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ a i by omega))

theorem wide_upper (hn : 0 < n) {w : ℝ} (hw : WidthAtLeast (wide n) w) : w ≤ n := by
  let i : Fin n := ⟨0,hn⟩
  have hi : (Pi.single i 1 : Z n) ≠ 0 := fun h =>
    one_ne_zero (α := ℤ) (by simpa using congrFun h i)
  obtain ⟨x,hx,y,hy,hxy⟩ := hw _ hi
  have hev (v : V n) : evaluates (Pi.single i 1) v = v i := by simp [evaluates, Pi.single_apply]
  rw [hev,hev] at hxy
  have hle : x i ≤ n := (single_le_sum (fun j _ => hx.1 j) (mem_univ i)).trans hx.2
  linarith [hy.1 i]

end Flatness
