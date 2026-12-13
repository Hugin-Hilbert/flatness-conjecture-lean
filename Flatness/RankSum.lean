import Flatness.Counts
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Section 6. Exact summation of charges on real subintervals of [0,n]. -/
noncomputable section
open Finset Real
namespace Flatness

/-- Slot i represents the interval (i, i+1]. -/
def suffix (n : ℕ) (A : ℕ → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then (Icc (i+1) n).sup' (nonempty_Icc.mpr h) A else 0

def rankSum (n : ℕ) (A : ℕ → ℝ) := ∑ i ∈ range n, suffix n A i

lemma le_suffix {i d n : ℕ} (A : ℕ → ℝ) (hi : i < d) (hd : d ≤ n) :
    A d ≤ suffix n A i := by
  rw [suffix, dif_pos (hi.trans_le hd)]
  exact le_sup' A (mem_Icc.mpr ⟨hi, hd⟩)

lemma suffix_le {i n : ℕ} {A : ℕ → ℝ} (hi : i < n) {c : ℝ}
    (h : ∀ d, i < d → d ≤ n → A d ≤ c) : suffix n A i ≤ c := by
  rw [suffix, dif_pos hi, sup'_le_iff]
  exact fun d hd => h d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2

def slot (t : ℝ) (i : ℕ) : ℝ := min 1 (max 0 (t-i))

lemma slot_eq (t : ℝ) (i : ℕ) :
    slot t i = max 0 (t-i) - max 0 (t-↑(i+1)) := by
  unfold slot
  push_cast
  rcases le_total t i with h|h
  · rw [max_eq_left (by linarith : t - i ≤ 0),
        max_eq_left (by linarith : t - (i + 1 : ℝ) ≤ 0)]
    norm_num
  rw [max_eq_right (by linarith : 0 ≤ t - i)]
  rcases le_total t (i+1 : ℝ) with h'|h'
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring

lemma slot_mono {s t : ℝ} (h : s ≤ t) (i : ℕ) : slot s i ≤ slot t i := by
  unfold slot
  gcongr

lemma slot_zero {t : ℝ} {i : ℕ} (h : t ≤ i) : slot t i = 0 := by
  rw [slot, max_eq_left (sub_nonpos.mpr h)]
  norm_num

lemma slots_sum {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (hn : t ≤ n) :
    ∑ i ∈ range n, slot t i = t := by
  simp_rw [slot_eq]
  rw [← neg_inj, ← sum_neg_distrib]
  simp_rw [neg_sub]
  rw [sum_range_sub (fun k : ℕ => max 0 (t - k))]
  simp [max_eq_left (sub_nonpos.mpr hn), ht]

def budget (n : ℕ) (A : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range n, slot t i * suffix n A i

@[simp] lemma budget_zero (n : ℕ) (A : ℕ → ℝ) : budget n A 0 = 0 := by
  exact sum_eq_zero fun i _ => by rw [slot_zero (by positivity), zero_mul]

@[simp] lemma budget_top (n : ℕ) (A : ℕ → ℝ) : budget n A n = rankSum n A := by
  apply sum_congr rfl
  intro i hi
  have h : (i : ℝ)+1 ≤ n := by exact_mod_cast (mem_range.mp hi : i+1 ≤ n)
  rw [slot, min_eq_left ((show 1 ≤ (n:ℝ) - i by linarith).trans (le_max_right _ _)), one_mul]

lemma budget_mono {n : ℕ} {A : ℕ → ℝ}
    (ha : ∀ d, 0 < d → d ≤ n → 0 ≤ A d) : Monotone (budget n A) := by
  intro x y hxy
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (slot_mono hxy i)
      ((ha n (Nat.zero_le i |>.trans_lt (mem_range.mp hi)) le_rfl).trans
        (le_suffix A (mem_range.mp hi) le_rfl))

/-- A cut with upper endpoint at most d uses only slots whose maximum includes d. -/
theorem cut_charge {n d : ℕ} (A : ℕ → ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d) (hd : d ≤ n) :
    (t-s) * A d ≤ budget n A t - budget n A s := by
  have htn : t ≤ n := ht.trans (by exact_mod_cast hd)
  calc
    _ = ((∑ i ∈ range n, slot t i) - ∑ i ∈ range n, slot s i) * A d := by
        rw [slots_sum (hs.trans hst) htn, slots_sum hs (hst.trans htn)]
    _ ≤ _ := by
      unfold budget
      rw [← sum_sub_distrib, sum_mul, ← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      rw [← sub_mul]
      by_cases hi : i < d
      · exact mul_le_mul_of_nonneg_left (le_suffix A hi hd)
          (sub_nonneg.mpr (slot_mono hst i))
      · have hit : t ≤ i := ht.trans (by exact_mod_cast le_of_not_gt hi)
        rw [slot_zero hit, slot_zero (hst.trans hit), sub_self, zero_mul, zero_mul]

def coeff (R : ℕ → ℝ) (d : ℕ) := R d / scale d

lemma rankSum_le_harmonic {n : ℕ} {R : ℕ → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (hR : ∀ d, 0 < d → d ≤ n → R d ≤ B) :
    rankSum n (coeff R) ≤ exp 1 * B * (harmonic n : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
  apply sum_le_sum
  intro i hi
  apply suffix_le (mem_range.mp hi)
  intro d hid hdn
  have hd : 0 < d := by omega
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  calc
    coeff R d ≤ B / scale d := div_le_div_of_nonneg_right (hR d hd hdn) (scale_pos d).le
    _ ≤ B / ((d:ℝ) / exp 1) :=
      div_le_div_of_nonneg_left hb (by positivity) (scale_lower hd)
    _ = exp 1 * B * (d:ℝ)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity : 0 < ((i+1:ℕ):ℝ))
            (by exact_mod_cast (show i+1 ≤ d from hid)) |>.trans_eq (one_div _)
            |>.trans' (one_div _).symm.le) (by positivity)

lemma rankSum_le_linear {n : ℕ} {A : ℕ → ℝ} {B : ℝ}
    (h : ∀ d, 0 < d → d ≤ n → A d ≤ B) :
    rankSum n A ≤ n * B := by
  calc
    _ ≤ ∑ _i ∈ range n, B := by
      apply sum_le_sum
      intro i hi
      exact suffix_le (mem_range.mp hi) fun d hid hdn => h d (by omega) hdn
    _ = _ := by simp

end Flatness
