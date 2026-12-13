import Flatness.Constants
import Flatness.Minkowski
import Flatness.Difference
import Flatness.Mahler
import Flatness.Solved

/-! Explicit dimension-dependent bounds on both optimal constants. -/
open Set Real MeasureTheory
open scoped Pointwise
noncomputable section
namespace Flatness

variable {n : ℕ} {K : Set (V n)}

theorem volume_laws (hk : IsCompact K)
    (hv : Convex ℝ K) (hi : 0 ∈ interior K) {w : ℝ} (hw : 0 < w) : VolumeLaws K w := by
  constructor
  · exact fun hK _ _ _ q => polar_volume hw (width_project q hK)
  · intro d hd _ q
    let Q := q.q '' K
    have hc : IsCompact Q := hk.image q.q.continuous_of_finiteDimensional
    have hc' : IsCompact (Q-Q) := by rw [sub_eq_add_neg]; exact hc.add hc.neg
    have h0 : (0 : V d) ∈ Q := ⟨0,interior_subset hi,map_zero _⟩
    have hsub : Q ⊆ Q-Q := fun x hx => mem_sub.mpr ⟨x,hx,0,h0,sub_zero _⟩
    have hcv := hv.linear_image q.q
    apply volume_product d hd (Q-Q) hc' (hcv.sub hcv)
    · intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
      exact mem_sub.mpr ⟨b,hb,a,ha,(neg_sub _ _).symm⟩
    · exact (projection_positive hk hi q).trans_le
        (ENNReal.toReal_mono hc'.measure_lt_top.ne (measure_mono hsub))
  · exact fun _ _ _ q => difference_bound (hk.image q.q.continuous_of_finiteDimensional)
      (hv.linear_image q.q) (projection_positive hk hi q)

theorem rank_bound (hn : 0 < n) (hK : Body K) :
    largest K ≤ radius K ∧ radius K ≤ constant * rankSum n (coeff (profile K)) := by
  obtain ⟨a,ha⟩ := hK.2.2
  obtain ⟨hk,hv,hi⟩ := center hK ha
  simpa only [largest_shift, radius_shift, profile_shift,constant] using (local_data hn).rank hk hv hi

theorem subspace_orders (hn : 0 < n) :
    (harmonic n : ℝ) ≤ C_KL n ∧ C_KL n ≤ 3 * exp 1 ^ 3 * (harmonic n : ℝ) := by
  have hh : 0 ≤ (harmonic n : ℝ) := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    exact Finset.sum_nonneg fun i _ => by positivity
  have hu : 3 * exp 1 ^ 3 * (harmonic n : ℝ) ∈ uniformConstants n :=
    ⟨by positivity,fun K hK => subspace_bound_of_rank (rank_bound hn hK).2⟩
  exact ⟨harmonic_le_C_KL hn,
    csInf_le (show BddBelow (uniformConstants n) from ⟨0,fun _ h => h.1⟩) hu⟩

theorem classic_orders (hn : 0 < n) :
    (n:ℝ) ≤ Flt n ∧ Flt n ≤ 24 * exp 1 ^ 2 / π * n := by
  have hlo := dimension_mem_hollowWidths hn
  have hhi : 24 * exp 1 ^ 2 / π * n ∈ upperBounds (hollowWidths n) := by
    rintro w ⟨K,hK,hh,hW⟩
    by_cases hw : 0 < w
    · obtain ⟨a,ha⟩ := hK.2.2
      obtain ⟨hk,hv,hi⟩ := center hK ha
      exact (local_data hn).classic hk hv hi (shift_misses hh a) hw (width_shift hW a)
        (volume_laws hk hv hi hw)
    · exact (le_of_not_gt hw).trans (by positivity)
  exact ⟨dimension_le_Flt hn, csSup_le ⟨_,hlo⟩ hhi⟩

theorem logarithmic_bounds (hn : 0 < n) :
    log ((n:ℝ)+1) ≤ C_KL n ∧ C_KL n ≤ 3 * exp 1 ^ 3 * (1 + log n) := by
  obtain ⟨hl,hu⟩ := subspace_orders hn
  exact ⟨(show log ((n:ℝ)+1) ≤ (harmonic n:ℝ) by
      simpa using log_add_one_le_harmonic n).trans hl,
    hu.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity))⟩

end Flatness
