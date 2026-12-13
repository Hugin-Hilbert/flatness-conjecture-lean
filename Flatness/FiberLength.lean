import TSBridge
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Bounding a one-dimensional fiber by its longest interval. A fiber point
has a root within distance r to its right unless every sign test is constant
up to that distance. The degree bound is uniform under all specializations. -/
noncomputable section
open Set MeasureTheory
namespace Flatness.Local

variable {ι : Type*}

def fiberSet (S : Set (Option ι → ℝ)) (p : ι → ℝ) : Set ℝ :=
  {t | (fun o => o.elim t p) ∈ S}

/-- No a priori bound on the parameter or fiber is needed. -/
theorem fiber_length_global (S : Set (Option ι → ℝ)) (hS : TS.IsSemialgebraic S) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ι → ℝ, ∀ r : ℝ, 0 < r →
      (¬ ∃ a : ℝ, Ioo a (a+r) ⊆ fiberSet S p) →
        volume (fiberSet S p) ≤ ENNReal.ofReal (C*r) := by
  classical
  obtain ⟨L,hL⟩ := hS.exists_signs
  let P := MvPolynomial.optionEquivLeft ℝ ι
  let N : ℕ := ∑ q ∈ L, (P q).natDegree
  refine ⟨N+1,by positivity,?_⟩
  intro p r hr hshort
  let Q := fun q => (P q).map (MvPolynomial.eval p)
  let R := TS.rootSet L Q
  have hc : R.card ≤ N := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro q _
    exact (Q q).roots.toFinset_card_le.trans (P q).card_roots_map_le_natDegree
  have hsub : fiberSet S p ⊆ ⋃ z ∈ R, Icc (z-r) z := by
    intro t ht
    by_contra h
    have hnr : ∀ z ∈ Icc t (t+r), z ∉ TS.rootSet L Q := by
      intro z hz hzR
      exact h <| mem_iUnion₂.mpr ⟨z,hzR,sub_le_iff_le_add.mpr hz.2,hz.1⟩
    apply hshort
    refine ⟨t,fun y hy => ?_⟩
    apply (hL (fun o => o.elim t p) (fun o => o.elim y p) ?_).mp ht
    intro q hq
    have he := congrFun (TS.sgn_eq_of_no_root_mem isPreconnected_Icc hnr
      (left_mem_Icc.mpr (le_add_of_nonneg_right hr.le)) (Ioo_subset_Icc_self hy)) q
    rw [TS.sgn_apply_of_mem hq, TS.sgn_apply_of_mem hq] at he
    rw [TS.eval_elim,TS.eval_elim]
    exact he
  calc
    volume (fiberSet S p) ≤ volume (⋃ z ∈ R, Icc (z-r) z) := measure_mono hsub
    _ ≤ ∑ z ∈ R, volume (Icc (z-r) z) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (R.card * r) := by
      simp [Real.volume_Icc, nsmul_eq_mul, ENNReal.ofReal_mul]
    _ ≤ ENNReal.ofReal ((N+1)*r) := by
      have hle : (R.card : ℝ) ≤ N := by exact_mod_cast hc
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hle.trans (le_add_of_nonneg_right zero_le_one)) hr.le)

theorem fiber_length (S : Set (Option ι → ℝ)) (hS : TS.IsSemialgebraic S) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ι → ℝ, fiberSet S p ⊆ Icc (-1) 1 → ∀ r : ℝ, 0 < r →
      (¬ ∃ a : ℝ, Ioo a (a+r) ⊆ fiberSet S p) →
        volume (fiberSet S p) ≤ ENNReal.ofReal (C*r) := by
  obtain ⟨C,hC,h⟩ := fiber_length_global S hS
  exact ⟨C,hC,fun p _ => h p⟩

open scoped Classical
open Filter Real

/-- On bounded fibers it suffices to count the available interval lengths
on the grid exp(-k). The first available length controls the full measure.
If there is no such length, the measure is zero. -/
theorem fiber_grid (S : Set (Option ι → ℝ)) (hS : TS.IsSemialgebraic S) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ι → ℝ, fiberSet S p ⊆ Icc (-1) 1 →
      volume (fiberSet S p) ≤ ENNReal.ofReal C * ∑' k : ℕ,
        if ∃ a : ℝ, Ioo a (a+exp (-(k:ℝ))) ⊆ fiberSet S p then
          ENNReal.ofReal (exp (-(k:ℝ))) else 0 := by
  obtain ⟨A,hA,bound⟩ := fiber_length_global S hS
  let C := max 2 (A * exp 1)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro p hp
  let good (k : ℕ) := ∃ a : ℝ, Ioo a (a+exp (-(k:ℝ))) ⊆ fiberSet S p
  let term (k : ℕ) := if good k then ENNReal.ofReal (exp (-(k:ℝ))) else 0
  change volume (fiberSet S p) ≤ ENNReal.ofReal C * ∑' k : ℕ, term k
  by_cases hex : ∃ k, good k
  · let m := Nat.find hex
    have hm : good m := Nat.find_spec hex
    have hsum : ENNReal.ofReal (exp (-(m:ℝ))) ≤ ∑' k, term k := by
      simpa only [term, if_pos hm] using ENNReal.le_tsum (f := term) m
    refine le_trans ?_ (mul_le_mul_right hsum (ENNReal.ofReal C))
    rw [← ENNReal.ofReal_mul hC.le]
    cases heq : m with
    | zero =>
      refine (measure_mono hp).trans ?_
      rw [Real.volume_Icc, Nat.cast_zero,neg_zero,exp_zero,mul_one]
      exact ENNReal.ofReal_le_ofReal (by
        rw [show (1:ℝ)- -1 = 2 by norm_num]
        exact le_max_left _ _)
    | succ k =>
      have hbad : ¬ good k := Nat.find_min hex (show k < m by omega)
      refine (bound p _ (exp_pos _) hbad).trans (ENNReal.ofReal_le_ofReal ?_)
      have he : -(k:ℝ) = 1 + -((k+1:ℕ):ℝ) := by push_cast; ring
      rw [he, exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  · have hl := ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul A)
    rw [mul_zero, ENNReal.ofReal_zero] at hl
    refine (ge_of_tendsto' hl (fun k => ?_)).trans bot_le
    exact bound p _ (exp_pos _) (fun hk => hex ⟨k,hk⟩)

end Flatness.Local
