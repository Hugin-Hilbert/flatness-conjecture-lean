import Flatness.Potential

/-! Sections 3–6. The hypotheses below isolate the geometric and analytic steps.
The cost estimate, selection of orders, termination and limiting argument are proved. -/
open Real
noncomputable section
namespace Flatness

def constant : ℝ := 3 * exp 1 ^ 2

lemma constant_pos : 0 < constant := by unfold constant; positivity

/-- X includes the point, all factors of the weight and the recorded gradients.
The dimensions are for the Laurent spans modulo the current prime. -/
structure Descent {n : ℕ} (R : ℕ → ℝ) (X : Type*) where
  read : X → State n
  cost : X → ℝ
  dim : X → ℕ → ℕ
  start : X
  initial : cost start = 0
  positive : ∀ d, 0 < d → d ≤ n → 0 < R d
  move : ∀ x, 0 < (read x).d → (read x).d < (read x).E →
    ∃ y, cost y = cost x ∧ (read y).d ≤ (read x).d ∧ (read y).E = (read x).d
  available : ∀ x, 0 < (read x).d → abundance (dim x) (read x).d (R (read x).d)
  cut : ∀ x m l, 0 < (read x).d → 0 < m → 0 < l →
    jetCount (read x).E (read x).d l < dim x m →
    ∃ y, (read y).d < (read x).d ∧ (read y).E = (read x).E ∧
         cost x ≤ cost y ∧
         (read y).tau + (cost y - cost x) * l / m ≤ (read x).tau

namespace Descent
variable {n : ℕ} {R : ℕ → ℝ} {X : Type*} (D : Descent (n := n) R X)

include D in
lemma budget_mono' : Monotone (budget n (coeff R)) :=
  budget_mono fun d hd hdn =>
    div_nonneg (D.positive d hd hdn).le (scale_pos d).le

/-- Recheck the guard after each move, even if the dimension has dropped again. -/
theorem finish {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1) (x : X) :
    ∃ z, (D.read z).d = 0 ∧
      γ * (D.cost z - D.cost x) ≤ constant * budget n (coeff R) (D.read x).u := by
  by_cases h0 : (D.read x).d = 0
  · exact ⟨x, h0, by simp [State.terminal h0]⟩
  have hd := Nat.pos_of_ne_zero h0
  have hdn := (D.read x).dim_le.trans (D.read x).ambient
  have hr := D.positive _ hd hdn
  by_cases hu : (D.read x).u ≤ (D.read x).d
  · obtain ⟨m,l,hm,hl,hsize,horder⟩ := select_orders hd (D.read x).dim_le hr hg hg'
      (D.available x hd)
    obtain ⟨y,hy,he,hcost,ht⟩ := D.cut x m l hd hm hl hsize
    obtain ⟨hle,hlocal⟩ := State.local_cost (y := D.read y) hd hu he hr.le
      (sub_nonneg.mpr hcost) hm horder ht
    have hcharge := cut_charge (coeff R) (D.read y).u_nonneg hle hu hdn
    have hstep := hlocal.trans (mul_le_mul_of_nonneg_left hcharge constant_pos.le)
    obtain ⟨z,hz,hrest⟩ := finish hg hg' y
    refine ⟨z,hz,?_⟩
    unfold constant at hrest ⊢
    linarith only [hstep,hrest]
  · have hdE : (D.read x).d < (D.read x).E := by
      exact_mod_cast (lt_of_not_ge hu).trans_le (D.read x).u_le
    obtain ⟨y,hy,hdy,hey⟩ := D.move x hd hdE
    have hle : (D.read y).u ≤ (D.read x).u := by
      apply (D.read y).u_le.trans
      rw [hey]
      exact (lt_of_not_ge hu).le
    obtain ⟨z,hz,hrest⟩ := finish hg hg' y
    rw [hy] at hrest
    exact ⟨z,hz,hrest.trans (mul_le_mul_of_nonneg_left (D.budget_mono' hle) constant_pos.le)⟩
termination_by (D.read x).d + (D.read x).E
decreasing_by all_goals omega

theorem terminal_cost {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1) :
    ∃ z, (D.read z).d = 0 ∧ γ * D.cost z ≤ constant * rankSum n (coeff R) := by
  obtain ⟨z,hz,h⟩ := D.finish hg hg' D.start
  rw [D.initial, sub_zero] at h
  have ht : (D.read D.start).u ≤ n :=
    (D.read D.start).u_le.trans (by exact_mod_cast (D.read D.start).ambient)
  have htop := D.budget_mono' ht
  rw [budget_top] at htop
  exact ⟨z,hz,h.trans (mul_le_mul_of_nonneg_left htop constant_pos.le)⟩

theorem radius_le {μ : ℝ} (terminal : ∀ z, (D.read z).d = 0 → μ ≤ D.cost z) :
    μ ≤ constant * rankSum n (coeff R) := by
  have hbudget := D.budget_mono' (Nat.cast_nonneg (α := ℝ) n)
  rw [budget_zero, budget_top] at hbudget
  have hb := mul_nonneg constant_pos.le hbudget
  by_contra! hbad
  have hp := hb.trans_lt hbad
  obtain ⟨γ,hγ,hγ'⟩ := exists_between ((div_lt_one hp).mpr hbad)
  have hg := (div_nonneg hb hp.le).trans_lt hγ
  obtain ⟨z,hz,hc⟩ := D.terminal_cost hg hγ'
  exact (not_le.mpr ((div_lt_iff₀ hp).mp hγ))
    ((mul_le_mul_of_nonneg_left (terminal z hz) hg.le).trans hc)

end Descent
end Flatness
