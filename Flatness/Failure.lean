import Flatness.History

/-! Terminal radial failure in Section 7, with the perturbation arbitrarily
small. This argument does not need a common ball for all contractions. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace Flatness.Local
variable {n : ℕ}

def Failure (x : Point n) (ψ : Weight n) :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ θ : ℝ, 0 < θ ∧ θ < δ ∧
    ¬IntegrableAtFilter (fun y => exp (-2 * ((1-θ)*ψ y + ε*radial x y))) (𝓝 x) volume

lemma Stage.failure (A : Stage n)
    (ht : ∀ t, 0 < t → ¬radialTest A.x A.ψ t) : Failure A.x A.ψ := by
  intro ε hε δ hδ
  by_contra! h
  apply ht ε hε
  intro a ha ha'
  obtain ⟨θ,hθ,hs⟩ := exists_between (lt_min hδ (sub_pos.mpr ha'))
  obtain ⟨hδ',hθ'⟩ := lt_min_iff.mp hs
  obtain ⟨B,hB⟩ := A.bounded
  let C := 2*(1-θ-a)*B
  let g (y : Point n) := exp (-2 * ((1-θ)*A.ψ y + ε*radial A.x y))
  have hg : IntegrableAtFilter g (𝓝 A.x) volume := h θ hθ hδ'
  refine ⟨exp C • g,hg.smul _,?_⟩
  have hr : ∀ᶠ y in 𝓝 A.x, radial A.x y ≤ 0 := by
    filter_upwards [Metric.ball_mem_nhds A.x one_pos] with y hy
    have hh : ‖y-A.x‖ < 1 := (dist_eq_norm y A.x) ▸ (Metric.mem_ball.mp hy)
    exact log_nonpos (norm_nonneg _) hh.le
  filter_upwards [hB,hr.filter_mono inf_le_left] with y hb hrad
  change exp (-2*a*(A.ψ y + ε*radial A.x y)) ≤ exp C * g y
  unfold g C
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-θ-a by linarith),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr ha'.le) hε.le) hrad]

end Flatness.Local
