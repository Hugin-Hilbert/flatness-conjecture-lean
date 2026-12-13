import Flatness.Tables
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Restrict a density to a logarithmic superlevel of a nonzero polynomial.
The same ball works for every level. We pass through a compact subset of
the nonvanishing locus, discarding the null set where Lean assigns log 0 = 0. -/
noncomputable section
open Filter MeasureTheory MvPolynomial Real
open scoped Topology
namespace Flatness.Local

theorem off_zero {n : ℕ} {x : Point n} {ψ : Weight n} {b : Poly n} (hb : b ≠ 0)
    (hoff : ∀ᶠ y in 𝓝 x, eval y b ≠ 0 → passes y ψ) :
    ∃ r : ℝ, 0 < r ∧ ∀ C : ℝ,
      IntegrableOn (density ψ) (Metric.ball x r ∩ {y | C ≤ L b y}) volume := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hoff
  refine ⟨r,hr,fun C => ?_⟩
  let K := Metric.closedBall x r ∩ {y | exp C ≤ ‖eval y b‖}
  have hc : IsCompact K := (isCompact_closedBall x r).inter_right
    (isClosed_le continuous_const (continuous_eval b).norm)
  have hi : LocallyIntegrableOn (density ψ) K volume := by
    intro y hy
    have hne : eval y b ≠ 0 := norm_pos_iff.mp ((exp_pos C).trans_le hy.2)
    have hp : passes y ψ := hsub hy.1 hne
    exact IntegrableAtFilter.filter_mono nhdsWithin_le_nhds hp
  refine (hi.integrableOn_isCompact hc).mono_set_ae ?_
  filter_upwards [nullLoci n b hb] with y hne
  exact fun hy => ⟨Metric.ball_subset_closedBall hy.1,
    (Real.le_log_iff_exp_le (norm_pos_iff.mpr hne)).mp hy.2⟩

end Flatness.Local
