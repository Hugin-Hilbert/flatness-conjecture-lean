import Flatness.BinNecessary
import Flatness.MakeBins
import Flatness.GridRows
import Flatness.OffZero

/-! The two local integration results. A single finite list of directions
works for all radii. On a direction with no decay in the extra polynomial
the off-zero integrability hypothesis already gives strict decrease. -/
noncomputable section
open MeasureTheory Real
open scoped Topology
namespace Flatness.Local
open BinData

theorem ball_tables (n : ℕ) : BallTables n := by
  intro x ψ v hψ hv
  obtain ⟨k,⟨D⟩⟩ := make_bins x hψ hv
  obtain ⟨A,hA⟩ := D.certificates
  obtain ⟨Q,hQ⟩ := grid_rows A (fun d => binDot D.a (bin d)) (fun d => binDot D.b (bin d)) depth
  refine ⟨Q,fun r hr => ?_⟩
  obtain ⟨T,hT,⟨q⟩⟩ := hA r
  have hc : ∀ d ∈ T, 0 < depth d := by
    have hz : IntegrableOn (density (pair ψ v 0 0)) (Metric.ball x r) volume := by
      rw [show density (pair ψ v 0 0) = (fun _ => (1:ℝ)) by ext; simp [density,pair]]
      exact integrableOn_const measure_ball_lt_top.ne
    intro d hd
    simpa [charge,wt] using (q.test hr hψ hv 0 0).mp hz d hd
  obtain ⟨R,hR,hrows⟩ := hQ T hT hc
  exact ⟨R,hR,fun u w => (q.test hr hψ hv u w).trans (hrows u w).symm⟩

theorem damping (n : ℕ) : Damping n := by
  intro x ψ hψ b hb hoff
  obtain ⟨r,hr,hint⟩ := off_zero hb hoff
  obtain ⟨k,⟨D⟩⟩ := make_bins x hψ (.log b)
  obtain ⟨A,hA⟩ := D.certificates
  obtain ⟨T,_,⟨q⟩⟩ := hA r
  obtain ⟨C,_,hc⟩ := D.approx r hr
  have hn (d : Label k n) (_ : d ∈ T) : 0 ≤ binDot D.b (bin d) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (D.b_nonneg i) (Nat.cast_nonneg _)
  have htest (d : Label k n) (hd : d ∈ T) (he : binDot D.b (bin d) = 0) :
      2 * binDot D.a (bin d) - depth d < 0 := by
    have ht : D.charge 1 0 d < 0 := by
      apply q.necessary hr hψ (.log b) hd
      intro z
      let c := -C - binDot D.b (bin z)
      refine ⟨Metric.ball x r ∩ {y | c ≤ L b y},?_,?_⟩
      · rw [show pair ψ (L b) 1 0 = ψ by ext; simp [pair]]
        exact hint c
      · intro t y hy
        refine ⟨D.bin_mem_ball hr hy,?_⟩
        have h := (abs_le.mp (hc _ y hy).2).1
        rw [show bin (z+t • d) = bin z + t • bin d from rfl,binDot_add,binDot_smul,he,
          mul_zero,add_zero] at h
        exact sub_le_iff_le_add.mpr h
    simpa [charge,wt] using ht
  obtain ⟨N,hN,hneg⟩ := grid_damp T (fun d => binDot D.a (bin d))
    (fun d => binDot D.b (bin d)) depth hn htest
  have h := (q.test hr hψ (.log b) 1 (-(N:ℝ))).mpr hneg
  refine ⟨N,hN,Metric.ball x r,Metric.ball_mem_nhds x hr,?_⟩
  rw [show pair ψ (L b) 1 (-(N:ℝ)) = (fun y => ψ y - N * L b y) by
    ext; simp [pair,sub_eq_add_neg]] at h
  exact h

end Flatness.Local
