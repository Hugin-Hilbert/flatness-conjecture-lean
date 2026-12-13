import Flatness.BinSufficient

/-! Along each ray moving through distinct bins an integral over their
union dominates a geometric series. -/
noncomputable section
open MeasureTheory Real Set
namespace Flatness.Local.BinData
variable {n k : ℕ} {x : Point n} {ψ v : Weight n} {r : ℝ}
  {D : BinData x ψ v k} {T : Finset (Label k n)}

lemma depth_pos {d : Label k n} (hd : d ≠ 0) (he : bin d = 0) : 0 < depth d := by
  obtain ⟨i,hi⟩ : ∃ i : Fin (n+n), 0 < d (.inr i) := by
    by_contra! hz
    apply hd
    funext j
    cases j with
    | inl i => exact congrFun he i
    | inr i => exact Nat.eq_zero_of_le_zero (hz i)
  exact Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _)
    ⟨i,Finset.mem_univ _,Nat.cast_pos.mpr hi⟩

lemma bin_injective (z : Label k n) {d : Label k n} (he : bin d ≠ 0) :
    Function.Injective (fun t : ℕ => bin (z + t • d)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  intro t u htu
  have h : z (.inl i) + t * d (.inl i) = z (.inl i) + u * d (.inl i) := congrFun htu i
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) (Nat.add_left_cancel h)

theorem Certificate.necessary (q : Certificate D r T) (hr : 0 < r)
    (hψ : LogForm ψ) (hv : LogForm v) {u w : ℝ} {d : Label k n} (hd : d ∈ T)
    (hlocal : ∀ z : Label k n, ∃ E : Set (Point n),
      IntegrableOn (density (pair ψ v u w)) E volume ∧
      ∀ t : ℕ, binAt D.S r (bin (z + t • d)) ⊆ chartPoint x r ⁻¹' E) :
    D.charge u w d < 0 := by
  obtain ⟨hd',z,hz⟩ := q.rays d hd
  by_cases he : bin d = 0
  · simpa [charge,wt,he,binDot] using (depth_pos hd' he)
  obtain ⟨E,hE,ht⟩ := hlocal z
  have hs := D.parts_finite hr E hψ hv hE _ (bin_injective z he) ht
  by_contra! h
  let c := ENNReal.ofReal (exp (D.charge u w z))
  have hle (t : ℕ) : c ≤ D.piece r u w (bin (z + t • d)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.lower _ (hz t))
      (show 0 ≤ ENNReal.ofReal (exp (D.wt u w (bin (z + t • d)))) from bot_le))
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← sub_eq_add_neg]
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    change D.charge u w z ≤ D.charge u w (z + t • d)
    rw [charge_add,charge_smul]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h)
  have hbad : (∑' _t : ℕ, c) < ⊤ := (ENNReal.tsum_le_tsum hle).trans_lt hs
  exact hbad.ne (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')

theorem Certificate.test (q : Certificate D r T) (hr : 0 < r)
    (hψ : LogForm ψ) (hv : LogForm v) (u w : ℝ) :
    IntegrableOn (density (pair ψ v u w)) (Metric.ball x r) volume ↔
      ∀ d ∈ T, D.charge u w d < 0 := by
  refine ⟨fun h d hd => q.necessary hr hψ hv hd ?_,q.sufficient hr hψ hv⟩
  exact fun z => ⟨_,h,fun _ _ hy => D.bin_mem_ball hr hy⟩

end Flatness.Local.BinData
