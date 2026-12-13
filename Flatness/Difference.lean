import Flatness.Bounds

/-! The weaker factor 4^d needed here follows by integrating intersections. -/
open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Flatness

theorem difference_bound {d : ℕ} {Q : Set (V d)} (hk : IsCompact Q) (hv : Convex ℝ Q)
    (hp : 0 < (volume Q).toReal) :
    (volume (Q - Q)).toReal ≤ 4^d * (volume Q).toReal := by
  let S : Set (V d × V d) := {p | p.2 ∈ Q ∧ p.1 + p.2 ∈ Q}
  let a : ℝ := 1/2
  have ha : 0 ≤ a := by norm_num [a]
  have ha' : a + a = 1 := by norm_num [a]
  have hS : MeasurableSet S :=
    (hk.measurableSet.preimage measurable_snd).inter
      (hk.measurableSet.preimage (measurable_fst.add measurable_snd))
  have hprod : (volume.prod volume) S = volume Q * volume Q := by
    rw [Measure.prod_apply_symm hS]
    have he (y : V d) : volume ((fun x => (x,y)) ⁻¹' S) =
        Q.indicator (fun _ => volume Q) y := by
      by_cases hy : y ∈ Q
      · rw [indicator_of_mem hy]
        have h : ((fun x => (x,y)) ⁻¹' S) = (fun x => x+y) ⁻¹' Q := by
          ext x; simp [S,hy]
        rw [h,measure_preimage_add_right]
      · simp [S,hy,indicator_of_notMem]
    simp_rw [he]
    rw [lintegral_indicator hk.measurableSet,setLIntegral_const]
  have hd : IsCompact (Q-Q) := by rw [sub_eq_add_neg]; exact hk.add hk.neg
  have hsection (x : V d) (hx : x ∈ a • (Q-Q)) :
      volume (a • Q) ≤ volume (Prod.mk x ⁻¹' S) := by
    obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hx
    obtain ⟨u,hu,v,hv',rfl⟩ := mem_sub.mp hz
    rw [← measure_preimage_add_right volume (-(a • v)) (a • Q)]
    apply measure_mono
    intro y hy
    obtain ⟨t,ht,he⟩ := mem_smul_set.mp hy
    change a • t = y + -(a • v) at he
    have hy' : y = a • t + a • v := by rw [he,add_assoc,neg_add_cancel,add_zero]
    refine ⟨hy' ▸ ?_, ?_⟩
    · exact hv ht hv' ha ha ha'
    · change a • (u-v) + y ∈ Q
      rw [hy',smul_sub,show a • u - a • v + (a • t + a • v) = a • u + a • t by abel]
      exact hv hu ht ha ha ha'
  have hbound : volume (a • Q) * volume (a • (Q-Q)) ≤ volume Q * volume Q := by
    rw [← hprod,Measure.prod_apply hS,← setLIntegral_const,
      ← lintegral_indicator (hd.smul a).measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ a • (Q-Q)
    · rw [indicator_of_mem hx]
      exact hsection x hx
    · rw [indicator_of_notMem hx]
      exact bot_le
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hk.measure_lt_top.ne hk.measure_lt_top.ne)
    hbound
  simp only [Measure.addHaar_smul_of_nonneg volume ha,Module.finrank_pi,Fintype.card_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ha d)] at h
  have he : a^d * a^d * (4:ℝ)^d = 1 := by
    rw [← mul_pow,← mul_pow,show a*a*4 = 1 by norm_num [a],one_pow]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ((a^d * (volume Q).toReal) * (a^d * (volume (Q-Q)).toReal)) * 4^d := by
      linear_combination -(volume Q).toReal * (volume (Q-Q)).toReal * he
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4:ℝ)^d)).trans_eq (by ring)

end Flatness
