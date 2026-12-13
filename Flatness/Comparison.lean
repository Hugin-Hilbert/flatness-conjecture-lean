import Flatness.Orders

/-! Comparing the two optimal constants without local analytic assumptions.
Only rank one is needed to turn a missed translate into a lower bound on
Flt. The reverse comparison uses all ranks and the volume product. -/
noncomputable section
open Set Real
open scoped Pointwise
namespace Flatness
variable {n : ℕ} {K : Set (V n)}

lemma missed_width_le_Flt (hn : 0 < n) (hK : Body K) {r w : ℝ}
    (hr : 0 < r) (hm : ¬ Covers K r) (hw : WidthAtLeast K w) : r*w ≤ Flt n := by
  obtain ⟨a,ha⟩ := hK.2.2
  have h : ¬ ∀ b : V n, ∃ x ∈ K, ∃ z : Z n, b + r • x = grid z :=
    fun hf => hm ⟨hr.le,hf⟩
  obtain ⟨b,hb⟩ := not_forall.mp h
  let S := shift (-b) (r • K)
  have hs : Body S := by
    have hi : (r • a + b) ∈ interior S := by
      rw [show S = shift (-b) (r • K) by rfl,interior_shift,shift_mem,interior_smul₀ hr.ne']
      rw [add_comm (r • a),neg_add_cancel_left]
      exact mem_smul_set.mpr ⟨a,ha,rfl⟩
    refine ⟨?_,?_,_,hi⟩
    · unfold S
      rw [shift_image]
      exact (hK.1.smul r).image (continuous_id.sub continuous_const)
    · intro x hx y hy c d hc hd hcd
      rw [shift_mem] at hx hy ⊢
      rw [show -b + (c • x + d • y) = c • (-b+x) + d • (-b+y) by
        rw [smul_add,smul_add,add_add_add_comm,← add_smul,hcd,one_smul]]
      exact hK.2.1.smul r hx hy hc hd hcd
  have hh : Hollow S := by
    intro z hz
    obtain ⟨x,hx,he⟩ := mem_smul_set.mp (shift_mem.mp (interior_subset hz))
    exact hb ⟨x,hx,z,by rw [he,add_neg_cancel_left]⟩
  have hw' : WidthAtLeast (r • K) (r*w) := by
    intro u hu
    obtain ⟨x,hx,y,hy,he⟩ := hw u hu
    refine ⟨_,mem_smul_set.mpr ⟨x,hx,rfl⟩,_,mem_smul_set.mpr ⟨y,hy,rfl⟩,?_⟩
    rw [eval_smul,eval_smul,← mul_sub]
    exact mul_le_mul_of_nonneg_left he hr.le
  exact le_csSup ⟨_,hollowWidths_bounded hn⟩
    (show r*w ∈ hollowWidths n from ⟨S,hs,hh,width_shift hw' (-b)⟩)

theorem C_KL_le_Flt (hn : 0 < n) : C_KL n ≤ Flt n := by
  have hnonneg := (Nat.cast_nonneg (α := ℝ) n).trans (dimension_le_Flt hn)
  apply csInf_le (show BddBelow (uniformConstants n) from ⟨0,fun _ h => h.1⟩)
  refine ⟨hnonneg,fun K hK => ?_⟩
  obtain ⟨a,ha⟩ := hK.2.2
  obtain ⟨hk,hv,hi⟩ := center hK ha
  rw [← radius_shift a,← largest_shift a]
  have hp := (profile_positive hk hi one_pos hn).trans_le (le_largest one_pos hn)
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  have h0 := (mul_nonneg hnonneg hp.le).trans_lt hr
  obtain ⟨w,hw,hw'⟩ := exists_between
    (show Flt n / r < 1 / largest (shift a K) by
      rw [div_lt_div_iff₀ h0 hp,one_mul]
      exact hr)
  have hw0 : 0 ≤ w := (div_nonneg hnonneg h0.le).trans hw.le
  have hwidth : WidthAtLeast (shift a K) w := by
    intro u hu
    by_contra! hsmall
    have hle := width_inverse_le hn hk hi hu hw0
      (fun x hx y hy => (hsmall x hx y hy).le)
    exact ((lt_div_iff₀ hp).mp hw').not_ge hle
  have hle := missed_width_le_Flt hn ⟨hk,hv,0,hi⟩ h0
    (fun hc => hr'.not_ge (radius_le_of_cover hc)) hwidth
  rw [mul_comm] at hle
  exact ((div_lt_iff₀ h0).mp hw).not_ge hle

lemma scale_le_rank {d : ℕ} (hd : 0 < d) : scale d ≤ (d:ℝ) := by
  apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
  unfold scale
  rw [root_pow hd (by positivity)]
  exact_mod_cast Nat.factorial_le_pow d

theorem Flt_le_mul_C_KL (hn : 0 < n) : Flt n ≤ 8 / π * n * C_KL n := by
  have hne : (uniformConstants n).Nonempty := ⟨_,uniform_finiteBound hn⟩
  rw [mul_comm,← div_le_iff₀ (show 0 < 8 / π * n by positivity)]
  apply le_csInf hne
  intro C hC
  rw [div_le_iff₀ (by positivity)]
  apply csSup_le ⟨_,dimension_mem_hollowWidths hn⟩
  rintro w ⟨K,hK,hh,hW⟩
  have hc := hC.1
  by_cases hw : 0 < w
  · obtain ⟨a,ha⟩ := hK.2.2
    obtain ⟨hk,hv,hi⟩ := center hK ha
    have hmax : largest K ≤ 8 / (π*w) * n := by
      rw [← largest_shift a]
      apply Real.sSup_le _ (by positivity)
      rintro _ ⟨d,⟨hd,hdn⟩,rfl⟩
      have hle := coeff_le_width hw (width_shift hW a) (volume_laws hk hv hi hw) hd hdn
      rw [coeff,div_le_iff₀ (scale_pos d)] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left
        ((scale_le_rank hd).trans (by exact_mod_cast hdn)) (by positivity))
    have hle := (one_le_radius hK.2.1 hK.2.2 hh).trans
      ((hC.2 K hK).trans (mul_le_mul_of_nonneg_left hmax hc))
    calc
      w = 1*w := (one_mul _).symm
      _ ≤ C * (8 / (π*w) * n) * w := mul_le_mul_of_nonneg_right hle hw.le
      _ = C * (8 / π * n) := by field_simp
  · exact (le_of_not_gt hw).trans (by positivity)

end Flatness
