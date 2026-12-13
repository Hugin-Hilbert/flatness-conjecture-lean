import Flatness.ThinTubeLip
import Flatness.ThinTubeVolume

/-! The denominator max(‖w‖, ‖z−x‖^M) to the power 2d+1 detects low-order
terms along the kernel of w, even if tested on a fixed thin cone. -/
noncomputable section
open MvPolynomial Set MeasureTheory Metric Real Filter
open scoped Topology ENNReal
namespace Flatness.Local
namespace ThinTube

variable {n d k l M : ℕ} {x y : Point n} {P : Poly n} {C c : ℝ}

def region (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (c : ℝ) :=
  {z | ‖(e (z-x)).1‖ ≤ c*‖z-x‖}

def weight (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (P : Poly n)
    (M : ℕ) (z : Point n) :=
  ‖eval z P‖^2 * exp (-(2*(d:ℝ)+1) * log (max ‖(e (z-x)).1‖ (‖z-x‖^M)))

lemma region_measurable (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (c : ℝ) :
    MeasurableSet (region e x c) := by
  exact (isClosed_le ((e.continuous.comp (continuous_id.sub continuous_const)).fst.norm)
    (continuous_const.mul (continuous_id.sub continuous_const).norm)).measurableSet

lemma lower_on_tube (e : Point n ≃L[ℂ] (Point d × Point k))
    (hl : 0 < l) (hM : l ≤ M) (hy : y ≠ 0) (he : (e y).1 = 0)
    (hC : 0 < C) (hc : 0 < c)
    (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, C*t^l ≤ ‖eval (x+(t:ℂ) • y) P‖) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ tube d l M (e y).2 a t,
      (C/2*t^l)^2 ≤ (max 1 ((2*‖y‖)^M) * t^M)^(2*d+1) *
        ‖(region e x c).indicator (weight e x P M) (x + e.symm z)‖ := by
  have hY := norm_pos_iff.mpr hy
  obtain ⟨L,U,hL,hU,hLip⟩ := chart_bound e x P
  obtain ⟨a,ha,ha1,hCa,hYa,hca⟩ := choose_width hL hY hC hc
  refine ⟨a,ha,?_⟩
  filter_upwards [hp,tube_eventually (e y).2 hl hM ha hU,self_mem_nhdsWithin,
    (ge_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t hpt htu ht ht'
  change 0 < t at ht
  intro z hz
  let v := ((0:Point d),(t:ℂ) • (e y).2)
  have hev : e.symm v = (t:ℂ) • y := by
    apply e.injective
    rw [e.apply_symm_apply,map_smul]
    exact Prod.ext (by simp [v,he]) rfl
  have hdist : L * dist z v ≤ L*a*t^l := by
    rw [mul_assoc,mul_comm a]
    exact mul_le_mul_of_nonneg_left (tube_close hM ha ht ht' hz) hL.le
  obtain ⟨hf,hg⟩ := hLip z (htu.1 hz) v htu.2
  rw [hev] at hf hg
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hg
  have hlt : t^l ≤ t := by simpa using
    (pow_le_pow_of_le_one ht.le ht' (show 1 ≤ l from hl))
  have hMt : t^M ≤ t := (pow_le_pow_of_le_one ht.le ht' hM).trans hlt
  have h1 : C/2*t^l ≤ ‖eval (x + e.symm z) P‖ := by
    have hh := abs_le.mp (hf.trans (hdist.trans (mul_le_mul_of_nonneg_right hCa
      (pow_pos ht _).le)))
    linarith only [hh.1,hpt]
  have hg' := abs_le.mp (hg.trans (hdist.trans (mul_le_mul hYa hlt (pow_pos ht _).le
    (half_pos hY).le)))
  have h2 : ‖y‖/2*t ≤ ‖e.symm z‖ := by linarith only [hg'.1]
  have h3 : ‖e.symm z‖ ≤ 2*‖y‖*t := by linarith only [hg'.2,mul_pos hY ht]
  have h4 : ‖z.1‖ ≤ t^M*a := by simpa using (mem_ball.mp hz.1).le
  have hin : (x + e.symm z) ∈ region e x c := by
    change ‖(e (x + e.symm z - x)).1‖ ≤ c*‖x + e.symm z - x‖
    rw [add_sub_cancel_left,e.apply_symm_apply]
    exact h4.trans ((mul_le_mul hMt hca ha.le ht.le).trans
      (by rw [mul_comm t, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hc.le))
  rw [indicator_of_mem hin,weight,add_sub_cancel_left,e.apply_symm_apply]
  refine weight_lower (lt_of_lt_of_le (pow_pos
    ((mul_pos (half_pos hY) ht).trans_le h2) M) (le_max_right _ _)) ?_ (by positivity) h1
  apply max_le
  · exact h4.trans (by
      rw [mul_comm (t^M)]
      exact mul_le_mul_of_nonneg_right (ha1.trans (le_max_left _ _)) (pow_pos ht M).le)
  · have h := pow_le_pow_left₀ (norm_nonneg _) h3 M
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos ht M).le)

lemma divergence (e : Point n ≃L[ℂ] (Point d × Point k))
    (hl : 0 < l) (hM : 2*l*(k+1) < M) (hy : y ≠ 0) (he : (e y).1 = 0)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, C*t^l ≤ ‖eval (x+(t:ℂ) • y) P‖)
    (hc : 0 < c) :
    ¬IntegrableAtFilter (weight e x P M) (𝓝 x) (volume.restrict (region e x c)) := by
  obtain ⟨C,hC,hp'⟩ := hp
  obtain ⟨a,ha,hb⟩ := lower_on_tube e hl (show l ≤ M by nlinarith) hy he hC hc hp'
  rintro ⟨U,hU,hi⟩
  have h : IntegrableAtFilter ((region e x c).indicator (weight e x P M)) (𝓝 x) volume := by
    have hm := region_measurable e x c
    refine ⟨U,hU,(integrableOn_indicator_iff hm).mpr ?_⟩
    rw [IntegrableOn,Measure.restrict_restrict' hm,inter_comm] at hi
    exact hi
  have h' := chart_integrable e.symm (shift_integrable h)
  exact obstruction (e y).2 (half_pos hC) (by positivity) ha hl hM h' hb

end ThinTube

/-- A nonzero low-order restriction on a complex line in the kernel makes
the weighted polynomial square nonintegrable on every cone of positive aperture. -/
theorem thin_tube {n d l M : ℕ} {x y : Point n} {P : Poly n}
    (e : Point n ≃L[ℂ] (Point d × Point (n-d)))
    (_hd : 0 < d) (_hdn : d < n) (hl : 0 < l) (hM : 2*l*(n+1) < M)
    (hy : y ≠ 0) (he : (e y).1 = 0)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, C*t^l ≤ ‖eval (x+(t:ℂ) • y) P‖)
    {c : ℝ} (hc : 0 < c) :
    ¬IntegrableAtFilter (fun z =>
      ‖eval z P‖^2 * exp (-(2*(d:ℝ)+1) * log (max ‖(e (z-x)).1‖ (‖z-x‖^M))))
      (𝓝 x) (volume.restrict {z | ‖(e (z-x)).1‖ ≤ c*‖z-x‖}) :=
  ThinTube.divergence e hl
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sub_le n d) 1)) hM)
    hy he hp hc

end Flatness.Local
