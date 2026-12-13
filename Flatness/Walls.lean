import Flatness.Interpolation

/-! Expose a linear segment of the boundary of a two-dimensional power
test. Finiteness supplies one neighborhood for all the inactive rows. -/
open Filter Finset
open scoped Topology
noncomputable section
namespace Flatness.Local

abbrev Rows := Finset (ℝ × ℝ)
def accepts (S : Rows) (u v : ℝ) := ∀ r ∈ S, u*r.1 + v*r.2 ≤ 1
def inside (S : Rows) (u v : ℝ) := ∀ r ∈ S, u*r.1 + v*r.2 < 1

lemma direction_exists (S : Rows) (h : accepts S 1 0)
    (hz : ∀ t : ℝ, 0 < t → ¬accepts S 1 t) :
    ∃ r ∈ S, r.1 = 1 ∧ 0 < r.2 := by
  by_contra! hbad
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r ∈ S, 1*r.1 + t*r.2 ≤ 1 := by
    rw [eventually_all_finset]
    intro r hr
    have hr' : r.1 ≤ 1 := by simpa using h r hr
    rcases hr'.eq_or_lt with he|hlt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hp : 0 < t := ht
      linarith [mul_nonpos_of_nonneg_of_nonpos hp.le (hbad r hr he)]
    · have hc : Continuous (fun t : ℝ => 1*r.1 + t*r.2) := by fun_prop
      have ho := hc.continuousAt (x := 0) |>.eventually
        (gt_mem_nhds (show 1*r.1 + 0*r.2 < 1 by simpa using hlt))
      exact (ho.filter_mono nhdsWithin_le_nhds).mono (fun _ h' => h'.le)
  obtain ⟨t,ht,hpos⟩ := (hs.and self_mem_nhdsWithin).exists
  exact hz t hpos ht

/-- If all the tests at (1,t) fail for t>0, an active row with largest
second coefficient determines the exact linear edge for small a. -/
theorem exposed_edge (S : Rows) (h : accepts S 1 0)
    (hz : ∀ t : ℝ, 0 < t → ¬accepts S 1 t) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ a in 𝓝[>] (0:ℝ), accepts S (1-a) (c*a)) ∧
      ∀ a : ℝ, ¬inside S (1-a) (c*a) := by
  classical
  obtain ⟨r,hr,he,hp⟩ := direction_exists S h hz
  let T := S.filter fun z => z.1 = 1
  obtain ⟨p,hpT,hmax⟩ := T.exists_max_image Prod.snd ⟨r,mem_filter.mpr ⟨hr,he⟩⟩
  have hpos := hp.trans_le (hmax r (mem_filter.mpr ⟨hr,he⟩))
  obtain ⟨hps,hp1⟩ := mem_filter.mp hpT
  refine ⟨1/p.2,by positivity,?_,?_⟩
  · unfold accepts
    rw [eventually_all_finset]
    intro z hz'
    have hrow : z.1 ≤ 1 := by simpa using h z hz'
    rcases hrow.eq_or_lt with he'|hlt
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : 0 < a := ha
      have hm := hmax z (mem_filter.mpr ⟨hz',he'⟩)
      have hprod := mul_le_mul_of_nonneg_left hm
        (show 0 ≤ 1/p.2*a by positivity)
      rw [show 1/p.2*a*p.2 = a by field_simp] at hprod
      rw [he']
      linarith
    · have hc : Continuous (fun a : ℝ => (1-a)*z.1 + (1/p.2*a)*z.2) := by fun_prop
      have ho := hc.continuousAt (x := 0) |>.eventually
        (gt_mem_nhds (show (1-0)*z.1 + (1/p.2*0)*z.2 < 1 by simpa using hlt))
      exact (ho.filter_mono nhdsWithin_le_nhds).mono fun _ h' => h'.le
  · intro a ha
    have hn := ha p hps
    rw [hp1,show 1/p.2*a*p.2 = a by field_simp] at hn
    linarith

lemma contracts_inside {S : Rows} {u v : ℝ} (h : accepts S u v)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : inside S (t*u) (t*v) := by
  intro r hr
  nlinarith [mul_le_mul_of_nonneg_left (h r hr) ht.le]

lemma accepts_of_contractions {S : Rows} {u v : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → inside S (t*u) (t*v)) : accepts S u v := by
  intro r hr
  by_contra! ha
  have hp := zero_lt_one.trans ha
  have hc := h _ (one_div_pos.mpr hp) ((div_lt_one hp).mpr ha) r hr
  rw [mul_assoc,mul_assoc,← mul_add] at hc
  exact hc.ne (one_div_mul_cancel hp.ne')

lemma dilate_inside {S : Rows} {u v : ℝ} (h : inside S u v) :
    ∃ t : ℝ, 1 < t ∧ accepts S (t*u) (t*v) := by
  have hh : ∀ᶠ t in 𝓝[>] (1:ℝ), accepts S (t*u) (t*v) := by
    unfold accepts
    rw [eventually_all_finset]
    intro r hr
    have hc : Continuous (fun a : ℝ => a*u*r.1 + a*v*r.2) := by fun_prop
    have ho := hc.continuousAt (x := 1) |>.eventually
      (gt_mem_nhds (show 1*u*r.1 + 1*v*r.2 < 1 by simpa using h r hr))
    exact (ho.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le
  obtain ⟨t,ht,hpos⟩ := (hh.and self_mem_nhdsWithin).exists
  exact ⟨t,hpos,ht⟩

end Flatness.Local
