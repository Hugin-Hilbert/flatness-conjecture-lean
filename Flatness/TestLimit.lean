import Flatness.Tables

/-! The limiting step of Lemma 2. The coefficients in the approximating
tests may have either sign. A small integrable multiple of the sum of the
three logarithms gives a uniform margin, including at endpoint mixtures. -/
noncomputable section
open Filter Real MeasureTheory
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {ψ u v : Weight n}

private lemma upper_log {f : Point n → ℝ} (hf : Continuous f) (hp : ∀ z, 0 ≤ f z)
    (x : Point n) : ∃ B, ∀ᶠ y in near x, log (f y) ≤ B := by
  have h : ∀ᶠ y in 𝓝 x, f y < f x + 1 :=
    hf.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  exact ⟨_, (h.filter_mono inf_le_left).mono fun y hy => (log_le_self (hp y)).trans hy.le⟩

lemma LogForm.upper (h : LogForm ψ) (x : Point n) :
    ∃ B : ℝ, ∀ᶠ y in near x, ψ y ≤ B := by
  induction h with
  | zero => exact ⟨0,Eventually.of_forall fun _ => le_rfl⟩
  | log f => exact log_bounded _ _
  | radius y => exact upper_log (continuous_id.sub continuous_const).norm (fun _ => norm_nonneg _) _
  | linear e y =>
    exact upper_log ((e.continuous.comp (continuous_id.sub continuous_const)).fst.norm)
      (fun _ => norm_nonneg _) _
  | tuple S hs => exact block_bounded _ _ _
  | add _ _ h₁ h₂ =>
    obtain ⟨A,ha⟩ := h₁
    obtain ⟨B,hb⟩ := h₂
    exact ⟨A+B,(ha.and hb).mono fun _ h => add_le_add h.1 h.2⟩
  | @scale u _ s hs h =>
    obtain ⟨A,ha⟩ := h
    exact ⟨s*A,ha.mono fun _ h => mul_le_mul_of_nonneg_left h hs⟩

lemma test_of_majorant {g : Weight n} (hg : IntegrableAtFilter g (𝓝 x) volume)
    (hh : ∀ᶠ y in near x, density ψ y ≤ g y) : ClosedTest x ψ := by
  intro t ht ht'
  have h1 : IntegrableAtFilter (fun _ => (1:ℝ)) (𝓝 x) volume :=
    continuous_const.integrableAt_nhds _
  refine ⟨_,h1.add hg,?_⟩
  filter_upwards [hh] with y hy
  change exp _ ≤ 1+g y
  rcases le_total 0 (ψ y) with h|h
  · have hg0 := (exp_pos _).le.trans hy
    exact (exp_le_one_iff.mpr (by nlinarith)).trans (le_add_of_nonneg_right hg0)
  · exact (exp_le_exp.mpr (show -2*t*ψ y ≤ -2*ψ y by nlinarith)).trans
      (hy.trans (le_add_of_nonneg_left zero_le_one))

lemma BallTables.small (tab : BallTables n) (x : Point n) (h : LogForm ψ) :
    ∃ δ : ℝ, 0 < δ ∧ ClosedTest x (fun z => δ*ψ z) := by
  obtain ⟨S,r⟩ := tab.local_rows x h (.zero)
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), accepts S t 0 := by
    unfold accepts
    rw [eventually_all_finset]
    intro p _
    have ht : ∀ᶠ t : ℝ in 𝓝 0, t * p.1 + 0 * p.2 < 1 :=
      (show Continuous fun t : ℝ => t*p.1 + 0*p.2 by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simp))
    exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ he => he.le
  obtain ⟨δ,hδ,hp⟩ := (hs.and self_mem_nhdsWithin).exists
  have hh := (r.closed_iff _ _).mpr hδ
  unfold pair at hh
  exact ⟨δ,hp,by simpa using hh⟩

def triple (ψ u v : Weight n) (a b c : ℝ) : Weight n :=
  fun y => a*ψ y + b*u y + c*v y

lemma triple_mono (hψ : LogForm ψ) (hu : LogForm u) (hv : LogForm v)
    {a b c a' b' c' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c)
    (h : ClosedTest x (triple ψ u v a b c)) :
    ClosedTest x (triple ψ u v a' b' c') := by
  obtain ⟨A,hA⟩ := hψ.upper x
  obtain ⟨B,hB⟩ := hu.upper x
  obtain ⟨C,hC⟩ := hv.upper x
  apply h.compare (C := (a-a')*A + (b-b')*B + (c-c')*C)
  filter_upwards [hA,hB,hC] with y hy hz hw
  unfold triple
  linarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hc)]

lemma triple_limit (tab : BallTables n) (hψ : LogForm ψ) (hu : LogForm u) (hv : LogForm v)
    {A B C : ℕ → ℝ} {a b c : ℝ}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b)) (hc : Tendsto C atTop (𝓝 c))
    (h : ∀ᶠ i in atTop, ClosedTest x (triple ψ u v (A i) (B i) (C i))) :
    ClosedTest x (triple ψ u v a b c) := by
  obtain ⟨δ,hδ,hsmall⟩ := tab.small x ((hψ.add hu).add hv)
  intro t ht ht'
  obtain ⟨r,hr,hr'⟩ := exists_between ht'
  have hpos := ht.trans hr
  have step (f : ℕ → ℝ) (p : ℝ) (hf : Tendsto f atTop (𝓝 p)) :
      ∀ᶠ i in atTop, r*p ≤ r*f i + (1-r)*δ := by
    have hlt : r*p < r*p + (1-r)*δ := by nlinarith
    exact ((hf.const_mul r).add_const ((1-r)*δ)).eventually
      (le_mem_nhds hlt)
  obtain ⟨j,hj,h₁,h₂,h₃⟩ := (h.and ((step A a ha).and ((step B b hb).and
    (step C c hc)))).exists
  have hm := hj.mix hsmall hpos.le (sub_nonneg.mpr hr'.le) (by ring)
  have hm' : ClosedTest x (triple ψ u v (r*A j + (1-r)*δ)
      (r*B j + (1-r)*δ) (r*C j + (1-r)*δ)) := by
    convert hm using 1
    ext z
    unfold triple
    ring
  have hrtest := triple_mono hψ hu hv h₁ h₂ h₃ hm'
  obtain ⟨g,hg,hg'⟩ := hrtest _ (div_pos ht hpos) ((div_lt_one hpos).mpr hr)
  refine ⟨g,hg,?_⟩
  filter_upwards [hg'] with y hy
  apply le_trans _ hy
  apply le_of_eq
  congr 1
  unfold triple
  field_simp

end Flatness.Local
