import Flatness.Threshold

/-! Interpolation of the contracted integrability tests. A strict test
means that one dilation past coefficient one still passes the closed test. -/
noncomputable section
open Filter MeasureTheory Real
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {ψ v w : Weight n}

def StrictTest (x : Point n) (ψ : Weight n) : Prop :=
  ∃ r : ℝ, 1 < r ∧ ClosedTest x (fun z => r * ψ z)

lemma ClosedTest.mix (hu : ClosedTest x ψ) (hv : ClosedTest x v)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q = 1) :
    ClosedTest x (fun z => p*ψ z + q*v z) := by
  intro a ha ha'
  obtain ⟨f,hf,hf'⟩ := hu a ha ha'
  obtain ⟨g,hg,hg'⟩ := hv a ha ha'
  refine ⟨f+g,hf.add hg,?_⟩
  filter_upwards [hf',hg'] with z hz hw
  apply le_trans _ (add_le_add hz hw)
  rcases le_total (ψ z) (v z) with h|h
  · have ht : ψ z ≤ p*ψ z+q*v z := by
      nlinarith [mul_le_mul_of_nonneg_left h hq,congrArg (· * ψ z) he]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith : -2*a ≤ 0))).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  · have ht : v z ≤ p*ψ z+q*v z := by
      nlinarith [mul_le_mul_of_nonneg_left h hp,congrArg (· * v z) he]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith : -2*a ≤ 0))).trans
      (le_add_of_nonneg_left (exp_pos _).le)

lemma StrictTest.mix (hψ : StrictTest x ψ) (hv : ClosedTest x v)
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (he : p+q = 1) :
    StrictTest x (fun z => p*ψ z + q*v z) := by
  obtain ⟨r,hr,hpass⟩ := hψ
  have hr' := zero_lt_one.trans hr
  let s := p/r+q
  have hs : 0 < s := by unfold s; positivity
  have hl : s < 1 := by
    have h : p/r < p := (div_lt_iff₀ hr').mpr (by nlinarith)
    unfold s; linarith
  have heq : p/r/s + q/s = 1 := by rw [← add_div]; exact div_self hs.ne'
  refine ⟨1/s,(one_lt_div hs).mpr hl,?_⟩
  have hm := hpass.mix hv (by positivity) (by positivity) heq
  convert hm using 1
  ext z
  dsimp
  field_simp

/-- The affine segment tested in Section 3. -/
def segmentWeight (ψ v : Weight n) (L a : ℝ) : Weight n :=
  fun z => (1-a)*ψ z + (L*a)*v z

/-- A positive logarithmic threshold would make an earlier point on
the segment strict. This handles damping by an arbitrary positive power. -/
lemma cancel_factor {f : Poly n} {L₀ a N : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hpos : Positive x ψ f)
    (h : StrictTest x (fun y => segmentWeight ψ v L₀ a y - N * L f y)) :
    ∃ b, 0 < b ∧ b < a ∧ StrictTest x (segmentWeight ψ v L₀ b) := by
  obtain ⟨_,t,ht,htest⟩ := hpos
  have hsum : 0 < N+t := by positivity
  have he : t/(N+t) + N/(N+t) = 1 := by rw [← add_div,add_comm]; exact div_self hsum.ne'
  refine ⟨a*t/(N+t), by positivity, (div_lt_iff₀ hsum).mpr (by nlinarith), ?_⟩
  have hc := h.mix htest (by positivity) (by positivity) he
  convert hc using 1
  ext y
  unfold segmentWeight addLog
  field_simp
  ring

lemma strict_between {L₀ a b : ℝ} (ha : 0 < a) (hb : b < a)
    (h : StrictTest x (segmentWeight ψ v L₀ b))
    (h2 : ClosedTest x (segmentWeight ψ v L₀ (2*a))) :
    StrictTest x (segmentWeight ψ v L₀ a) := by
  have ht : 0 < 2*a-b := by linarith
  have he : a/(2*a-b) + (a-b)/(2*a-b) = 1 := by
    rw [← add_div, show a+(a-b) = 2*a-b by ring,div_self ht.ne']
  have hc := h.mix h2 (by positivity) (div_nonneg (sub_nonneg.mpr hb.le) ht.le) he
  convert hc using 1
  ext y
  unfold segmentWeight
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff ht.ne']
  ring

/-- A generator dominates the logarithmic norm on the required side.
The strict margin comes from a > 0 and L*a < 1. -/
lemma strict_generator {L₀ a : ℝ} {f : Poly n} (ha : 0 < a) (ha' : a < 1)
    (hl : L₀*a < 1) (hψ : ClosedTest x ψ)
    (hdom : ∀ y, L f y ≤ v y) (hb : ∃ B, ∀ᶠ y in near x, v y ≤ B) :
    StrictTest x (fun y => segmentWeight ψ v L₀ a y - 1 * L f y) := by
  obtain ⟨B,hB⟩ := hb
  have hd := sub_pos.mpr ha'
  refine ⟨1/(1-a),(one_lt_div hd).mpr (by linarith),?_⟩
  apply hψ.compare (C := (1-L₀*a)*B/(1-a))
  filter_upwards [hB] with y hy
  unfold segmentWeight
  field_simp
  linarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hl.le), hdom y]

end Flatness.Local
