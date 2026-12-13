import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local integrability and the prime ideal of Section 2.
The maximum rule is a separate input. No resolution theorem is used. -/
open Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace Flatness.Local

abbrev Point (n : ℕ) := Fin n → ℂ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Weight (n : ℕ) := Point n → ℝ

variable {n : ℕ} {x : Point n} {ψ u v : Weight n}
def near (x : Point n) := 𝓝 x ⊓ ae (volume : Measure (Point n))

/-- Integrability up to an integrable majorant on a neighborhood, for every
strict contraction. The neighborhood may depend on the contraction. -/
def ClosedTest (x : Point n) (ψ : Weight n) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ g : Weight n, IntegrableAtFilter g (𝓝 x) volume ∧
    ∀ᶠ y in near x, exp (-2*a*ψ y) ≤ g y

/-- For measurable weights the majorant formulation is exactly local
integrability of every contracted density, as in Section 2. -/
theorem closedTest_iff (hψ : Measurable ψ) :
    ClosedTest x ψ ↔ ∀ a : ℝ, 0 < a → a < 1 →
      IntegrableAtFilter (fun y => exp (-2*a*ψ y)) (𝓝 x) volume := by
  constructor
  · intro h a ha ha'
    obtain ⟨g,⟨S,hS,hg⟩,hdom⟩ := h a ha ha'
    obtain ⟨U,hU,V,hV,he⟩ := Filter.mem_inf_iff.mp hdom
    obtain ⟨W,hW,hopen,hx⟩ := mem_nhds_iff.mp (inter_mem hU hS)
    refine ⟨W,hopen.mem_nhds hx,?_⟩
    refine (hg.mono_set (hW.trans Set.inter_subset_right)).mono'
      (measurable_const.mul hψ |>.exp |>.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' hopen.measurableSet]
    filter_upwards [hV] with y hy
    intro hw
    rw [norm_eq_abs,abs_of_pos (exp_pos _)]
    exact show y ∈ {z | exp (-2*a*ψ z) ≤ g z} from he.symm ▸
      (show y ∈ U ∩ V from ⟨(hW hw).1,hy⟩)
  · exact fun h a ha ha' => ⟨_,h a ha ha',Eventually.of_forall fun _ => le_rfl⟩

lemma ClosedTest.compare (hu : ClosedTest x u) {C : ℝ}
    (h : ∀ᶠ y in near x, u y ≤ v y + C) : ClosedTest x v := by
  intro a ha ha'
  obtain ⟨g,hg,hg'⟩ := hu a ha ha'
  refine ⟨exp (2*a*C) • g,hg.smul _,?_⟩
  filter_upwards [h,hg'] with y hy hy'
  calc
    _ ≤ exp (2*a*C + -2*a*u y) := exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hy ha.le])
    _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_left hy' (exp_pos _).le

lemma ClosedTest.mid (hu : ClosedTest x u) (hv : ClosedTest x v) :
    ClosedTest x (fun y => (u y + v y)/2) := by
  intro a ha ha'
  obtain ⟨f,hf,hf'⟩ := hu a ha ha'
  obtain ⟨g,hg,hg'⟩ := hv a ha ha'
  refine ⟨f+g,hf.add hg,?_⟩
  filter_upwards [hf',hg'] with y hy hz
  apply le_trans _ (add_le_add hy hz)
  rcases le_total (u y) (v y) with h | h
  · exact (exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_right (exp_pos _).le)
  · exact (exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_left (exp_pos _).le)

def L (f : Poly n) (y : Point n) := log ‖MvPolynomial.eval y f‖
def addLog (ψ : Weight n) (s : ℝ) (f : Poly n) : Weight n := fun y => ψ y + s*L f y

def Positive (x : Point n) (ψ : Weight n) (f : Poly n) : Prop :=
  f ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ ClosedTest x (addLog ψ s f)

/-- The zero set of a nonzero polynomial has volume zero. -/
def NullLoci (n : ℕ) : Prop :=
  ∀ f : Poly n, f ≠ 0 → ∀ᵐ y ∂(volume : Measure (Point n)), MvPolynomial.eval y f ≠ 0

/-- Only this case of the splitting lemma is used for closure under addition. -/
def MaxRule (x : Point n) (ψ : Weight n) : Prop :=
  ∀ f g : Poly n, f ≠ 0 → g ≠ 0 → ∀ s : ℝ, 0 < s →
    ClosedTest x (fun y => ψ y + s * max (L f y) (L g y)) →
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ s ∧
      ClosedTest x (fun y => ψ y + t*L f y + (s-t)*L g y)

lemma log_bounded (x : Point n) (f : Poly n) : ∃ C : ℝ, ∀ᶠ y in near x, L f y ≤ C := by
  let C := ‖MvPolynomial.eval x f‖ + 1
  have h : ∀ᶠ y in 𝓝 x, ‖MvPolynomial.eval y f‖ < C :=
    (MvPolynomial.continuous_eval f).norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one _))
  exact ⟨C, (h.filter_mono inf_le_left).mono fun _ hy =>
    (log_le_self (norm_nonneg _)).trans hy.le⟩

lemma weaken {s t : ℝ} {f : Poly n} (h : ClosedTest x (addLog ψ s f)) (ht : t ≤ s) :
    ClosedTest x (addLog ψ t f) := by
  obtain ⟨C,hC⟩ := log_bounded x f
  apply h.compare (C := (s-t)*C)
  filter_upwards [hC] with y hy
  unfold addLog
  linarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht)]

lemma Positive.multiply (null : NullLoci n) {f g : Poly n}
    (hf : Positive x ψ f) (hg : Positive x ψ g) : Positive x ψ (f*g) := by
  obtain ⟨hf,s,hs,hu⟩ := hf
  obtain ⟨hg,t,ht,hv⟩ := hg
  let r := min s t
  have hr : 0 < r := lt_min hs ht
  refine ⟨mul_ne_zero hf hg,r/2,by positivity,?_⟩
  apply ((weaken hu (min_le_left s t)).mid (weaken hv (min_le_right s t))).compare (C := 0)
  filter_upwards [(null f hf).filter_mono inf_le_right,
    (null g hg).filter_mono inf_le_right] with y hy hy'
  simp only [L,addLog,MvPolynomial.eval_mul,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr hy'),r]
  exact le_of_eq (by ring)

lemma Positive.right (null : NullLoci n) {f g : Poly n}
    (h : Positive x ψ (f*g)) : Positive x ψ g := by
  obtain ⟨hne,s,hs,h⟩ := h
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨C,hC⟩ := log_bounded x f
  refine ⟨hg,s,hs,h.compare (C := s*C) ?_⟩
  filter_upwards [hC,(null f hf).filter_mono inf_le_right,
    (null g hg).filter_mono inf_le_right] with y hb hy hy'
  have he : L (f*g) y = L f y + L g y := by
    rw [L,MvPolynomial.eval_mul,norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr hy')]
    rfl
  unfold addLog
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hb hs.le]

lemma Positive.summand (null : NullLoci n) (split : MaxRule x ψ)
    {f g : Poly n} (h : Positive x ψ (f+g)) : Positive x ψ f ∨ Positive x ψ g := by
  by_cases hf : f = 0
  · exact Or.inr (by simpa [hf] using h)
  by_cases hg : g = 0
  · exact Or.inl (by simpa [hg] using h)
  obtain ⟨hne,s,hs,h⟩ := h
  have hmax : ClosedTest x (fun y => ψ y + s*max (L f y) (L g y)) := by
    apply h.compare (C := s * log 2)
    filter_upwards [(null (f+g) hne).filter_mono inf_le_right,
      (null f hf).filter_mono inf_le_right,(null g hg).filter_mono inf_le_right] with y h0 h1 h2
    have hl : L (f+g) y ≤ log 2 + max (L f y) (L g y) := by
      let F := MvPolynomial.eval y f
      let G := MvPolynomial.eval y g
      have he : ‖MvPolynomial.eval y (f+g)‖ ≤ ‖F‖ + ‖G‖ := by
        rw [MvPolynomial.eval_add]; exact norm_add_le F G
      apply (log_le_log (norm_pos_iff.mpr h0)
        (he.trans (show ‖F‖+‖G‖ ≤ 2*max ‖F‖ ‖G‖ by
          linarith [le_max_left ‖F‖ ‖G‖,le_max_right ‖F‖ ‖G‖]))).trans
      rw [Real.log_mul (by norm_num) (ne_of_gt (lt_max_of_lt_left (norm_pos_iff.mpr h1)))]
      rcases le_total ‖F‖ ‖G‖ with hfg | hfg
      · rw [max_eq_right hfg]
        exact add_le_add le_rfl (le_max_right _ _)
      · rw [max_eq_left hfg]
        exact add_le_add le_rfl (le_max_left _ _)
    unfold addLog
    linarith [mul_le_mul_of_nonneg_left hl hs.le]
  obtain ⟨t,ht,ht',htest⟩ := split f g hf hg s hs hmax
  rcases ht.eq_or_lt with hzero | hpos
  · subst t
    exact Or.inr ⟨hg,s,hs,by unfold addLog; simpa using htest⟩
  · obtain ⟨C,hC⟩ := log_bounded x g
    refine Or.inl ⟨hf,t,hpos,htest.compare (C := (s-t)*C) ?_⟩
    filter_upwards [hC] with y hy
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht'))

def primeIdeal (null : NullLoci n) (split : MaxRule x ψ) : Ideal (Poly n) where
  carrier := {f | ¬ Positive x ψ f}
  zero_mem' := fun h => h.1 rfl
  add_mem' := fun hf hg h => (Positive.summand null split h).elim hf hg
  smul_mem' := fun _ _ hg h => hg (Positive.right null h)

theorem isPrime (null : NullLoci n) (split : MaxRule x ψ) (hψ : ClosedTest x ψ) :
    (primeIdeal null split).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    intro h
    exact h ⟨one_ne_zero,1,one_pos,by unfold addLog; simpa [L] using hψ⟩
  · intro f g h
    change (¬ Positive x ψ f) ∨ ¬ Positive x ψ g
    by_contra! h'
    exact h (Positive.multiply null h'.1 h'.2)

end Flatness.Local
