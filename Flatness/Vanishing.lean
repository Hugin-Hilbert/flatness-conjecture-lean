import Flatness.ZeroSet

/-! Section 2, Lemma 3. Derive the threshold cost from the radial instance
of splitting a maximum. The norm on a finite product is the sup norm.
Changing it to the Euclidean norm only adds a bounded logarithm. -/
noncomputable section
open MvPolynomial Filter MeasureTheory Real
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {ψ : Weight n} {l j : ℕ}

def boundedOrder (x : Point n) (l : ℕ) (p : Poly n) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, ‖eval y p‖ ≤ B * ‖y-x‖ ^ l

lemma order_zero (x : Point n) (p : Poly n) : boundedOrder x 0 p := by
  refine ⟨‖eval x p‖ + 1,by positivity,?_⟩
  have h : ∀ᶠ y in 𝓝 x, ‖eval y p‖ < ‖eval x p‖ + 1 :=
    (continuous_eval p).norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h] with y hy
  simpa using hy.le

lemma order_mul {p q : Poly n} (hp : boundedOrder x l p) (hq : boundedOrder x j q) :
    boundedOrder x (l+j) (p*q) := by
  obtain ⟨B,hb,hp⟩ := hp
  obtain ⟨C,hc,hq⟩ := hq
  refine ⟨B*C,mul_pos hb hc,?_⟩
  filter_upwards [hp,hq] with y hy hz
  rw [map_mul,norm_mul,pow_add,mul_mul_mul_comm B]
  exact mul_le_mul hy hz (by positivity) (by positivity)

def orderIdeal (x : Point n) (l : ℕ) : Ideal (Poly n) where
  carrier := {p | boundedOrder x l p}
  zero_mem' := ⟨1,one_pos, Eventually.of_forall fun y => by
    rw [map_zero,norm_zero]; positivity⟩
  add_mem' := by
    rintro p q ⟨B,hb,hp⟩ ⟨C,hc,hq⟩
    refine ⟨B+C,add_pos hb hc,?_⟩
    filter_upwards [hp,hq] with y hy hz
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add hy hz)
  smul_mem' := by
    intro a p hp
    have h := order_mul (order_zero x a) (show boundedOrder x l p from hp)
    rw [zero_add] at h
    exact h

def pointIdeal (x : Point n) :=
  Ideal.span (Set.range (fun i : Fin n => X i - C (x i) : Fin n → Poly n))

lemma order_one (x : Point n) : pointIdeal x ≤ orderIdeal x 1 := by
  rw [pointIdeal,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  refine ⟨1,one_pos,Eventually.of_forall fun y => ?_⟩
  rw [map_sub,eval_X,eval_C,one_mul,pow_one]
  exact norm_le_pi_norm (y-x) i

lemma order_pow (x : Point n) (l : ℕ) : pointIdeal x ^ l ≤ orderIdeal x l := by
  induction l with
  | zero => exact fun p _ => order_zero x p
  | succ l ih =>
    rw [pow_succ, Ideal.mul_le]
    exact fun _ hp _ hq => order_mul (ih hp) (order_one x hq)

def radial (x : Point n) (y : Point n) := log ‖y-x‖
def radialTest (x : Point n) (ψ : Weight n) (t : ℝ) :=
  ClosedTest x (fun y => ψ y + t * radial x y)

/-- Lemma 2 for a radial factor and one polynomial factor. -/
def RadialRule (x : Point n) (ψ : Weight n) : Prop :=
  ∀ (k : Poly n), k ≠ 0 → ∀ (l : ℕ) (s t : ℝ), 0 ≤ s → 0 ≤ t →
    ClosedTest x (fun y => ψ y + t*radial x y + s*max (l*radial x y) (L k y)) →
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ s ∧
      ClosedTest x (fun y => ψ y + (t+(s-b)*l)*radial x y + b*L k y)

lemma order_cost (hn : 0 < n) (split : MaxRule x ψ) (rule : RadialRule x ψ)
    {h : Poly n} (h0 : h ≠ 0)
    (hh : h ∈ pointIdeal x ^ l ⊔ primeIdeal (nullLoci n) split)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (htest : radialTest x (addLog ψ s h) t) :
    radialTest x ψ (t+s*l) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hrad : ∀ᶠ y in near x, 0 < ‖y-x‖ :=
    ((volume.ae_ne x).filter_mono (show near x ≤ _ from inf_le_right)).mono
      fun _ h => norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hgood : ∀ᶠ y in near x, 0 < ‖eval y h‖ :=
    ((nullLoci n h h0).filter_mono inf_le_right).mono fun _ h => norm_pos_iff.mpr h
  obtain ⟨p,hp,k,hk,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨B,hb,hB⟩ := order_pow x l hp
  unfold radialTest at *
  by_cases hk0 : k = 0
  · rw [hk0,add_zero] at he
    subst p
    apply htest.compare (C := s*log B)
    filter_upwards [hgood,hrad,hB.filter_mono inf_le_left] with y hg hy hby
    have hlog := log_le_log hg hby
    rw [Real.log_mul hb.ne' (pow_pos hy _).ne',Real.log_pow] at hlog
    unfold addLog L radial
    linarith [mul_le_mul_of_nonneg_left hlog hs]
  have hm : ClosedTest x (fun y => ψ y + t*radial x y + s*max (l*radial x y) (L k y)) := by
    apply htest.compare (C := s * log (B+1))
    filter_upwards [hgood,hrad,hB.filter_mono inf_le_left,
      (nullLoci n k hk0).filter_mono inf_le_right] with y hg hy hby hky
    let M := max (‖y-x‖^l) ‖eval y k‖
    have hm : 0 < M := lt_max_of_lt_left (pow_pos hy _)
    have hsum : ‖eval y h‖ ≤ (B+1)*M := by
      rw [← he,map_add,add_mul,one_mul]
      exact (norm_add_le _ _).trans (add_le_add
        (hby.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le)) (le_max_right _ _))
    have hlog := log_le_log hg hsum
    rw [Real.log_mul (by positivity) hm.ne'] at hlog
    have hmax : log M ≤ max (l * radial x y) (L k y) := by
      unfold M radial L
      rcases le_total (‖y-x‖^l) ‖eval y k‖ with h | h
      · rw [max_eq_right h]; exact le_max_right _ _
      · rw [max_eq_left h,Real.log_pow]; exact le_max_left _ _
    have hh' := hlog.trans (add_le_add le_rfl hmax)
    unfold addLog L at *
    linarith [mul_le_mul_of_nonneg_left hh' hs]
  obtain ⟨b,hb0,hbs,hbtest⟩ := rule k hk0 l s t hs ht hm
  rcases hb0.eq_or_lt with hzero|hpos
  · subst b
    simpa using hbtest
  · exfalso
    apply hk
    refine ⟨hk0,b,hpos,hbtest.compare (C := 0) ?_⟩
    have hr : ∀ᶠ y in 𝓝 x, ‖y-x‖ < 1 := by
      filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
      exact (dist_eq_norm y x) ▸ (Metric.mem_ball.mp hy)
    filter_upwards [hr.filter_mono inf_le_left] with y hy
    have hnlog : radial x y ≤ 0 := Real.log_nonpos (norm_nonneg _) hy.le
    have hcoef := add_nonneg ht (mul_nonneg (sub_nonneg.mpr hbs) (Nat.cast_nonneg l))
    unfold addLog
    linarith [mul_nonpos_of_nonneg_of_nonpos hcoef hnlog]

end Flatness.Local
