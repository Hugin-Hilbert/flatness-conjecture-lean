import Flatness.BinAtomsDef

/-! Discretize the negative part of a logarithm on a bounded ball.
Clipping the positive part gives a uniform additive error on each ball. -/
noncomputable section
open Real Set MvPolynomial
namespace Flatness.Local
variable {n k : ℕ} {ψ : Weight n}

lemma log_norm_on_ball {E : Type*} [NormedAddCommGroup E] {f : Point n → E}
    (hf : Continuous f) (x : Point n) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball x r, log ‖f z‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun z hz => ?_⟩
  rcases eq_or_ne (f z) 0 with he|he
  · simp [he]
  have hn := hC z (Metric.ball_subset_closedBall hz)
  exact (log_le_sub_one_of_pos (norm_pos_iff.mpr he)).trans
    ((sub_le_self _ one_pos.le).trans (hn.trans (le_max_left _ _)))

lemma LogForm.upper_on_ball (h : LogForm ψ) (x : Point n) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball x r, ψ z ≤ C := by
  induction h with
  | zero => exact ⟨0,le_rfl,fun _ _ => le_rfl⟩
  | log f => exact log_norm_on_ball (continuous_eval f) x r
  | radius y => exact log_norm_on_ball (continuous_id.sub continuous_const) x r
  | linear e y =>
    exact log_norm_on_ball ((e.continuous.comp (continuous_id.sub continuous_const)).fst) x r
  | tuple S hS =>
    choose B hB h using fun f : Poly n => log_norm_on_ball (continuous_eval f) x r
    have hg : hS.choose ∈ S := hS.choose_spec
    refine ⟨S.sup' hS B,(hB hS.choose).trans (Finset.le_sup' B hg),fun z hz => ?_⟩
    rw [block,Finset.sup'_apply]
    exact (Finset.sup'_le_iff _ _).mpr fun f hf => (h f z hz).trans (Finset.le_sup' B hf)
  | add _ _ ih jh =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD,h'⟩ := jh
    exact ⟨C+D,add_nonneg hC hD,fun z hz => add_le_add (h z hz) (h' z hz)⟩
  | @scale _ _ s hs ih =>
    obtain ⟨C,hC,h⟩ := ih
    exact ⟨s*C,mul_nonneg hs hC,fun z hz => mul_le_mul_of_nonneg_left (h z hz) hs⟩

lemma chart_bounded {x : Point n} {r : ℝ} {y : V (n+n)}
    (h : chartPoint x r y ∈ Metric.ball x r) : ∀ i, |y i| ≤ 1 := by
  have hnorm : ‖chartPoint x r y - x‖ < r := by rwa [← dist_eq_norm,← Metric.mem_ball]
  have hr := (norm_nonneg _).trans_lt hnorm
  have he (i : Fin n) :
      ‖(y (Fin.castAdd n i) : ℂ) + (y (Fin.natAdd n i) : ℂ) * Complex.I‖ ≤ 1 := by
    have hi := (norm_le_pi_norm (chartPoint x r y - x) i).trans hnorm.le
    simp only [Pi.sub_apply,chartPoint,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr] at hi
    exact (mul_le_mul_iff_right₀ hr).mp (by rwa [mul_one])
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa using (Complex.abs_re_le_norm _).trans (he j)
  · simpa using (Complex.abs_im_le_norm _).trans (he j)

def bucket (t u : ℝ) : Prop :=
  exp (-1) * t < exp (min 0 u) ∧ exp (min 0 u) ≤ t

lemma bucket_iff (u : ℝ) (j : ℕ) :
    bucket (exp (-(j:ℝ))) u ↔ ⌊-min 0 u⌋₊ = j := by
  rw [bucket, ← exp_add,exp_lt_exp,exp_le_exp,
    Nat.floor_eq_iff (neg_nonneg.mpr (min_le_left 0 u))]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma bucket_error {C u : ℝ} {j : ℕ} (hC : 0 ≤ C) (hu : u ≤ C)
    (h : bucket (exp (-(j:ℝ))) u) : |u + (j:ℝ)| ≤ C+1 := by
  rw [bucket,← exp_add,exp_lt_exp,exp_le_exp] at h
  rw [abs_le]
  rcases le_total 0 u with hu'|hu'
  · rw [min_eq_left hu'] at h
    constructor <;> linarith
  · rw [min_eq_right hu'] at h
    constructor <;> linarith

end Flatness.Local
