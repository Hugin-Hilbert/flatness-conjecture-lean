import Flatness.RadialIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Lower bounds integrated on shrinking product neighborhoods.
The transverse radius is t^M and the longitudinal radius is t^l, up to
the same positive constant. -/
noncomputable section
open Set MeasureTheory Metric Real Filter
open scoped Topology ENNReal
namespace Flatness.Local.ThinTube

variable {d k M l : ℕ} {t a : ℝ}

def tube (d l M : ℕ) (v : Point k) (a t : ℝ) :=
  ball (0 : Point d) (t^M * a) ×ˢ ball ((t:ℂ) • v) (t^l * a)

lemma ball_volume (x : Point d) (m : ℕ) (ht : 0 < t) (a : ℝ) :
    volume.real (ball x (t^m*a)) = t^(m*(2*d)) * volume.real (ball (0 : Point d) a) := by
  have hdim : Module.finrank ℝ (Point d) = 2*d := by
    rw [finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin]
  rw [measureReal_def,measureReal_def, Measure.addHaar_ball_mul_of_pos volume x (pow_pos ht m),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hdim,pow_mul t m (2*d)]

lemma ball_positive (d : ℕ) (ha : 0 < a) : 0 < volume.real (ball (0 : Point d) a) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0,mem_ball_self ha⟩).ne'
    measure_ball_lt_top.ne

lemma tube_volume (v : Point k) (ht : 0 < t) :
    volume.real (tube d l M v a t) =
      (volume.real (ball (0 : Point d) a) * volume.real (ball (0 : Point k) a)) *
      t^(M*(2*d) + l*(2*k)) := by
  rw [tube,Measure.volume_eq_prod,measureReal_prod_prod,ball_volume _ _ ht,
    ball_volume _ _ ht,pow_add]
  ring

lemma tube_close {v : Point k} (hlM : l ≤ M) (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ 1)
    {z : Point d × Point k} (hz : z ∈ tube d l M v a t) :
    dist z ((0:Point d),(t:ℂ) • v) ≤ t^l*a := by
  rw [Prod.dist_eq]
  exact max_le ((mem_ball.mp hz.1).le.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le ht' hlM) ha.le))
    (mem_ball.mp hz.2).le

lemma tube_eventually (v : Point k) (hl : 0 < l) (hlM : l ≤ M) (ha : 0 < a)
    {U : Set (Point d × Point k)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, tube d l M v a t ⊆ U ∧ ((0:Point d),(t:ℂ) • v) ∈ U := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have small : ∀ᶠ t : ℝ in 𝓝 0, t^l*a + t*‖v‖ < r := by
    have hc : Continuous (fun t : ℝ => t^l*a + t*‖v‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds
      (by simpa [zero_pow hl.ne'] using hr : (0:ℝ)^l*a+0*‖v‖ < r))
  filter_upwards [self_mem_nhdsWithin, (ge_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds,small.filter_mono nhdsWithin_le_nhds] with t ht ht' hsmall
  change 0 < t at ht
  have hV : dist ((0:Point d),(t:ℂ) • v) (0 : Point d × Point k) = t*‖v‖ := by
    rw [dist_zero_right,Prod.norm_def]
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos ht, max_eq_right
      (mul_nonneg ht.le (norm_nonneg v))]
  constructor
  · intro z hz
    apply hsub
    rw [mem_ball]
    apply lt_of_le_of_lt (dist_triangle _ ((0:Point d),(t:ℂ) • v) _) _
    rw [hV]
    exact (add_le_add_left (tube_close hlM ha ht ht' hz) _).trans_lt hsmall
  · apply hsub
    rw [mem_ball,hV]
    exact (le_add_of_nonneg_left (mul_nonneg (pow_pos ht l).le ha.le)).trans_lt hsmall

lemma order_contradiction {A B : ℝ} {i j : ℕ} (ha : 0 < A) (hij : i < j)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, A*t^i ≤ B*t^j) : False := by
  have hl : Tendsto (fun t : ℝ => B*t^(j-i)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => B*t^(j-i)) := by fun_prop
    simpa only [zero_pow (Nat.sub_pos_of_lt hij).ne',mul_zero] using
      (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply ha.not_ge
  apply ge_of_tendsto hl
  filter_upwards [h,self_mem_nhdsWithin] with t ht ht0
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < t from ht0) i)
  rwa [mul_assoc,← pow_add,Nat.sub_add_cancel hij.le]

lemma obstruction (v : Point k) {C D : ℝ} (hc : 0 < C) (hd : 0 < D) (ha : 0 < a)
    (hl : 0 < l) (hM : 2*l*(k+1) < M) {f : Point d × Point k → ℝ}
    (h : IntegrableAtFilter f (𝓝 0) volume)
    (hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ tube d l M v a t,
      (C*t^l)^2 ≤ (D*t^M)^(2*d+1) * ‖f z‖) : False := by
  obtain ⟨U,hU,hi⟩ := h
  let B := ∫ z in U, ‖f z‖
  let V := volume.real (ball (0 : Point d) a) * volume.real (ball (0 : Point k) a)
  have hv : 0 < V := mul_pos (ball_positive _ ha) (ball_positive _ ha)
  have hlM : l ≤ M := by nlinarith
  have hexp : M*(2*d) + l*(2*k) + l*2 < M*(2*d+1) := by nlinarith
  apply order_contradiction (B := D^(2*d+1)*B) (mul_pos hv (pow_pos hc 2)) hexp
  filter_upwards [hb,tube_eventually v hl hlM ha hU,self_mem_nhdsWithin] with t ht htu ht0
  change 0 < t at ht0
  let T := tube d l M v a t
  let A := (D*t^M)^(2*d+1)
  have hA : 0 < A := by unfold A; positivity
  have hm : MeasurableSet T := measurableSet_ball.prod measurableSet_ball
  have hfin : volume T ≠ ⊤ := by
    unfold T tube
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne
  have hu : IntegrableOn (fun z => ‖f z‖) U := hi.norm
  have hvb : (∫ z in T, ‖f z‖) ≤ B :=
    setIntegral_mono_set hu (Eventually.of_forall fun _ => norm_nonneg _) htu.1.eventuallyLE
  have hi' : IntegrableOn (fun z => A * ‖f z‖) T :=
    (hu.mono_set htu.1).const_mul A
  have hi'' : IntegrableOn (fun _ => (C*t^l)^2) T := integrableOn_const hfin
  have hle := setIntegral_mono_on hi'' hi' hm (ht)
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at hle
  have hb' := hle.trans (mul_le_mul_of_nonneg_left hvb hA.le)
  dsimp only [T,A] at hb'
  rw [tube_volume v ht0] at hb'
  unfold V
  rw [mul_pow C, mul_pow D, ← pow_mul t l, ← pow_mul t M] at hb'
  rw [pow_add t (M*(2*d) + l*(2*k))]
  ring_nf at hb' ⊢
  exact hb'

end Flatness.Local.ThinTube
