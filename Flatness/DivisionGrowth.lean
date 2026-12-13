import Flatness.Tables
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Growth bounds for the weights used in scalar division. The logarithm
of zero is set to zero, so the estimates include the zero loci. -/
noncomputable section
open MvPolynomial Real MeasureTheory Set Metric Filter
open scoped Topology
namespace Flatness.Local.Division
variable {n d k : ℕ} {ψ v : Weight n}

/-- An upper bound affine in the logarithm of the ambient radius. -/
def Upper (ψ : Weight n) : Prop :=
  ∃ C D : ℝ, 0 ≤ D ∧ ∀ z, ψ z ≤ C + D*log (1+‖z‖)

lemma base_nonneg (z : Point n) : 0 ≤ log (1+‖z‖) :=
  log_nonneg (le_add_of_nonneg_right (norm_nonneg _))

lemma Upper.add (hu : Upper ψ) (hv : Upper v) : Upper (fun z => ψ z + v z) := by
  obtain ⟨C,D,hD,h⟩ := hu
  obtain ⟨A,B,hB,h'⟩ := hv
  refine ⟨C+A,D+B,add_nonneg hD hB,fun z => ?_⟩
  linarith only [h z,h' z]

lemma Upper.scale (hu : Upper ψ) {a : ℝ} (ha : 0 ≤ a) : Upper (fun z => a*ψ z) := by
  obtain ⟨C,D,hD,h⟩ := hu
  refine ⟨a*C,a*D,mul_nonneg ha hD,fun z => ?_⟩
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (h z) ha

private lemma upper_log {f : Point n → ℝ} (hf : ∀ z, 0 ≤ f z) {A : ℝ} {m : ℕ}
    (ha : 1 ≤ A) (h : ∀ z, f z ≤ A*(1+‖z‖)^m) :
    Upper (fun z => log (f z)) := by
  refine ⟨log A,m,Nat.cast_nonneg _,fun z => ?_⟩
  change log (f z) ≤ _
  rcases (hf z).eq_or_lt with hz|hz
  · rw [← hz,log_zero]
    exact add_nonneg (log_nonneg ha) (mul_nonneg (by positivity) (base_nonneg _))
  have hb := log_le_log hz (h z)
  rwa [log_mul (zero_lt_one.trans_le ha).ne' (by positivity),log_pow] at hb

private lemma poly_bound (f : Poly n) :
    ∃ (A : ℝ) (m : ℕ), 1 ≤ A ∧ ∀ z : Point n, ‖eval z f‖ ≤ A*(1+‖z‖)^m := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨1+‖c‖,0,by simp,fun z => by simp⟩
  | add f g ih jh =>
    obtain ⟨A,p,ha,hp⟩ := ih
    obtain ⟨B,q,hb,hq⟩ := jh
    refine ⟨A+B,max p q,by linarith,fun z => ?_⟩
    rw [map_add,add_mul]
    have h1 : 1 ≤ 1+‖z‖ := by simp
    exact (norm_add_le _ _).trans (add_le_add
      ((hp z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _))
        (zero_le_one.trans ha)))
      ((hq z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _))
        (zero_le_one.trans hb))))
  | mul_X f i ih =>
    obtain ⟨A,p,ha,hp⟩ := ih
    refine ⟨A,p+1,ha,fun z => ?_⟩
    rw [map_mul,eval_X,norm_mul,pow_succ,← mul_assoc]
    exact mul_le_mul (hp z) ((norm_le_pi_norm _ _).trans (le_add_of_nonneg_left zero_le_one))
      (norm_nonneg _) ((norm_nonneg _).trans (hp z))

private lemma log_poly (f : Poly n) : Upper (L f) := by
  obtain ⟨A,m,ha,h⟩ := poly_bound f
  exact upper_log (fun _ => norm_nonneg _) ha h

private lemma shifted_le (x z : Point n) : ‖z-x‖ ≤ (1+‖x‖)*(1+‖z‖) := by
  refine (norm_sub_le _ _).trans ?_
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg z)]

private lemma log_radius (x : Point n) : Upper (radial x) :=
  upper_log (m := 1) (A := 1+‖x‖) (fun _ => norm_nonneg _) (by simp)
    (fun z => by rw [pow_one]; exact shifted_le x z)

private lemma log_linear (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) :
    Upper (fun z => log ‖(e (z-x)).1‖) := by
  let a := e.toContinuousLinearMap
  refine upper_log (A := (1+‖a‖)*(1+‖x‖)) (m := 1) (fun _ => norm_nonneg _)
    (one_le_mul_of_one_le_of_one_le (by simp) (by simp)) (fun z => ?_)
  rw [pow_one,mul_assoc]
  exact ((norm_fst_le _).trans (a.le_opNorm (z-x))).trans
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) (shifted_le x z)
      (norm_nonneg _) (by positivity))

theorem upper_of_logForm (h : LogForm ψ) : Upper ψ := by
  induction h with
  | zero => exact ⟨0,0,le_rfl,fun _ => by simp⟩
  | log f => exact log_poly f
  | radius x => exact log_radius x
  | linear e x => exact log_linear e x
  | tuple S hs =>
    choose C D hD h using (fun f : Poly n => log_poly f)
    refine ⟨S.sup' hs C,S.sup' hs D,?_,fun z => ?_⟩
    · obtain ⟨i,hi⟩ := hs
      exact (hD i).trans (Finset.le_sup' D hi)
    · rw [block,Finset.sup'_apply]
      exact (Finset.sup'_le_iff _ _).mpr fun f hf =>
        (h f z).trans (add_le_add (Finset.le_sup' C hf)
          (mul_le_mul_of_nonneg_right (Finset.le_sup' D hf) (base_nonneg z)))
  | add _ _ ih jh => exact ih.add jh
  | scale _ ha ih => exact ih.scale ha

lemma Upper.decay (h : Upper ψ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ z, C / (1+‖z‖)^N ≤ exp (-2*ψ z) := by
  obtain ⟨A,D,_,ha⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (2*D)
  refine ⟨exp (-2*A),N,exp_pos _,fun z => ?_⟩
  have he : (1+‖z‖)^N = exp (N * log (1+‖z‖)) := by
    rw [exp_nat_mul,exp_log (by positivity)]
  rw [he,← exp_sub,exp_le_exp]
  linarith only [ha z,mul_le_mul_of_nonneg_right hN.le (base_nonneg z)]

theorem polynomial_lower (h : LogForm ψ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ z, C * (1+‖z‖)^(-(N:ℝ)) ≤ exp (-2*ψ z) := by
  obtain ⟨C,N,hC,he⟩ := (upper_of_logForm h).decay
  refine ⟨C,N,hC,?_⟩
  intro z
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv]
  exact he z

def tubeLog (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (M : ℕ) (z : Point n) :=
  log (max ‖(e (z-x)).1‖ (‖z-x‖^M))

def weighted (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (M : ℕ)
    (ψ : Weight n) (H : Point n → ℂ) (z : Point n) : ENNReal :=
  ENNReal.ofReal (‖H z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-(2:ℝ))) *
    ENNReal.ofReal (exp (-2*ψ z - (2*(d:ℝ)+1) * tubeLog e x M z))

lemma upper_tube (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (M : ℕ) :
    Upper (tubeLog e x M) := by
  obtain ⟨A,B,hB,h₁⟩ := log_linear e x
  obtain ⟨C,D,hD,h₂⟩ := (log_radius x).scale (Nat.cast_nonneg (α := ℝ) M)
  refine ⟨max A C,max B D,hB.trans (le_max_left _ _),fun z => ?_⟩
  unfold tubeLog
  rcases le_total ‖(e (z-x)).1‖ (‖z-x‖^M) with h|h
  · rw [max_eq_right h,log_pow]
    exact (h₂ z).trans (add_le_add (le_max_right _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (base_nonneg z)))
  · rw [max_eq_left h]
    exact (h₁ z).trans (add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (base_nonneg z)))

def logSquare (z : Point n) := log (1 + ∑ i, ‖z i‖^2)

lemma upper_square (n : ℕ) : Upper (logSquare (n := n)) := by
  apply upper_log (f := fun z : Point n => 1+∑ i, ‖z i‖^2) (m := 2) (A := n+1)
    (fun _ => by positivity) (by simp)
  intro z
  have h (i : Fin n) : ‖z i‖^2 ≤ (1+‖z‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans
      (le_add_of_nonneg_left zero_le_one)) _
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [add_mul,one_mul]
  linarith [one_le_pow₀ (show 1 ≤ 1+‖z‖ by simp) (n := 2)]

variable {x : Point n} {M : ℕ} {H : Point n → ℂ}
  {e : Point n ≃L[ℂ] (Point d × Point k)}

def tubePart (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (M : ℕ) (z : Point n) :=
  ((2*(d:ℝ)+1)/2) * tubeLog e x M z

lemma upper_part (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (M : ℕ) :
    Upper (tubePart e x M) :=
  (upper_tube e x M).scale (by positivity)

lemma measurable_part (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) (M : ℕ) :
    Measurable (tubePart e x M) := by
  have hc : Continuous (fun z : Point n => max ‖(e (z-x)).1‖ (‖z-x‖^M)) :=
    (e.continuous.comp (continuous_id.sub continuous_const)).fst.norm.max
      ((continuous_id.sub continuous_const).norm.pow _)
  exact measurable_const.mul hc.measurable.log

lemma weighted_eq (z : Point n) :
    weighted e x M ψ H z = ENNReal.ofReal (‖H z‖^2 *
      exp (-2*(ψ z + tubePart e x M z + logSquare z))) := by
  have hp : 0 < 1 + ∑ i, ‖z i‖^2 := by positivity
  unfold weighted
  rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (rpow_nonneg hp.le _)),
    rpow_def_of_pos hp,mul_assoc,← exp_add]
  unfold tubePart logSquare
  congr 3
  ring

private lemma integrable_of_lintegral {f : Weight n} (S : Set (Point n))
    (hf : AEStronglyMeasurable f volume) (hn : ∀ z, 0 ≤ f z)
    (g : Point n → ENNReal) (hg : (∫⁻ z in S, g z) < ⊤)
    {C : ℝ} (hm : ∀ z ∈ S, ENNReal.ofReal (f z) ≤ ENNReal.ofReal C * g z)
    (hS : MeasurableSet S) : IntegrableOn f S volume := by
  refine ⟨hf.restrict, (hasFiniteIntegral_iff_ofReal (f := f) (Eventually.of_forall hn)).mpr ?_⟩
  have he := lintegral_mono_ae (ae_restrict_of_forall_mem (μ := volume) hS hm)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at he
  exact he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg)

/-- A square-integrable holomorphic function in the exterior region for the
division weight has globally finite square integral with a polynomial denominator.
Continuity already suffices for the estimate on the missing compact ball. -/
theorem outside {R : ℝ} (hψ : LogForm ψ) (hH : Continuous H)
    (hi : (∫⁻ z in {z | R ≤ ‖z-x‖}, weighted e x M ψ H z) < ⊤) :
    ∃ N : ℕ, Integrable (fun z => ‖H z‖^2 / (1+‖z‖)^N) volume := by
  obtain ⟨C,N,hC,hb⟩ :=
    (((upper_of_logForm hψ).add (upper_part e x M)).add (upper_square n)).decay
  let f := fun z => ‖H z‖^2 / (1+‖z‖)^N
  have hf : Continuous f := (hH.norm.pow 2).div
    ((continuous_const.add continuous_norm).pow N) (fun z => by positivity)
  have hout : IntegrableOn f {z | R ≤ ‖z-x‖} volume := by
    refine integrable_of_lintegral _ hf.aestronglyMeasurable (fun z => by unfold f; positivity)
      _ hi (C := C⁻¹) ?_ (measurableSet_le measurable_const
        (measurable_id.sub measurable_const).norm)
    intro z _
    rw [weighted_eq,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc,mul_comm C⁻¹,mul_assoc]
    unfold f
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [le_inv_mul_iff₀ hC,← div_eq_mul_inv]
    exact hb z
  refine ⟨N,integrableOn_univ.mp ((hout.union (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall x R))).mono_set ?_)⟩
  intro z _
  rcases le_total R ‖z-x‖ with h|h
  · exact Or.inl h
  · exact Or.inr (mem_closedBall.mpr (by rwa [dist_eq_norm]))

private lemma Upper.local_bound (hv : Upper v) (x : Point n) :
    ∃ B : ℝ, ∀ z ∈ closedBall x 1, v z ≤ B := by
  obtain ⟨C,D,hD,h⟩ := hv
  refine ⟨C + D*log (1+(‖x‖+1)),fun z hz => ?_⟩
  have hn : ‖z‖ ≤ ‖x‖ + 1 := by
    rw [mem_closedBall,dist_eq_norm] at hz
    linarith only [hz,norm_sub_norm_le z x]
  exact (h z).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) hD))

private lemma local_part {u : Point n → ℂ} {φ : Weight n} (hm : AEStronglyMeasurable u volume)
    (hφ : Measurable φ) (hv : Upper v)
    (he : ∀ z, ψ z + tubePart e x M z + logSquare z = φ z + v z)
    (hi : (∫⁻ z, weighted e x M ψ u z) < ⊤) :
    IntegrableAtFilter (fun z => ‖u z‖^2 * exp (-2*φ z)) (𝓝 x) volume := by
  obtain ⟨B,hB⟩ := hv.local_bound x
  have hg : (∫⁻ z in closedBall x 1, weighted e x M ψ u z) < ⊤ :=
    (setLIntegral_le_lintegral _ _).trans_lt hi
  refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    integrable_of_lintegral _ ?_ (fun _ => by positivity) _ hg
      (C := exp (2*B)) ?_ measurableSet_closedBall⟩
  · exact ((hm.aemeasurable.norm.pow_const _).mul
      (measurable_const.mul hφ).exp.aemeasurable).aestronglyMeasurable
  · intro z hz
    rw [weighted_eq,he,← ENNReal.ofReal_mul (exp_pos _).le,mul_left_comm,← exp_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [hB z hz])) (sq_nonneg _))

theorem local_density {u : Point n → ℂ} (hψ : LogForm ψ) (hm : AEStronglyMeasurable u volume)
    (hi : (∫⁻ z, weighted e x M ψ u z) < ⊤) :
    IntegrableAtFilter (fun z => ‖u z‖^2 * density ψ z) (𝓝 x) volume :=
  local_part hm hψ.measurable ((upper_part e x M).add (upper_square n))
    (fun _ => add_assoc _ _ _) hi

theorem local_tube {u : Point n → ℂ} (hψ : LogForm ψ) (hm : AEStronglyMeasurable u volume)
    (hi : (∫⁻ z, weighted e x M ψ u z) < ⊤) :
    IntegrableAtFilter (fun z => ‖u z‖^2 *
      exp (-(2*(d:ℝ)+1) * log (max ‖(e (z-x)).1‖ (‖z-x‖^M)))) (𝓝 x) volume := by
  have ht := local_part hm (measurable_part e x M) ((upper_of_logForm hψ).add (upper_square n))
    (fun z => by ring) hi
  convert ht using 1
  funext z
  unfold tubePart tubeLog
  congr 2
  ring

end Flatness.Local.Division
