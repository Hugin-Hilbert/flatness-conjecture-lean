import Flatness.DivisionIntegral
import Flatness.EntirePolynomial
import Flatness.LineJet
import Flatness.ThinTube

/-! Recover a polynomial in the exposed ideal. Its restriction to the
kernel of the chosen forms has the prescribed finite jet, since any
failure of that equality forces the weighted tube integral to diverge. -/
noncomputable section
open Real MeasureTheory Set Filter MvPolynomial
open scoped Topology
namespace Flatness.Local.Division
variable {n d k M l : ℕ} {x : Point n} {g H : Point n → ℂ} {θ : Weight n}
  {e : Point n ≃L[ℂ] (Point d × Point k)} {w : Fin d → Poly n} {c R : ℝ}

lemma finite_cutoff (hθ : LogForm θ) (hg : ContDiff ℝ 1 g) (hg0 : g x = 0)
    (hw : ∀ z, (e (z-x)).1 = fun i => eval z (w i))
    (hsup : ∀ z ∈ tsupport g, ‖z-x‖ ≤ R ∧ ‖(e (z-x)).1‖ ≤ 2*c*‖z-x‖)
    (hi : IntegrableAtFilter (mass x w c θ 2) (𝓝 x) volume) :
    IntegrableAtFilter (fun z => ‖g z‖^2 * density θ z) (𝓝 x) volume := by
  obtain ⟨U,hU,hf⟩ := hi
  obtain ⟨L,V,hV,hL⟩ := (hg.contDiffAt (x:=x)).exists_lipschitzOnWith
  obtain ⟨W,hsub,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  refine ⟨W,ho.mem_nhds hx,?_⟩
  have hb := (hf.mono_set (hsub.trans inter_subset_left)).integrable.smul ((L:ℝ)^2)
  apply hb.mono' ((hg.continuous.measurable.norm.pow_const _).mul
    (measurable_const.mul hθ.measurable).exp).aestronglyMeasurable
  have hd (z) : 0 ≤ density θ z := (exp_pos _).le
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  change ‖‖g z‖^2 * density θ z‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hd z)),
    Pi.smul_apply,smul_eq_mul]
  by_cases hs : z ∈ tsupport g
  · have he := hL.dist_le_mul z (hsub hz).2 x (mem_of_mem_nhds hV)
    rw [hg0,dist_zero_right,dist_eq_norm] at he
    rw [mass,indicator_of_mem (in_region hw hsup hs),← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he 2) (hd z)
  · have hz' : g z = 0 := Classical.byContradiction (fun h => hs (subset_tsupport _ h))
    rw [hz',norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun y _ =>
      mul_nonneg (sq_nonneg _) (hd y)) _)

lemma finite_difference (hθ : LogForm θ) (hH : Continuous H)
    (hg : IntegrableAtFilter (fun z => ‖g z‖^2 * density θ z) (𝓝 x) volume)
    (hu : IntegrableAtFilter (fun z => ‖g z - H z‖^2 * density θ z) (𝓝 x) volume) :
    IntegrableAtFilter (fun z => ‖H z‖^2 * density θ z) (𝓝 x) volume := by
  obtain ⟨U,hU,hf⟩ := (hg.add hu).smul (2:ℝ)
  refine ⟨U,hU,?_⟩
  apply hf.integrable.mono' ((hH.measurable.norm.pow_const _).mul
    (measurable_const.mul hθ.measurable).exp).aestronglyMeasurable
  filter_upwards with z
  have hd : 0 ≤ density θ z := (exp_pos _).le
  have hle : ‖H z‖ ≤ ‖g z‖ + ‖g z - H z‖ := by
    simpa using norm_sub_le (g z) (g z - H z)
  have hsq : ‖H z‖^2 ≤ 2*(‖g z‖^2 + ‖g z - H z‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2,sq_nonneg (‖g z‖-‖g z-H z‖)]
  change ‖‖H z‖^2 * density θ z‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hd)]
  change _ ≤ 2 * (‖g z‖^2 * density θ z + ‖g z - H z‖^2 * density θ z)
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsq hd

theorem polynomial_solution (hθ : LogForm θ)
    (hsup : ∀ z ∈ tsupport g, ‖z-x‖ ≤ R ∧ ‖(e (z-x)).1‖ ≤ 2*c*‖z-x‖)
    (hH : Differentiable ℂ H)
    (hi : (∫⁻ z, weighted e x M θ (fun z => g z - H z) z) < ⊤) :
    ∃ Q : Poly n, ∀ z, H z = eval z Q := by
  apply entire_polynomial hH
  apply outside (e:=e) (x:=x) (M:=M) (R:=R+1) hθ hH.continuous
  have hm : MeasurableSet {z | R+1 ≤ ‖z-x‖} := measurableSet_le measurable_const
    (measurable_id.sub measurable_const).norm
  refine lt_of_le_of_lt ?_ hi
  refine le_trans ?_ (setLIntegral_le_lintegral
    (s := {z | R+1 ≤ ‖z-x‖}) (f := weighted e x M θ (fun z => g z - H z)))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hm] with z hz
  have he : g z = 0 := by
    by_contra h
    have := (hsup z (subset_tsupport g h)).1
    change R+1 ≤ ‖z-x‖ at hz
    linarith
  simp [weighted,he]

theorem restriction_jet {P Q : Poly n} (hd : 0 < d) (hdn : d < n)
    (e : Point n ≃L[ℂ] (Point d × Point (n-d))) (hl : 0 < l)
    (hM : 2*l*(n+1) < M) (hc : 0 < c) (hR : 0 < R)
    (hw : ∀ z, (e (z-x)).1 = fun i => eval z (w i))
    (hcore : ∀ z, ‖z-x‖ ≤ R/2 → ‖(e (z-x)).1‖ ≤ c*‖z-x‖ → g z = eval z P)
    (heq : ∀ z, H z = eval z Q)
    (hθ : LogForm θ) (hm : AEStronglyMeasurable (fun z => g z - H z) volume)
    (hi : (∫⁻ z, weighted e x M θ (fun z => g z - H z) z) < ⊤) :
    P - Q ∈ generated w ⊔ pointIdeal x ^ l := by
  by_contra h
  obtain ⟨y,hker,hy,hline⟩ := line_jet hdn hl e (fun i z => congrFun (hw z).symm i) h
  apply thin_tube e hd hdn hl hM hy hker hline hc
  obtain ⟨V,hV,hint⟩ := local_tube hθ hm hi
  obtain ⟨U,hsub,ho,hx⟩ := mem_nhds_iff.mp
    (inter_mem hV (Metric.closedBall_mem_nhds x (half_pos hR)))
  refine ⟨U,ho.mem_nhds hx,?_⟩
  rw [IntegrableOn,Measure.restrict_restrict ho.measurableSet]
  have hme : MeasurableSet {z | ‖(e (z-x)).1‖ ≤ c*‖z-x‖} :=
    (isClosed_le (e.continuous.comp (continuous_id.sub continuous_const)).fst.norm
      (continuous_const.mul (continuous_id.sub continuous_const).norm)).measurableSet
  apply (hint.mono_set (inter_subset_left.trans (hsub.trans inter_subset_left))).congr_fun
    _ (ho.measurableSet.inter hme)
  intro z hz
  have hzr := Metric.mem_closedBall.mp (hsub hz.1).2
  rw [dist_eq_norm] at hzr
  simp only [hcore z hzr hz.2,heq,map_sub]

end Flatness.Local.Division
