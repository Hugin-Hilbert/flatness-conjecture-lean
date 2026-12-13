import Flatness.SliceInput

/-! The one-power loss in the weighted solution and the pole along t=1
together cost two powers of the radial denominator. -/
noncomputable section
open MeasureTheory Real Set Filter Metric CConvexGromov
open scoped Topology
namespace Flatness.Local.SliceChart
variable {n N : ℕ} {a : ℝ} {ψ u v : Weight n} {U : Set (Point n)}

local instance : (volume : Measure (Point n × ℂ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Point n)) (volume : Measure ℂ)

def chartLoss (n : ℕ) (M : ℝ) := 1 + ‖(pack n).toContinuousLinearMap‖^2 * (M^2+1)

lemma chartLoss_pos (n : ℕ) (M : ℝ) : 0 < chartLoss n M := by
  unfold chartLoss
  positivity

lemma chart_bound (p : Point n × ℂ) {M : ℝ} (hp : ‖p.1‖ < M) :
    1 + ‖pack n p‖^2 ≤ chartLoss n M * (1+‖p.2‖^2) := by
  have h1 : ‖p‖^2 ≤ (M^2+1)*(1+‖p.2‖^2) := by
    rw [Prod.norm_def]
    rcases le_total ‖p.1‖ ‖p.2‖ with he|he
    · rw [max_eq_right he]
      nlinarith [sq_nonneg (M*‖p.2‖)]
    · rw [max_eq_left he]
      nlinarith [sq_nonneg (M*‖p.2‖),pow_le_pow_left₀ (norm_nonneg _) hp.le 2]
  let A := (pack n).toContinuousLinearMap
  have h2 : ‖pack n p‖ ^ 2 ≤ (‖A‖*‖p‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm p) _
  rw [mul_pow] at h2
  change 1 + ‖pack n p‖ ^ 2 ≤ (1 + ‖A‖^2 * (M^2+1)) * _
  linarith only [h2,sq_nonneg ‖p.2‖,mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖A‖)]

lemma pole_bound (t : ℂ) :
    exp (2*log ‖t-1‖) ≤ 2*(1+‖t‖^2) := by
  by_cases hz : t-1 = 0
  · rw [hz,norm_zero,log_zero,mul_zero,exp_zero]
    nlinarith
  rw [two_mul,exp_add,exp_log (norm_pos_iff.mpr hz),← sq]
  have h := norm_sub_le t 1
  rw [norm_one] at h
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖t‖-1)]

def radialFactor (N : ℕ) (a : ℝ) (ψ u v : Weight n) (p : Point n × ℂ) :=
  exp (-2*baseLog N a ψ u v p - 2*log (1+‖p.2‖^2))

lemma radial_bounded (p : Point n × ℂ) :
    radialFactor N a ψ u v p ≤ exp (-2*baseLog N a ψ u v p) := by
  rw [radialFactor, exp_le_exp]
  exact sub_le_self _ (mul_nonneg (by norm_num)
    (log_nonneg (le_add_of_nonneg_right (sq_nonneg _))))

lemma radial_corrected (p : Point n × ℂ) {M : ℝ} (hp : ‖p.1‖ < M) :
    radialFactor N a ψ u v p ≤ 2 * chartLoss n M *
      ((1+‖pack n p‖^2)^(-1:ℝ) * exp (-singularLog N a ψ u v p)) := by
  have he : radialFactor N a ψ u v p =
      (exp (-singularLog N a ψ u v p) * exp (2*log ‖p.2-1‖)) / (1+‖p.2‖^2)^2 := by
    unfold radialFactor singularLog
    rw [← exp_add,show -(2*baseLog N a ψ u v p + 2*log ‖p.2-1‖) + 2*log ‖p.2-1‖ =
      -2*baseLog N a ψ u v p by ring,exp_sub,two_mul,exp_add,exp_log (by positivity),sq (1+‖p.2‖^2)]
  rw [he,rpow_neg_one]
  have hh := mul_le_mul (pole_bound p.2) (chart_bound p hp)
    (show 0 ≤ 1 + ‖pack n p‖^2 by positivity) (by positivity)
  field_simp
  linarith only [hh]

def solIntegrand (φ : Cn (n+1) → EReal) (H : Cn (n+1) → ℂ) (p : Point n × ℂ) :=
  ENNReal.ofReal (‖H (pack n p) - cutoff (pack n p)‖ ^ 2 *
    (1 + ‖pack n p‖^2)^(-1:ℝ)) * EReal.exp (-φ (pack n p))

lemma norm_quotient_sq {s t w : ℂ} (ht : 1/2 < ‖t‖) :
    ‖s / t‖^2 ≤ 8 * ‖w‖^2 + 8 * ‖s-w‖^2 := by
  have h1 : ‖s‖ / ‖t‖ ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ (by linarith : 0 < ‖t‖)]
    nlinarith [norm_nonneg s]
  have h2 : ‖s‖ ≤ ‖s-w‖ + ‖w‖ := by simpa using norm_add_le (s-w) w
  rw [norm_div]
  have h3 : ‖s‖ / ‖t‖ ≤ 2*(‖s-w‖ + ‖w‖) := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity) h3 2,sq_nonneg (‖w‖-‖s-w‖)]


lemma cutoff_bound (ha : 0 ≤ a) (p : Point n × ℂ) :
    ENNReal.ofReal (8 * ‖cutoff (pack n p)‖^2 * radialFactor N a ψ u v p) ≤
      ENNReal.ofReal (8 * shiftLoss N) * bound a ψ u v p := by
  rw [cutoff,pack_zero]
  by_cases h : p.2 ∈ supportDisc
  · rw [bound,indicator_of_mem h,mul_one,← ENNReal.ofReal_mul (by unfold shiftLoss; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (bumpC_le p.2) 2
    rw [one_pow] at h1
    have h2 := (radial_bounded (ψ := ψ) (u := u) (v := v) (N := N) (a := a) p).trans
      (base_bound ha p h)
    calc
      _ ≤ 8 * radialFactor N a ψ u v p :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) h1) (exp_pos _).le
      _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  · simp [bumpC_zero h]

lemma solution_bound {φ : Cn (n+1) → EReal} (p : Point n × ℂ)
    (hp : φ (pack n p) = (singularLog N a ψ u v p : EReal))
    (H : Cn (n+1) → ℂ) {M : ℝ} (hm : ‖p.1‖ < M) :
    ENNReal.ofReal (8 * ‖H (pack n p) - cutoff (pack n p)‖^2 * radialFactor N a ψ u v p) ≤
      ENNReal.ofReal (16 * chartLoss n M) * solIntegrand φ H p := by
  have hc := chartLoss_pos n M
  rw [solIntegrand,hp,← EReal.coe_neg,EReal.exp_coe,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (radial_corrected p hm) (by positivity)).trans_eq ?_
  ring

def normalize (H : Cn (n+1) → ℂ) (z : Point n) (t : ℂ) :=
  H (pack n (z,t)) / H (pack n (z,1))

lemma numerator_bound {φ : Cn (n+1) → EReal} (p : Point n × ℂ)
    (hp : φ (pack n p) = (singularLog N a ψ u v p : EReal))
    (ha : 0 ≤ a) (H : Cn (n+1) → ℂ) {M : ℝ} (hm : ‖p.1‖ < M)
    (ht : 1/2 < ‖H (pack n (p.1,1))‖) :
    sliceIntegrand N a ψ u v (normalize H) p ≤
      ENNReal.ofReal (8 * shiftLoss N) * bound a ψ u v p +
      ENNReal.ofReal (16 * chartLoss n M) * solIntegrand φ H p := by
  apply le_trans _ (add_le_add (cutoff_bound ha p) (solution_bound p hp H hm))
  rw [← ENNReal.ofReal_add (by unfold radialFactor; positivity)
    (by unfold radialFactor; positivity),← add_mul]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (norm_quotient_sq ht) (exp_pos _).le


theorem normalized_area {φ : Cn (n+1) → EReal} (hφ : Represents φ N a ψ u v)
    (ha : 0 ≤ a) (hψ : LogForm ψ) (hu : LogForm u) (hv : LogForm v)
    {H : Cn (n+1) → ℂ} {M : ℝ} (hm : U ⊆ ball 0 M)
    (hi : IntegrableOn (plain a ψ u v) U)
    (hh : (∫⁻ z in sliceCylinder U, ENNReal.ofReal
      (‖H z - cutoff z‖ ^ 2 * (1+‖z‖^2)^(-1:ℝ)) * EReal.exp (-φ z)) < ⊤)
    {V : Set (Point n)} (ho : IsOpen V) (hsub : V ⊆ U)
    (ht : ∀ z ∈ V, 1/2 < ‖H (pack n (z,1))‖) :
    (∫⁻ p in V ×ˢ univ, sliceIntegrand N a ψ u v (normalize H) p) < ⊤ := by
  have hS : (∫⁻ p in U ×ˢ univ, solIntegrand φ H p) < ⊤ := by
    have h' := finite_preimage (pack n) hh
    rwa [cylinder_preimage] at h'
  have hSf : (∫⁻ p in U ×ˢ univ, ENNReal.ofReal (16*chartLoss n M) * solIntegrand φ H p) < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS
  have hfi := ENNReal.add_lt_top.mpr ⟨bound_mul_finite hi (8*shiftLoss N),hSf⟩
  have hf : Measurable (fun p => ENNReal.ofReal (8*shiftLoss N) * bound a ψ u v p) :=
    (measurable_bound hψ hu hv).const_mul _
  rw [← lintegral_add_left hf] at hfi
  refine lt_of_le_of_lt ?_ ((lintegral_mono_set
    (Set.prod_mono hsub (Set.Subset.refl (univ : Set ℂ)))).trans_lt hfi)
  apply setLIntegral_mono_ae' (ho.measurableSet.prod MeasurableSet.univ)
  filter_upwards [hφ] with p hp
  intro hz
  exact numerator_bound p hp ha H (by simpa [mem_ball,dist_zero_right] using hm (hsub hz.1))
    (ht _ hz.1)


/-- Normalize the interpolating function on a smaller open set where
the denominator stays away from zero. -/
theorem normalized_extension {φ : Cn (n+1) → EReal} (hφ : Represents φ N a ψ u v)
    (ha : 0 ≤ a) (hψ : LogForm ψ) (hu : LogForm u) (hv : LogForm v)
    (ho : IsOpen U) {x : Point n} (hx : x ∈ U)
    {H : Cn (n+1) → ℂ} {M : ℝ} (hm : U ⊆ ball 0 M)
    (hi : IntegrableOn (plain a ψ u v) U)
    (hol : DifferentiableOn ℂ H (sliceCylinder U)) (h1 : H (pack n (x,1)) = 1)
    (hh : (∫⁻ z in sliceCylinder U, ENNReal.ofReal
      (‖H z - cutoff z‖ ^ 2 * (1+‖z‖^2)^(-1:ℝ)) * EReal.exp (-φ z)) < ⊤) :
    ∃ (V : Set (Point n)) (F : Point n → ℂ → ℂ), IsOpen V ∧ x ∈ V ∧
      ContinuousOn (Function.uncurry F) (V ×ˢ univ) ∧
      (∀ z ∈ V, Differentiable ℂ (F z) ∧ F z 1 = 1) ∧
      (∫⁻ p in V ×ˢ univ, sliceIntegrand N a ψ u v F p) < ⊤ := by
  have hc : ContinuousOn (fun p : Point n × ℂ => H (pack n p)) (U ×ˢ univ) :=
    hol.continuousOn.comp (pack n).continuous.continuousOn fun p hp => cylinder_mem.mpr hp.1
  have hd : ContinuousOn (fun z : Point n => H (pack n (z,1))) U :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hz => ⟨hz,mem_univ _⟩
  let V := interior {z | z ∈ U ∧ 1/2 < ‖H (pack n (z,1))‖}
  have hsub : V ⊆ U := fun _ hz => (interior_subset hz).1
  have ht (z) (hz : z ∈ V) : 1/2 < ‖H (pack n (z,1))‖ := (interior_subset hz).2
  have hn (z) (hz : z ∈ V) : H (pack n (z,1)) ≠ 0 :=
    norm_pos_iff.mp (lt_trans (by norm_num) (ht z hz))
  refine ⟨V,normalize H,isOpen_interior,?_,?_,?_,
    normalized_area hφ ha hψ hu hv hm hi hh isOpen_interior hsub ht⟩
  · apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (ho.mem_nhds hx) ((hd.continuousAt (ho.mem_nhds hx)).norm
      (lt_mem_nhds (by simp [h1]; norm_num)))
  · exact (hc.mono (Set.prod_mono hsub (Set.Subset.refl univ))).div
      (hd.comp continuous_fst.continuousOn (fun p hp => hsub hp.1))
      (fun p hp => hn p.1 hp.1)
  · intro z hz
    refine ⟨?_,div_self (hn z hz)⟩
    intro t
    have hd' : DifferentiableAt ℂ H (pack n (z,t)) :=
      hol.differentiableAt ((cylinder_open ho).mem_nhds (cylinder_mem.mpr (hsub hz)))
    have he : DifferentiableAt ℂ (fun y => pack n (z,y)) t :=
      (pack n).differentiableAt.comp t (differentiableAt_const _ |>.prodMk differentiableAt_id)
    exact (hd'.comp t he).div_const _

end Flatness.Local.SliceChart
