import Flatness.ConeWeightBoundary

/-! Equation (8) and the weight supplied to analytic division. On the
cone a small positive power of the generator norm dominates the required
radial damping. Closed and strict tests give that power by interpolation. -/
noncomputable section
open MvPolynomial Real Filter MeasureTheory
open scoped Topology
namespace Flatness.Local
namespace Cone
variable {n d N : ℕ} {x : Point n} {ψ θ : Weight n}

lemma damped_le {r α p c z v : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hc : 0 < c) (hN : 2*p*N ≤ α)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hg : c*r^N ≤ exp v) :
    r ^ α * exp (-2*z) ≤ exp (-2*p*log c) * exp (-2*(z-p*v)) := by
  rcases hr.eq_or_lt with hz|hr
  · rw [← hz,Real.zero_rpow hα.ne',zero_mul]
    positivity
  rw [Real.rpow_def_of_pos hr,← exp_add,← exp_add,exp_le_exp]
  have ht := (log_le_iff_le_exp (mul_pos hc (pow_pos hr N))).mpr hg
  rw [log_mul hc.ne' (pow_pos hr N).ne',log_pow] at ht
  linarith only [mul_le_mul_of_nonpos_right hN (log_nonpos hr.le hr'),
    mul_le_mul_of_nonneg_left ht hp.le]

lemma integral_on_region {w : Fin d → Poly n} {c α : ℝ}
    (hc : 0 < c) (hne : 0 < N) (hα : 0 < α)
    (hθ : LogForm θ) {v : Weight n} (hp : ∀ p : ℝ, 0 < p → p ≤ 1 →
      passes x (fun y => θ y - p*v y))
    (hb : ∀ᶠ y in 𝓝 x, y ∈ region x w c → c*‖y-x‖^N ≤ exp (v y)) :
    IntegrableAtFilter ((region x w c).indicator (fun z => ‖z-x‖^α * density θ z))
      (𝓝 x) volume := by
  have hn : (0:ℝ) < N := by exact_mod_cast hne
  let p := min 1 (α/(2*N))
  have hp0 : 0 < p := lt_min one_pos (by positivity)
  have hN : 2*p*N ≤ α := by
    have h := (le_div_iff₀ (show 0 < 2*(N:ℝ) by positivity)).mp
      (min_le_right (1:ℝ) (α/(2*N)))
    unfold p
    linarith
  let F := (region x w c).indicator (fun z => ‖z-x‖^α * density θ z)
  have hm : Measurable F := by
    unfold F density
    exact (((measurable_id.sub measurable_const).norm.pow_const _).mul
      (measurable_const.mul hθ.measurable).exp).indicator (region_measurable _ _ _)
  let G := density (fun y => θ y - p*v y)
  let C := exp (-2*p*log c)
  have hi : IntegrableAtFilter G (𝓝 x) volume := hp p hp0 (min_le_left _ _)
  have hdom : ∀ᶠ y in 𝓝 x, ‖F y‖ ≤ C * G y := by
    filter_upwards [hb,Metric.ball_mem_nhds x one_pos] with y hy hyr
    have hr : ‖y-x‖ < 1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hyr
    unfold F G density C
    by_cases h : y ∈ region x w c
    · rw [Set.indicator_of_mem h,norm_eq_abs,abs_of_nonneg (by positivity)]
      exact damped_le hα hp0 hc hN (norm_nonneg _) hr.le (hy h)
    · rw [Set.indicator_of_notMem h,norm_zero]
      positivity
  obtain ⟨S,hS,hint⟩ := hi.smul C
  obtain ⟨U,hU,hopen,hx⟩ := mem_nhds_iff.mp (inter_mem hS hdom)
  refine ⟨U,hopen.mem_nhds hx,?_⟩
  exact (hint.mono_set (hU.trans Set.inter_subset_left)).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem hopen.measurableSet (fun _ hy => (hU hy).2))

/-- All analytic input for the cutoff after the generators and the cone
have been selected. -/
theorem weight_of_cone (A : Stage n) (split : TwoWeightSplit n) (tab : BallTables n)
    (hψ : LogForm A.ψ) (hn : 0 < n) (hne : A.ideal ≠ ⊥)
    {w : Fin A.d → Poly n} (hN : 0 < N)
    (h : pointIdeal A.x ^ N ≤ A.ideal ⊔ generated w * pointIdeal A.x ^ (N-1)
       ⊔ pointIdeal A.x ^ (N+1)) : Nonempty (DivisionWeight A w) := by
  obtain ⟨H,hH,hgood,hspan⟩ := finite_generators hne
  let g : H → Poly n := Subtype.val
  have hg : generated g = A.ideal := by
    unfold generated g
    rw [Subtype.range_val]
    exact hspan
  obtain ⟨θ,hθ,hc,hm,hp⟩ := boundary_weight A split tab hψ H hH hgood hspan
  obtain ⟨c,hc',hb⟩ := lower_on_cone hn hN h g hg
  refine ⟨⟨θ,hθ,hc,hm,c,hc',fun α hα => integral_on_region hc' hN hα hθ hp ?_⟩⟩
  filter_upwards [hb] with y hy
  intro hreg
  refine (hy hreg).trans ?_
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  intro i
  exact (norm_le_exp_log _).trans (exp_le_exp.mpr (block_le hH i.property _))

end Cone

theorem Stage.division_weight {n : ℕ} (A : Stage n) (split : TwoWeightSplit n)
    (tab : BallTables n) (hψ : LogForm A.ψ) {E : ℕ} (hE : A.d < E)
    (hen : E ≤ n) (hc : Coordinates A.x A.ideal E) :
    ∃ (w : Fin A.d → Poly n) (u : Fin (E-A.d) → Poly n),
      (∀ i, w i ∈ Cone.linear A.x) ∧ Cone.Attains w ∧
      generated w ≤ pointIdeal A.x ∧ generated u ≤ pointIdeal A.x ∧
      pointIdeal A.x ≤ A.ideal ⊔ generated w ⊔ generated u ⊔ pointIdeal A.x ^ 2 ∧
      Nonempty (Cone.DivisionWeight A w) := by
  have hneq : A.ideal ≠ ⊥ := mt A.bottom_iff.mp (hE.trans_le hen).ne
  obtain ⟨w,u,N,hN,hw,hs,hwm,hum,hfirst,hcone⟩ := hc.cone_forms A.dimension_spec
    A.ideal_le_point hE.le
  exact ⟨w,u,hw,hs,hwm,hum,hfirst,Cone.weight_of_cone A split tab hψ
    (Nat.zero_lt_of_lt (hE.trans_le hen)) hneq hN hcone⟩

end Flatness.Local
