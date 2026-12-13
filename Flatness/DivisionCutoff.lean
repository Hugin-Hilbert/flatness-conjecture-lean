import Flatness.DivisionCutoffFactors

/-! The scalar cutoff used in division. The inner and outer radii and
angular thresholds are measured in the original norm on each product. -/
noncomputable section
open Metric Set MvPolynomial
open scoped ContDiff
namespace Flatness.Local
open ConeCut
variable {n d : ℕ}

/-- The localized polynomial on a narrow cone is globally C² and smooth
off the vertex. Its first derivative vanishes to order at least 2d. -/
theorem division_cutoff (hd : 0 < d) (_hdn : d < n)
    (x : Point n) (e : Point n ≃L[ℂ] (Point d × Point (n-d)))
    {P : Poly n} (hP : P ∈ pointIdeal x ^ (2*d+1))
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ g : Point n → ℂ, ContDiff ℝ 2 g ∧ (∀ z, z ≠ x → ContDiffAt ℝ ∞ g z) ∧
      (∀ z ∈ tsupport g, ‖z-x‖ ≤ R ∧ ‖(e (z-x)).1‖ ≤ 2*c*‖z-x‖) ∧
      (∀ z, ‖z-x‖ ≤ R/2 → ‖(e (z-x)).1‖ ≤ c*‖z-x‖ → g z = eval z P) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z, ‖fderiv ℝ g z‖ ≤ C*‖z-x‖^(2*d)) := by
  let L := ((ContinuousLinearMap.fst ℂ (Point d) (Point (n-d))).comp
    e.toContinuousLinearMap).restrictScalars ℝ
  obtain ⟨f,hf⟩ := angular_exists L hc
  let b : ContDiffBump (0 : Point n) :=
    ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  let p := fun y : Point n => (f y : ℂ) * eval (x+y) P
  let G := fun y : Point n => (b y : ℂ) * p y
  let g := fun z : Point n => G (z-x)
  have hbd : ContDiff ℝ ∞ (fun y => (b y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hctrl : Controlled (2*d) R G :=
    (poly_cut hf x (by omega) hP).smooth_mul hbd
  have hsupport : tsupport g ⊆ {z | ‖z-x‖ ≤ R ∧ ‖L (z-x)‖ ≤ 2*c*‖z-x‖} := by
    apply closure_minimal
    · intro z hz
      change (b (z-x) : ℂ) * ((f (z-x) : ℂ) * eval (x + (z-x)) P) ≠ 0 at hz
      constructor
      · by_contra! h
        have hzero := b.zero_of_le_dist (x := z-x) (by simpa [b,dist_zero_right] using h.le)
        simp [hzero] at hz
      · by_contra! h
        simp [hf.outer _ h.le] at hz
    · exact (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).inter
        (isClosed_le (L.continuous.comp (continuous_id.sub continuous_const)).norm
          (continuous_const.mul (continuous_id.sub continuous_const).norm))
  refine ⟨g,hctrl.1.comp (contDiff_id.sub contDiff_const),?_,fun _ hz => hsupport hz,?_,?_⟩
  · intro z hz
    have hp : ContDiffAt ℝ ∞ p (z-x) :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hf.smooth _ (sub_ne_zero.mpr hz))).mul
        ((smooth_eval P).contDiffAt.comp _ (contDiffAt_const.add contDiffAt_id))
    exact (hbd.contDiffAt.mul hp).comp z (contDiffAt_id.sub contDiffAt_const)
  · intro z hz he
    by_cases hz' : z = x
    · subst z
      obtain ⟨A,_,ha⟩ := order_pow x (2*d+1) hP
      have hzero := ha.self_of_nhds
      simp only [sub_self,norm_zero,pow_succ,mul_zero,norm_le_zero_iff] at hzero
      simp [g,G,p,hzero]
    have hb : b (z-x) = 1 :=
      b.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact hz)
    have hf1 := hf.inner (z-x) (sub_ne_zero.mpr hz') he
    simp [g,G,p,hb,hf1]
  · obtain ⟨C,hC,hbound⟩ := hctrl.2
    refine ⟨C,hC,fun z => ?_⟩
    by_cases hz : z ∈ tsupport g
    · rw [show g = fun z => G (z-x) from rfl,fderiv_comp_sub]
      exact (hbound _ (hsupport hz).1).2
    rw [fderiv_of_notMem_tsupport ℝ hz,norm_zero]
    positivity

end Flatness.Local
