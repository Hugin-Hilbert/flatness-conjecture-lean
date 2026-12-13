import Flatness.Mode

/-! Holomorphic functions on the complex torus give angular slices.
The Cauchy integral recovers a slice-valued holomorphic function because
evaluation on the compact torus commutes with the integral. -/
noncomputable section
open Real Metric UnitAddTorus
open scoped Topology NNReal
namespace Flatness.Local
variable {n : ℕ}

/-- Holomorphy in the supremum norm follows from continuity into the
function space and holomorphy of each evaluation. -/
theorem differentiable_continuousMap_of_eval {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : ℂ → C(T, ℂ)} (hc : Continuous f)
    (hd : ∀ t, Differentiable ℂ (fun z => f z t)) : Differentiable ℂ f := by
  intro c
  let R : ℝ≥0 := 1
  have hr : 0 < R := one_pos
  have h := hasFPowerSeriesOn_cauchy_integral (c := c)
    (hc.continuousOn.circleIntegrable R.2) hr
  refine h.analyticAt.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds c (show 0 < (R:ℝ) from one_pos)] with w hw
  have hne : ∀ z ∈ sphere c R, z - w ≠ 0 := by
    intro z hz
    apply sub_ne_zero.mpr
    rintro rfl
    exact (mem_ball.mp hw).ne (mem_sphere.mp hz)
  have hi : CircleIntegrable (fun z => (z-w)⁻¹ • f z) c R :=
    (((continuous_id'.sub continuous_const).continuousOn.inv₀ hne).smul
      hc.continuousOn).circleIntegrable R.2
  refine ContinuousMap.ext fun t => ?_
  let L : C(T, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ t
  have he : L (∮ z in C(c, (R:ℝ)), (z-w)⁻¹ • f z) =
      ∮ z in C(c, (R:ℝ)), (z-w)⁻¹ • (f z t) := by
    rw [circleIntegral, ← L.intervalIntegral_comp_comm hi.out, circleIntegral]
    simp only [map_smul, L, ContinuousMap.evalCLM_apply]
  rw [ContinuousMap.smul_apply,← ContinuousMap.evalCLM_apply ℂ t (∮ z in C(c, (R:ℝ)), (z-w)⁻¹ • f z)]
  rw [show ContinuousMap.evalCLM ℂ t = L from rfl, he]
  exact ((hd t).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw).symm

def slicePoint (z : Point n) (t : UnitAddTorus (Fin n)) : Point n :=
  fun i => Complex.exp (z i) * (AddCircle.toCircle (t i) : ℂ)

lemma slicePoint_onTorus (z : Point n) (t : UnitAddTorus (Fin n)) : OnTorus (slicePoint z t) :=
  fun i => mul_ne_zero (Complex.exp_ne_zero (z i)) (Circle.coe_ne_zero _)

lemma continuous_slicePoint : Continuous (fun p : Point n × UnitAddTorus (Fin n) =>
    slicePoint p.1 p.2) := by
  refine continuous_pi fun i => ?_
  exact ((continuous_apply i).comp continuous_fst).cexp.mul
    (AddCircle.continuous_toCircle.comp ((continuous_apply i).comp continuous_snd)).subtype_val

lemma slicePoint_translate (r : ℝ) (y : V n) (t : UnitAddTorus (Fin n)) :
    slicePoint (((r : ℂ) * Complex.I) • complexVec y) t = slicePoint 0 (t + angle r y) := by
  ext i
  simp only [slicePoint,complexVec,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Complex.exp_zero,one_mul,
    Pi.add_apply,AddCircle.toCircle_add,Circle.coe_mul,angle,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

lemma slicePoint_surj {x : Point n} (hx : OnTorus x) :
    ∃ y : V n, ∃ t : UnitAddTorus (Fin n), slicePoint (complexVec y) t = x := by
  refine ⟨fun i => Real.log ‖x i‖, angle 1 (fun i => Complex.arg (x i)), ?_⟩
  ext i
  simp only [slicePoint,complexVec,angle,one_mul,AddCircle.toCircle_apply_mk,Circle.coe_exp,
    ← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr (hx i))]
  rw [div_one, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  exact Complex.norm_mul_exp_arg_mul_I _

/-- Angular slicing only uses holomorphy where all coordinates are nonzero. -/
theorem complex_slices {H : Point n → ℂ}
    (hol : ∀ x, OnTorus x → DifferentiableAt ℂ H x)
    {x : Point n} (hx : OnTorus x) (hne : H x ≠ 0) :
    ∃ S : TorusFamily n, ∀ z : Point n, ∀ t : UnitAddTorus (Fin n),
      S.F z t = H (slicePoint z t) := by
  have hc : Continuous (fun p : Point n × UnitAddTorus (Fin n) => H (slicePoint p.1 p.2)) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact ContinuousAt.comp (f := fun p : Point n × UnitAddTorus (Fin n) => slicePoint p.1 p.2)
      (hol _ (slicePoint_onTorus p.1 p.2)).continuousAt continuous_slicePoint.continuousAt
  let F : Point n → Angular n := fun z =>
    ⟨fun t => H (slicePoint z t), hc.comp (continuous_const.prodMk continuous_id)⟩
  have hf : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F hc
  have hd (y : V n) : Differentiable ℂ fun w : ℂ => F (w • complexVec y) := by
    refine differentiable_continuousMap_of_eval
      (hf.comp (continuous_id.smul continuous_const)) fun t w => ?_
    have hv : DifferentiableAt ℂ (fun u : ℂ => slicePoint (u • complexVec y) t) w := by
      refine differentiableAt_pi.mpr fun i => ?_
      exact (differentiableAt_id.mul_const (complexVec y i)).cexp.mul_const _
    exact DifferentiableAt.comp w (f := fun u : ℂ => slicePoint (u • complexVec y) t)
      (hol _ (slicePoint_onTorus _ _)) hv
  have ht (r : ℝ) (y : V n) (t : UnitAddTorus (Fin n)) :
      F (((r:ℂ)*Complex.I) • complexVec y) t = F 0 (t + angle r y) :=
    congrArg H (slicePoint_translate r y t)
  obtain ⟨y,t,hy⟩ := slicePoint_surj hx
  have hn : F (complexVec y) ≠ 0 := by
    intro h
    have hz : H (slicePoint (complexVec y) t) = 0 := ContinuousMap.congr_fun h t
    exact hne (hy ▸ hz)
  exact ⟨⟨F,hd,ht,y,hn⟩,fun _ _ => rfl⟩

/-- In real logarithmic coordinates the exponentials give the radii. -/
theorem entire_slices {H : Point n → ℂ}
    (hol : ∀ x, OnTorus x → DifferentiableAt ℂ H x)
    {x : Point n} (hx : OnTorus x) (hne : H x ≠ 0) :
    ∃ S : TorusFamily n, ∀ y : V n, ∀ t : UnitAddTorus (Fin n),
      S.F (complexVec y) t = H (fun i => Complex.exp (y i : ℂ) * (AddCircle.toCircle (t i) : ℂ)) := by
  obtain ⟨S,hS⟩ := complex_slices hol hx hne
  exact ⟨S,fun y => hS (complexVec y)⟩

end Flatness.Local
