import Flatness.Vanishing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! A smooth angular multiplier times a homogeneous polynomial of degree
at least three extends twice continuously differentiably across the vertex.
Only compactness of the unit sphere and real dilations are needed. -/
noncomputable section
open Metric Filter Set Asymptotics
open scoped Topology ContDiff
namespace Flatness.Local.ConeCut

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F}

structure RadHom (k : ℕ) (f : E → F) : Prop where
  zero : f 0 = 0
  smooth : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z
  scale : ∀ r : ℝ, 0 < r → ∀ z, f (r • z) = r^k • f z

lemma RadHom.bound (h : RadHom k f) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖f z‖ ≤ C * ‖z‖^k := by
  have hcont : ContinuousOn f (sphere (0:E) 1) := by
    intro z hz
    apply (h.smooth z ?_).continuousAt.continuousWithinAt
    rintro rfl
    simp at hz
  obtain ⟨A,hA⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hcont
  refine ⟨|A|+1,by positivity,fun z => ?_⟩
  by_cases hz : z = 0
  · rw [hz,h.zero,norm_zero]
    positivity
  have hn := norm_pos_iff.mpr hz
  have hu : ‖z‖⁻¹ • z ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have he := h.scale ‖z‖ hn (‖z‖⁻¹ • z)
  rw [smul_inv_smul₀ hn.ne'] at he
  rw [he,norm_smul_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hA _ hu).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    (pow_nonneg hn.le _)

lemma RadHom.cont (h : RadHom k f) (hk : 0 < k) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    obtain ⟨C,_,hC⟩ := h.bound
    have hlim : Tendsto (fun z : E => C*‖z‖^k) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow hk.ne'] using!
        (((continuous_const (y := C)).mul (continuous_norm.pow k)) :
          Continuous (fun z : E => C*‖z‖^k)).tendsto 0
    rw [ContinuousAt,h.zero]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hC hlim)
  · exact (h.smooth _ hz).continuousAt

lemma RadHom.deriv_zero (h : RadHom (k+1) f) (hk : 0 < k) :
    HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  obtain ⟨C,_,hC⟩ := h.bound
  have hlim : Tendsto (fun z : E => C*‖z‖^k) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hk.ne'] using!
      (((continuous_const (y := C)).mul (continuous_norm.pow k)) :
        Continuous (fun z : E => C*‖z‖^k)).tendsto 0
  apply HasFDerivAt.of_isLittleO
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with z hz
  simp only [h.zero,sub_zero,zero_apply]
  have hh := hC z
  rw [pow_succ,← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg _))

lemma RadHom.diff (h : RadHom (k+1) f) (hk : 0 < k) : Differentiable ℝ f := by
  intro z
  by_cases hz : z = 0
  · subst z
    exact (h.deriv_zero hk).differentiableAt
  exact (h.smooth _ hz).differentiableAt (by simp)

lemma RadHom.deriv (h : RadHom (k+1) f) (hk : 0 < k) :
    RadHom k (fderiv ℝ f) where
  zero := (h.deriv_zero hk).fderiv
  smooth z hz := (h.smooth _ hz).fderiv_right (by simp)
  scale r hr z := by
    have he : (fun y => f (r • y)) = r^(k+1) • f := funext (h.scale r hr)
    have hh := congrArg (fun v : E → F => fderiv ℝ v z) he
    simp only [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] at hh
    rw [pow_succ',mul_smul] at hh
    exact smul_right_injective _ hr.ne' hh

lemma RadHom.c1 (h : RadHom (k+1) f) (hk : 0 < k) : ContDiff ℝ 1 f :=
  contDiff_one_iff_fderiv.mpr ⟨h.diff hk,(h.deriv hk).cont hk⟩

lemma RadHom.c2 (h : RadHom (k+1) f) (hk : 1 < k) : ContDiff ℝ 2 f := by
  have hderiv := h.deriv (by omega)
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact hderiv.c1 (by omega)
  exact (contDiff_succ_iff_fderiv (n := 1)).mpr ⟨h.diff (by omega),by simp,hc⟩

end Flatness.Local.ConeCut
