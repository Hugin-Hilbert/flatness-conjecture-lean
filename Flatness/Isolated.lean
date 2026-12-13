import Flatness.Envelope
import Flatness.Tables
import Flatness.Failure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Perturb the terminal weight to obtain an isolated failure of integrability.
Compute the radial growth loss using the support function of the unit cube. -/
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology Pointwise
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {ψ : Weight n} {s : ℝ}

def boxValue (y : V n) := supportValue (Icc (0:V n) 1) y

lemma box_nonneg (y : V n) : 0 ≤ boxValue y := by
  have h : (0:V n) ∈ Icc (0:V n) 1 := ⟨le_rfl,zero_le_one⟩
  simpa [boxValue,pairing] using pair_le_support isCompact_Icc h y

lemma le_box (y : V n) (i : Fin n) : y i ≤ boxValue y := by
  have h : (Pi.single i 1 : V n) ∈ Icc (0:V n) 1 := by
    constructor <;> intro j <;> by_cases he : j = i <;> simp [he]
  simpa [boxValue,pairing,Pi.single_apply] using pair_le_support isCompact_Icc h y

lemma radial_upper (x : Point n) : UpperLog (radial x) boxValue := by
  refine ⟨log (1+‖x‖),Eventually.of_forall fun z hz => ?_⟩
  have h1 := one_le_exp (box_nonneg (logModuli z))
  have hn : ‖z‖ ≤ exp (boxValue (logModuli z)) := by
    refine (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun i => ?_
    exact (log_le_iff_le_exp (norm_pos_iff.mpr (hz i))).mp (le_box (logModuli z) i)
  by_cases he : z = x
  · subst z
    rw [radial,sub_self,norm_zero,log_zero]
    exact add_nonneg (log_nonneg (by simp)) (box_nonneg _)
  have h : ‖z-x‖ ≤ (1+‖x‖) * exp (boxValue (logModuli z)) := by
    rw [add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add hn (le_mul_of_one_le_right (norm_nonneg _) h1))
  have ht := log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr he)) h
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at ht
  exact ht

lemma UpperLog.perturb {U : V n → ℝ} (h : UpperLog ψ U) (x : Point n)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) :
    UpperLog (fun z => t*ψ z + ε*radial x z) (fun y => t*U y + ε*boxValue y) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := radial_upper x
  refine ⟨t*C + ε*D,?_⟩
  filter_upwards [hC,hD] with z hz hw
  intro htorus
  linarith only [mul_le_mul_of_nonneg_left (hz htorus) ht,
    mul_le_mul_of_nonneg_left (hw htorus) hε]

def IsolatedFailure (x : Point n) (ψ : Weight n) : Prop :=
  ¬ passes x ψ ∧ ∀ᶠ y in 𝓝 x, y ≠ x → passes y ψ

theorem Failure.isolate (h : Failure x ψ) (hc : ClosedTest x ψ)
    (hm : Measurable ψ) {ε : ℝ} (he : 0 < ε) :
    ∃ t ∈ Ioo (0:ℝ) 1, IsolatedFailure x (fun z => t*ψ z + ε*radial x z) := by
  obtain ⟨θ,hθ,hθ',hn⟩ := h ε he 1 one_pos
  let t := 1-θ
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hθ',sub_lt_self _ hθ⟩
  refine ⟨t,ht,hn,?_⟩
  obtain ⟨U,hU,hi⟩ := (closedTest_iff hm).mp hc t ht.1 ht.2
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)] with y hy
  intro hyx
  have hn' := inter_mem (mem_interior_iff_mem_nhds.mp hy)
    (show {z | z ≠ x} ∈ 𝓝 y from isClosed_singleton.isOpen_compl.mem_nhds hyx)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn'
  refine ⟨Metric.closedBall y r,Metric.closedBall_mem_nhds y hr,?_⟩
  have hu := hi.mono_set (hsub.trans inter_subset_left)
  let g (z : Point n) := exp (-2*ε*radial x z)
  have hg : ContinuousOn g (Metric.closedBall y r) := by
    intro z hz
    have hne : z ≠ x := (hsub hz).2
    apply ContinuousAt.continuousWithinAt
    unfold g radial
    exact (continuousAt_const.mul
      (((continuousAt_id.sub continuousAt_const).norm).log
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))).rexp
  have heq : density (fun z => t*ψ z + ε*radial x z) =
      fun z => exp (-2*t*ψ z) * g z := by
    ext z
    unfold density g
    rw [← exp_add]
    congr 1
    ring
  rw [heq]
  exact hu.mul_continuousOn hg (isCompact_closedBall _ _)

end Flatness.Local
