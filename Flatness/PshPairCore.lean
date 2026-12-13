import Flatness.Isolated
import Flatness.Move
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! Multiplying a density by a continuous nonzero factor near a point of
the torus preserves local integrability and its failure. -/
noncomputable section
open MeasureTheory Filter Real MvPolynomial
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {ψ : Weight n} {x : Point n}

lemma LogForm.sum {ι : Type} (g : ι → Weight n) (s : Finset ι) (hg : ∀ i, LogForm (g i)) :
    LogForm (fun z => ∑ i ∈ s, g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact LogForm.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i).add ih

lemma LogForm.pairing (a : V n) (ha : 0 ≤ a) : LogForm (fun z => pairing a (logModuli z)) := by
  have h (i : Fin n) : LogForm (fun z => a i * Real.log ‖z i‖) := by
    simpa only [L,eval_X] using (LogForm.log (X i)).scale (ha i)
  exact LogForm.sum _ Finset.univ h

lemma passes_add_pairing (hx : OnTorus x) (hψ : passes x ψ) (a : V n) :
    passes x (fun z => ψ z + pairing a (logModuli z)) := by
  obtain ⟨W,hW,hi⟩ := hψ
  obtain ⟨r,hr,hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hW hx.nearby)
  refine ⟨Metric.closedBall x r,Metric.closedBall_mem_nhds x hr,?_⟩
  have hbin := hi.mono_set (hsub.trans Set.inter_subset_left)
  let g : Weight n := fun z => exp (-2 * pairing a (logModuli z))
  have hg : ContinuousOn g (Metric.closedBall x r) := by
    unfold g pairing logModuli
    apply ContinuousOn.rexp
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (((continuous_apply i).continuousOn.norm).log ?_))
    intro z hz
    have htor : OnTorus z := (hsub hz).2
    exact norm_ne_zero_iff.mpr (htor i)
  have he : density (fun z => ψ z + pairing a (logModuli z)) =
      fun z => density ψ z * g z := by
    ext z
    unfold density g
    rw [mul_add,exp_add]
  rw [he]
  exact hbin.mul_continuousOn hg (isCompact_closedBall _ _)

lemma IsolatedFailure.add_pairing (hx : OnTorus x) (h : IsolatedFailure x ψ) (a : V n) :
    IsolatedFailure x (fun z => ψ z + pairing a (logModuli z)) := by
  constructor
  · intro hp
    have hh := passes_add_pairing hx hp (-a)
    apply h.1
    convert hh using 1
    ext y
    simp [pairing,Finset.sum_neg_distrib]
  · filter_upwards [hx.nearby,h.2] with y hy hv
    exact fun hne => passes_add_pairing hy (hv hne) a

lemma psh_integral_iff {φ : Point n → EReal} (hm : Measurable ψ)
    (hφ : ∀ᵐ z ∂volume, φ z = ((2 * ψ z : ℝ) : EReal)) :
    passes x ψ ↔ ∃ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ z)) < ⊤ := by
  have he : ∀ᵐ z ∂volume, EReal.exp (-φ z) = ENNReal.ofReal (density ψ z) := by
    filter_upwards [hφ] with z hz
    rw [hz,← EReal.coe_neg,EReal.exp_coe,density,neg_mul]
  have hmeas : Measurable (density ψ) := (measurable_const.mul hm).exp
  constructor
  · rintro ⟨V,hV,hg⟩
    refine ⟨V,hV,?_⟩
    rw [lintegral_congr_ae (ae_restrict_of_ae he)]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
      (exp_pos (-2*ψ z)).le)).mp hg.hasFiniteIntegral
  · rintro ⟨V,hV,hg⟩
    rw [lintegral_congr_ae (ae_restrict_of_ae he)] at hg
    exact ⟨V,hV,hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun z => (exp_pos (-2*ψ z)).le)).mpr hg⟩

end Flatness.Local
