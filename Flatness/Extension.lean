import Flatness.Mode
import Flatness.Isolated

/-! The remaining extension estimate depends only on the dimension and
logarithmic weights. Neither a lattice nor a convex body enters its type.
The linear change in the logarithm caused by clearing the exponents is
cancelled by changing the translation in this estimate. -/
noncomputable section
open MeasureTheory Real Set
open scoped Pointwise
namespace Flatness.Local
variable {n : ℕ} {K : Set (V n)}

/-- Isolated singularity extension with a logarithmic growth bound. The
box support function just bounds log⁺ of the radii, so one ε is lost.
The other ε comes from the perturbation of the original weight. -/
def ExtensionEstimate (n : ℕ) : Prop :=
  ∀ {x : Point n} {ψ : Weight n}, OnTorus x → LogForm ψ → IsolatedFailure x ψ →
    ∀ U : V n → ℝ, UpperLog ψ U →
    ∀ (b : V n) (ε : ℝ), 0 < ε → ε ≤ 1 → ∃ H : TorusFamily n,
      (∫⁻ y, ENNReal.ofReal (exp (-2 * (U y + pairing b y + ε * boxValue y)) *
        energy (H.F (complexVec y))) ∂volume) < ⊤

lemma gap_enlarged (hk : IsCompact K) (h0 : 0 ∈ K) (b y : V n) (s t ε : ℝ) :
    gap 0 (enlarged K b s t ε) y ≤
      -(pairing b y + (t*s)*supportValue K y + (2*ε)*boxValue y) := by
  have hc : IsCompact (enlarged K b s t ε) :=
    (isCompact_singleton.add (hk.smul _)).add (isCompact_Icc.smul _)
  let f := fun x : V n => ∑ i, ((0:V n) i - x i)*y i
  have hf : Continuous f := continuous_finsetSum _ fun _ _ =>
    (continuous_const.sub (continuous_apply _)).mul continuous_const
  obtain ⟨u,hu,hmax⟩ := support_at hk ⟨0,h0⟩ y
  obtain ⟨v,hv,hbox⟩ := support_at (K := Icc (0:V n) 1) isCompact_Icc
    ⟨0,le_rfl,zero_le_one⟩ y
  let w := b + (t*s) • u + (2*ε) • v
  have hw : w ∈ enlarged K b s t ε := mem_add.mpr
    ⟨_,mem_add.mpr ⟨b,rfl,_,mem_smul_set.mpr ⟨u,hu,rfl⟩,rfl⟩,_,
      mem_smul_set.mpr ⟨v,hv,rfl⟩,rfl⟩
  refine (csInf_le (hc.image hf).bddBelow ⟨w,hw,rfl⟩).trans_eq ?_
  have he : f w = -pairing w y := by simp [f,pairing,Finset.sum_neg_distrib]
  rw [he]
  unfold w boxValue
  rw [pairing_add,pairing_add,pairing_smul,pairing_smul,hmax,hbox]

theorem ExtensionEstimate.torus (ext : ExtensionEstimate n)
    (hk : IsCompact K) (h0 : 0 ∈ K) : TorusEstimate K := by
  intro ψ s hist x hx hc hf b ε he he'
  obtain ⟨t,ht,hi⟩ := hf.isolate hc hist.measurable he
  have hform := (hist.form.scale ht.1.le).add ((LogForm.radius x).scale he.le)
  obtain ⟨a,ha⟩ := hist.envelope hk
  obtain ⟨H,hH⟩ := ext hx hform hi _ (ha.perturb x ht.1.le he.le) (b + (-t) • a) ε he he'
  refine ⟨t,H,⟨ht.1.le,ht.2.le⟩,lt_of_le_of_lt ?_ hH⟩
  unfold angularIntegral
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ energy (H.F (complexVec y)) := integral_nonneg (fun _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ hn
  rw [exp_le_exp,pairing_add,pairing_smul]
  linarith only [gap_enlarged hk h0 b y s t ε]

end Flatness.Local
