import Flatness.PshApprox

/-! Polynomial tuples and the two norms appearing in logarithmic tests. -/
noncomputable section
open Filter Real MvPolynomial MeasureTheory
namespace Flatness.Local
variable {n d : ℕ}

lemma PshRep.block (S : Finset (Poly n)) (hs : S.Nonempty) :
    PshRep (block S hs) := by
  classical
  unfold Flatness.Local.block
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · subst s
      exact log_polynomial _
    rw [Finset.sup'_insert hne]
    exact (log_polynomial a).max (ih hne)

def linearAtom (A : Point n →ₗ[ℂ] Point d) (x : Point n) (i : Fin d) : Poly n :=
  ∑ j : Fin n, (X j - C (x j)) * C (A (Pi.single j 1) i)

lemma eval_linearAtom (A : Point n →ₗ[ℂ] Point d) (x y : Point n) (i : Fin d) :
    eval y (linearAtom A x i) = A (y - x) i := by
  have he : (y-x) = ∑ j : Fin n, (y j - x j) • (Pi.single j 1 : Point n) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
  rw [he,map_sum]
  simp [linearAtom, Finset.sum_apply]

lemma ne_linearAtom (A : Point n →ₗ[ℂ] Point d) (hA : Function.Surjective A)
    (x : Point n) (i : Fin d) : linearAtom A x i ≠ 0 := by
  obtain ⟨y,hy⟩ := hA (Pi.single i 1)
  intro he
  have heval := eval_linearAtom A x (y+x) i
  simp [he,hy] at heval

lemma PshRep.norm (A : Point n →ₗ[ℂ] Point d) (hA : Function.Surjective A)
    (x : Point n) : PshRep (fun y => log ‖A (y-x)‖) := by
  classical
  rcases isEmpty_or_nonempty (Fin d) with he|hne
  · have hz (y : Point d) : y = 0 := Subsingleton.elim _ _
    simp_rw [hz, norm_zero, log_zero]
    exact PshRep.const _
  let S := Finset.univ.image (linearAtom A x)
  have hs : S.Nonempty := Finset.univ_nonempty.image _
  refine (PshRep.block S hs).congr ?_
  have hall : ∀ᵐ y ∂(volume : Measure (Point n)), ∀ i, eval y (linearAtom A x i) ≠ 0 :=
    ae_all_iff.mpr fun i => nullLoci n _ (ne_linearAtom A hA x i)
  filter_upwards [hall] with y hy
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => ‖A (y-x) j‖)
    Finset.univ_nonempty
  have he : ‖A (y-x)‖ = ‖A (y-x) i‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      hi j (Finset.mem_univ _)) (norm_le_pi_norm _ _)
  apply le_antisymm
  · rw [Flatness.Local.block,Finset.sup'_apply]
    apply (Finset.sup'_le_iff _ _).mpr
    intro f hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    exact log_le_log (norm_pos_iff.mpr (hy j))
      (by rw [eval_linearAtom]; exact norm_le_pi_norm _ _)
  · rw [he]
    refine le_trans ?_ (block_le hs (Finset.mem_image_of_mem (linearAtom A x)
      (Finset.mem_univ i)) y)
    rw [L,eval_linearAtom]

lemma LogForm.rep {ψ : Weight n} (h : LogForm ψ) : PshRep ψ := by
  induction h with
  | zero => exact PshRep.const 0
  | log p => exact PshRep.log_polynomial p
  | radius x => exact PshRep.norm LinearMap.id Function.surjective_id x
  | @linear d k e x =>
    exact PshRep.norm ((LinearMap.fst ℂ (Point d) (Point k)).comp e.toLinearEquiv.toLinearMap)
      (fun y => ⟨e.symm (y,0),by simp⟩) x
  | tuple S hs => exact PshRep.block S hs
  | add _ _ ih jh => exact ih.add jh
  | scale _ hc ih => exact ih.scale hc

end Flatness.Local
