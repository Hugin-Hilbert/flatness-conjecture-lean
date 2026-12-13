import Flatness.Exponential
import Flatness.StateDimension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Elementary specialization, III. Take a transcendence basis from the
coordinate functions, prescribe its values along the chosen rays, and
extend the substitution across a finite field extension. -/
noncomputable section
open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace Flatness.Local.Seq
variable {F : Type} [Field F] [Algebra ℂ F] {n k d : ℕ}

/-- Rational functions on the independent coordinates can all be evaluated
as sequence classes. Their denominators become units by exponential dominance. -/
theorem realize (y : Fin k → F) (hy : AlgebraicIndependent ℂ y)
    [FiniteDimensional (IntermediateField.adjoin ℂ (Set.range y)) F]
    (a : Fin k → ℝ) (ha : LinearIndependent ℤ a) :
    ∃ σ : F →+* R, ∀ f : Poly k, σ (aeval y f) = quotient (polySeq a f) := by
  let S := Algebra.adjoin ℂ (Set.range y)
  let K := IntermediateField.adjoin ℂ (Set.range y)
  let φ : S →+* R := quotient.comp ((polySeq a).comp hy.aevalEquiv.symm.toRingEquiv.toRingHom)
  have hun : ∀ t : nonZeroDivisors S, IsUnit (φ t.val) := by
    intro t
    have hn : hy.aevalEquiv.symm t.val ≠ 0 := fun h =>
      (nonZeroDivisors.ne_zero t.property)
        (hy.aevalEquiv.symm.injective (h.trans (map_zero _).symm))
    exact poly_unit ha hn
  let θ : K →+* R := IsLocalization.lift hun
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨σ,hσ⟩ := extend (F := F) θ
  refine ⟨σ,fun f => ?_⟩
  have he : aeval y f = algebraMap K F (algebraMap S K (hy.aevalEquiv f)) :=
    (hy.algebraMap_aevalEquiv f).symm
  rw [he,hσ,show θ (algebraMap S K (hy.aevalEquiv f)) = φ (hy.aevalEquiv f)
    from IsLocalization.lift_eq hun _]
  change quotient (polySeq a (hy.aevalEquiv.symm (hy.aevalEquiv f))) = _
  rw [AlgEquiv.symm_apply_apply]

def Generated (x : Fin n → F) :=
  ∀ z : F, ∃ p q : Poly n, z = aeval x p / aeval x q

lemma eval_mem_adjoin (x : Fin n → F) (f : Poly n) :
    aeval x f ∈ Algebra.adjoin ℂ (Set.range x) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul,aeval_X]
    exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i,rfl⟩)

lemma Generated.basis {x : Fin n → F} (h : Generated x) :
    ∃ (k : ℕ) (i : Fin k → Fin n), IsTranscendenceBasis ℂ (x ∘ i) := by
  classical
  let A := Algebra.adjoin ℂ (Set.range x)
  haveI : IsFractionRing A F := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨p,q,he⟩ := h z
    exact ⟨⟨_,eval_mem_adjoin x p⟩,⟨_,eval_mem_adjoin x q⟩,he⟩
  haveI : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic _ (nonZeroDivisors A)
  obtain ⟨s,hs,ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)
  letI := ((Set.finite_range x).subset hs).fintype
  let e := (Fintype.equivFin s).symm
  choose i hi using fun j => hs (e j).property
  have he : x ∘ i = (fun z : s => z.val) ∘ e := funext hi
  exact ⟨_,i,by rw [he]; exact ht.comp_equiv e⟩

lemma Generated.finite {x : Fin n → F} (h : Generated x)
    {y : Fin k → F} (hy : IsTranscendenceBasis ℂ y) :
    FiniteDimensional (IntermediateField.adjoin ℂ (Set.range y)) F := by
  let K := IntermediateField.adjoin ℂ (Set.range y)
  let T := IntermediateField.adjoin K (Set.range x)
  haveI : Algebra.IsAlgebraic K F := hy.isAlgebraic_field
  haveI : Finite (Set.range x) := Set.finite_range x
  have hfin : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral)
  have hm : Algebra.adjoin ℂ (Set.range x) ≤
      (T.restrictScalars ℂ).toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin K _)
  have ht : T = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p,q,he⟩ := h z
    rw [he]
    exact T.div_mem (hm (eval_mem_adjoin x p)) (hm (eval_mem_adjoin x q))
  rw [ht] at hfin
  exact Module.Finite.of_surjective (IntermediateField.topEquiv (F := K) (E := F)).toLinearMap
    IntermediateField.topEquiv.surjective

theorem basis_size {P : Ideal (Poly n)} (dim : HasDimension P d)
    {x : Fin n → F} (hx : ∀ f : Poly n, aeval x f = 0 ↔ f ∈ P)
    {y : Fin k → F} (hy : IsTranscendenceBasis ℂ y) : d ≤ k := by
  obtain ⟨f,hf,hker⟩ := dim.1
  let T : Poly d →ₐ[ℂ] Poly n := ⟨f,hf⟩
  let g := (aeval x).comp T
  have hinj : Function.Injective g := by
    intro p q he
    apply sub_eq_zero.mp
    apply hker
    apply (hx _).mp
    change g (p-q) = 0
    rw [map_sub,he,sub_self]
  have h := trdeg_le_of_injective g hinj
  rw [← hy.cardinalMk_eq_trdeg] at h
  simpa [Poly,MvPolynomial.trdeg_of_isDomain] using h

end Flatness.Local.Seq
