import TS.Main
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Polynomial maps, measurability and finite tests for real semialgebraic sets. -/
namespace TS.IsSemialgebraic
open MvPolynomial
variable {ι κ : Type*} {s : Set (ι → ℝ)}

/-- Pullback along an arbitrary polynomial substitution. -/
theorem preimage_poly (hs : IsSemialgebraic s) (p : ι → MvPolynomial κ ℝ) :
    IsSemialgebraic {x : κ → ℝ | (fun i => eval x (p i)) ∈ s} := by
  refine Semialg.preimage (R := Rev (mvEv ι)) (fun x i => eval x (p i)) ?_ hs
  rintro _ ⟨q,rfl⟩
  refine ⟨bind₁ p q,?_⟩
  funext x
  exact eval₂Hom_bind₁ (RingHom.id ℝ) x p q

/-- Every semialgebraic set is Borel measurable. -/
theorem measurableSet [Fintype ι] (hs : IsSemialgebraic s) : MeasurableSet s := by
  unfold IsSemialgebraic at hs
  induction hs with
  | pos h =>
    obtain ⟨p,rfl⟩ := h
    exact (isOpen_lt continuous_const (continuous_eval p)).measurableSet
  | univ => exact MeasurableSet.univ
  | compl _ ih => exact ih.compl
  | inter _ _ h k => exact h.inter k

/-- Membership is constant when the signs of this finite polynomial family agree. -/
theorem exists_signs (hs : IsSemialgebraic s) :
    ∃ L : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
      (∀ p ∈ L, SignType.sign (eval x p) = SignType.sign (eval y p)) →
      (x ∈ s ↔ y ∈ s) := by
  obtain ⟨L,E,rfl⟩ := Semialg.exists_cells (mvEv ι) hs
  refine ⟨L,fun x y h => ?_⟩
  have he : cellOf (mvEv ι) L x = cellOf (mvEv ι) L y :=
    funext fun p => h p.val p.property
  simp only [Set.mem_setOf_eq,he]

/-- Eliminate a block of real variables in a polynomial graph. -/
theorem image_poly [Fintype ι] [Fintype κ] (hs : IsSemialgebraic s)
    (p : κ → MvPolynomial ι ℝ) :
    IsSemialgebraic ((fun x j => eval x (p j)) '' s) := by
  let E := fun z : κ ⊕ ι → ℝ => fun i => z (Sum.inr i)
  have hleft : IsSemialgebraic {z : κ ⊕ ι → ℝ | E z ∈ s} := by
    simpa only [eval_X] using hs.preimage_poly (fun i => X (Sum.inr (α := κ) i))
  have hright (j : κ) : IsSemialgebraic
      {z : κ ⊕ ι → ℝ | eval (E z) (p j) = z (Sum.inl j)} := by
    convert isSemialgebraic_zero (rename (Sum.inr : ι → κ ⊕ ι) (p j) - X (Sum.inl j)) using 1
    ext z
    simp only [Set.mem_setOf_eq]
    rw [map_sub,eval_rename,eval_X,sub_eq_zero]
    rfl
  have h := (hleft.inter (IsSemialgebraic.iInter hright)).image_projInl
  convert h using 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨Sum.elim (fun j => eval x (p j)) x, ⟨hx,?_⟩,rfl⟩
    exact Set.mem_iInter.mpr fun _ => rfl
  · rintro ⟨z,⟨hz,he⟩,rfl⟩
    exact ⟨E z,hz,funext fun j => Set.mem_iInter.mp he j⟩

end TS.IsSemialgebraic
