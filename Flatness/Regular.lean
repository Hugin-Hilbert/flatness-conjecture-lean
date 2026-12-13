import Flatness.FirstOrder

/-! The regular-point step of Section 3. Each elimination uses a relation
of least total degree in the remaining coordinates. Their nonvanishing
partial derivatives give a single polynomial to avoid. -/
open MvPolynomial
noncomputable section
namespace Flatness.Local
variable {n k d : ℕ} {P : Ideal (Poly n)}

def linearIdeal (P : Ideal (Poly n)) (y : Point n) (u : Fin d → Fin n) :=
  P ⊔ generated (offset y ∘ u) ⊔ pointIdeal y ^ 2

theorem eliminate_coordinates (hp : P.IsPrime) (dim : HasDimension P d)
    (hdk : d ≤ k) (v : Fin k → Fin n) (hv : Function.Injective v) :
    ∃ (u : Fin d → Fin n) (b : Poly n), Function.Injective u ∧ b ∉ P ∧
      ∀ y, eval y b ≠ 0 → ∀ j, offset y (v j) ∈ linearIdeal P y u := by
  induction k, hdk using Nat.le_induction with
  | base =>
    refine ⟨v,1,hv,(Ideal.ne_top_iff_one P).mp hp.ne_top,fun y _ j => ?_⟩
    have le : generated (offset y ∘ v) ≤ linearIdeal P y v :=
      le_sup_of_le_left le_sup_right
    exact le (Ideal.subset_span ⟨j,rfl⟩)
  | succ k hdk ih =>
    obtain ⟨f,i,hf,hi⟩ := minimal_relation hp.ne_top
      (relation_exists dim (Nat.lt_succ_of_le hdk) v)
    obtain ⟨u,b,hinj,hb,hu⟩ := ih (v ∘ i.succAbove) (hv.comp Fin.succAbove_right_injective)
    refine ⟨u, b * rename v (pderiv i f), hinj, hp.mul_notMem hb hi, ?_⟩
    intro y hy j
    rw [map_mul] at hy
    have hothers (l) (hl : l ≠ i) : offset y (v l) ∈ linearIdeal P y u := by
      obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hl
      exact hu y (left_ne_zero_of_mul hy) r
    by_cases hj : j = i
    · subst j
      have hP : P ≤ linearIdeal P y u := le_sup_of_le_left le_sup_left
      exact eliminate_one v i y _ le_sup_right hothers f (hP hf) (right_ne_zero_of_mul hy)
    · exact hothers j hj

/-- The statement holds even off the zero set of P. The move operation
will apply it at a point whose zero-threshold ideal contains P. -/
theorem coordinate_minor (n : ℕ) : CoordinateMinor n := by
  intro P d hp hd _ hlt
  obtain ⟨u,b,hinj,hb,hu⟩ := eliminate_coordinates hp hd hlt.le id Function.injective_id
  refine ⟨b,hb,fun y hy => ⟨u,hinj,?_⟩⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hu y hy j

end Flatness.Local
