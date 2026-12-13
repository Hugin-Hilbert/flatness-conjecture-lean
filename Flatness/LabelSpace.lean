import Flatness.Projection

/-! Choose one lift of each distinct projected exponent. The resulting
Laurent subspace suffices for the dimension comparison. -/
open scoped Pointwise
open Finset MvPolynomial
noncomputable section
namespace Flatness.Local
variable {n d E m l : ℕ} {K : Set (V n)} {P : Ideal (Poly n)} {x : Point n}

/-- The shift is shared by all terms. In particular, a local polynomial
representative still records a translate of the original support. -/
def Supported (K : Set (V n)) (m : ℕ) (F : Poly n) : Prop :=
  ∃ a : Z n, F ∈ Submodule.span ℂ
    {p | ∃ z : Z n, grid z ∈ (m:ℝ) • K ∧ 0 ≤ z + a ∧ cleared a z = p}

def labels (K : Set (V n)) (q : QuotientMap n d) (m : ℕ) :=
  {k : Z d | ∃ z : Z n, grid z ∈ (m:ℝ) • K ∧ q.q (grid z) = grid k}

theorem finite_labels (hk : IsCompact K) (q : QuotientMap n d) (m : ℕ) :
    (labels K q m).Finite := by
  apply (finite_floors ((hk.smul (m:ℝ)).image q.q.continuous_of_finiteDimensional)).subset
  rintro k ⟨z,hz,he⟩
  exact ⟨grid k,⟨grid z,hz,he⟩,by ext i; simp [floorVec,grid]⟩

def labelCount (hk : IsCompact K) (q : QuotientMap n d) (m : ℕ) :=
  (finite_labels hk q m).toFinset.card

lemma labelCount_images (hk : IsCompact K) (q : QuotientMap n d) :
    IndependentImages K (labelCount hk q) q := by
  intro m F h
  exact Finset.card_le_card fun _ hk' => (finite_labels hk q m).mem_toFinset.mpr (h _ hk')

/-- One common shift clearing all negative exponents in a finite family. -/
lemma shift_exists {ι : Type} [Finite ι] (z : ι → Z n) :
    ∃ a : Z n, ∀ i, 0 ≤ z i + a := by
  obtain ⟨b,hb⟩ := (Set.finite_range z).bddBelow
  exact ⟨-b,fun i => by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr (hb ⟨i,rfl⟩)⟩

lemma grid_injective (d : ℕ) : Function.Injective (grid (n := d)) := by
  intro x y he
  ext i
  have h : (x i : ℝ) = y i := congrFun he i
  exact_mod_cast h

theorem Projection.representatives (p : Projection P d) (hk : IsCompact K) (m : ℕ) :
    ∃ F : Coords (labelCount hk p.q m) →ₗ[ℂ] Poly n,
      (∀ c, Supported K m (F c)) ∧ (∀ c, c ≠ 0 → F c ∉ P) := by
  let A := (finite_labels hk p.q m).toFinset
  let e : Fin (labelCount hk p.q m) ≃ A :=
    (Fintype.equivFinOfCardEq (show Fintype.card A = labelCount hk p.q m by
      simp [A,labelCount])).symm
  have hj (i : Fin (labelCount hk p.q m)) : (e i).val ∈ labels K p.q m :=
    (finite_labels hk p.q m).mem_toFinset.mp (e i).property
  choose z hz he using hj
  obtain ⟨a,ha⟩ := shift_exists z
  have hsep : Function.Injective fun i => dot (z i) p.ω := by
    intro i j h
    have hg := p.separates (z i) (z j) h
    rw [he,he] at hg
    exact e.injective (Subtype.ext (grid_injective _ hg))
  let v := fun i => cleared a (z i)
  refine ⟨Fintype.linearCombination ℂ v,?_,?_⟩
  · intro c
    refine ⟨a,?_⟩
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨z i,hz i,ha i,rfl⟩)
  · intro c hc hmem
    have hi := p.toLogPath.independent z a ha hsep
    have heq : (Ideal.Quotient.mkₐ ℂ P) (Fintype.linearCombination ℂ v c) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [Fintype.linearCombination_apply,map_sum] at heq
    simp only [map_smul] at heq
    exact hc (funext ((Fintype.linearIndependent_iff.mp hi) c heq))

theorem Projection.vanishing (p : Projection P d) (hk : IsCompact K)
    (hE : d ≤ E) (hl : 0 < l) (h : EuclideanDivision P x E d l)
    (hlt : jetCount E d l < labelCount hk p.q m) :
    ∃ F, Supported K m F ∧ F ∉ P ∧ F ∈ jetIdeal P x l := by
  obtain ⟨F,hF,hfaithful⟩ := p.representatives hk m
  obtain ⟨c,hc,hc'⟩ := vanishing_vector F hE hl h hlt
  exact ⟨F c,hF c,hfaithful _ hc,hc'⟩

end Flatness.Local
