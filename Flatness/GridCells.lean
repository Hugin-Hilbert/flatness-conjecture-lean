import TSBridge
import Flatness.GridSign

/-! Finite sign tests on the exponential grid, uniformly in the real parameters.
Specialization may cancel terms. A support bound chosen before specialization
avoids any dependence of the normal vectors on the parameters. -/
noncomputable section
open MvPolynomial Finset Function
namespace Flatness.Local
variable {ι κ : Type*}

/-- The polynomial in the grid coordinates after specializing the parameters
has support in a fixed finite set. -/
theorem specialize_support (f : MvPolynomial (κ ⊕ ι) ℝ) :
    ∃ D : Finset (ι →₀ ℕ), ∀ p : κ → ℝ, ∃ q : MvPolynomial ι ℝ,
      q.support ⊆ D ∧ ∀ x : ι → ℝ, eval (Sum.elim p x) f = eval x q := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    exact ⟨(C c : MvPolynomial ι ℝ).support, fun _ =>
      ⟨C c, Subset.rfl, fun _ => by simp⟩⟩
  | add f g hf hg =>
    obtain ⟨D,hD⟩ := hf
    obtain ⟨E,hE⟩ := hg
    refine ⟨D ∪ E,fun p => ?_⟩
    obtain ⟨a,ha,he⟩ := hD p
    obtain ⟨b,hb,hf⟩ := hE p
    refine ⟨a+b,MvPolynomial.support_add.trans (union_subset_union ha hb),fun x => ?_⟩
    rw [map_add,map_add,he,hf]
  | mul_X f i hf =>
    obtain ⟨D,hD⟩ := hf
    cases i with
    | inl j =>
      refine ⟨D,fun p => ?_⟩
      obtain ⟨a,ha,he⟩ := hD p
      refine ⟨C (p j) * a,fun m hm => ha ?_,fun x => ?_⟩
      · rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_C_mul] at hm
        exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
      · rw [map_mul,eval_X,map_mul,eval_C,he,mul_comm]
        rfl
    | inr j =>
      refine ⟨D.map (addRightEmbedding (Finsupp.single j 1)),fun p => ?_⟩
      obtain ⟨a,ha,he⟩ := hD p
      refine ⟨a * X j,?_,fun x => ?_⟩
      · rw [support_mul_X]
        exact Finset.map_subset_map.mpr ha
      · rw [map_mul,eval_X,map_mul,eval_X,he]
        rfl

/-- Uniform polyhedral tests for all parameter fibers sampled on the grid. -/
theorem grid_cells [Fintype ι] [Fintype κ] (S : Set ((κ ⊕ ι) → ℝ))
    (hS : TS.IsSemialgebraic S) :
    ∃ B : Finset (ι → ℤ), ∀ p : κ → ℝ, ∃ N : ℕ, ∀ k l : ι → ℕ,
      (∀ a ∈ B, ∀ b : ℤ, |b| ≤ (N:ℤ) →
        ((∑ i, a i * (k i:ℤ)) ≤ b ↔ (∑ i, a i * (l i:ℤ)) ≤ b)) →
      (Sum.elim p (fun i => Real.exp (-(k i:ℝ))) ∈ S ↔
       Sum.elim p (fun i => Real.exp (-(l i:ℝ))) ∈ S) := by
  classical
  obtain ⟨L,hL⟩ := hS.exists_signs
  choose D hD using fun f : L => specialize_support f.val
  obtain ⟨B,hB⟩ := grid_sign (L.attach.biUnion D)
  refine ⟨B,fun p => ?_⟩
  choose q hq he using fun f : L => hD f p
  have hsub (f : L) : (q f).support ⊆ L.attach.biUnion D := by
    intro m hm
    exact mem_biUnion.mpr ⟨f,mem_attach _ _,hq f hm⟩
  choose N hN using fun f : L => hB _ (hsub f)
  refine ⟨L.attach.sup N,fun k l h => hL _ _ ?_⟩
  intro f hf
  let g : L := ⟨f,hf⟩
  rw [he g,he g]
  apply hN g k l
  intro a ha b hb
  exact h a ha b (hb.trans (Int.ofNat_le.mpr (le_sup (f := N) (mem_attach _ _))))

end Flatness.Local
