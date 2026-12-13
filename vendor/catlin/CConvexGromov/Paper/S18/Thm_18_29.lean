import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Lem_18_29_5

/-!
# Proof of `CConvexGromov.Cited.hormander_smooth_pseudoconvex_exhaustion`

Self-contained proof of `CConvexGromov.Cited.hormander_smooth_pseudoconvex_exhaustion`.
-/

namespace CConvexGromov.Paper

open CConvexGromov

/-- [cite:hormander-exhaustion] Hörmander (1965, Thm. 2.6.11; paper §8 line 2170):
every bounded pseudoconvex open set `D ⊂ ℂⁿ` admits an increasing exhaustion `U_ν ⋐ U_{ν+1} ⋐ D`
by smoothly bounded pseudoconvex open sets with `⋃_ν U_ν = D`. Used in Lemma 8.1 and Theorem 9.1. -/
theorem thm_18_29 {n : ℕ} (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) :
    ∃ U : ℕ → Set (Cn n),
      (∀ ν, closure (U ν) ⊆ U (ν + 1) ∧ closure (U ν) ⊆ D) ∧
      (∀ ν, IsPseudoconvex (U ν) ∧ HasSmoothBoundary (U ν)) ∧
      (⋃ ν, U ν) = D := by
  obtain ⟨hDo, u, hu, hc⟩ := hpc
  choose U hU using fun ν : ℕ => lem_18_29_5 hDo hb hu hc (2 * (ν : ℝ))
  refine ⟨U, fun ν => ⟨?_, ?_⟩, fun ν => ⟨(hU ν).1, (hU ν).2.1⟩, ?_⟩
  · refine (hU ν).2.2.2.trans fun z hz => (hU (ν + 1)).2.2.1 ⟨hz.1, ?_⟩
    have h := hz.2
    push_cast
    linarith
  · exact (hU ν).2.2.2.trans fun z hz => hz.1
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨ν, hz⟩
      exact ((hU ν).2.2.2 (subset_closure hz)).1
    · intro hz
      obtain ⟨ν, hν⟩ := exists_nat_ge (u z)
      have h0 : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
      exact ⟨ν, (hU ν).2.2.1 ⟨hz, by linarith⟩⟩

end CConvexGromov.Paper
