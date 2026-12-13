import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Thm_18_29

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov

/-- [cite:hormander-exhaustion] Hörmander (1965, Thm. 2.6.11; paper §8 line 2170):
every bounded pseudoconvex open set `D ⊂ ℂⁿ` admits an increasing exhaustion `U_ν ⋐ U_{ν+1} ⋐ D`
by smoothly bounded pseudoconvex open sets with `⋃_ν U_ν = D`. Used in Lemma 8.1 and Theorem 9.1. -/
theorem hormander_smooth_pseudoconvex_exhaustion {n : ℕ} (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) :
    ∃ U : ℕ → Set (Cn n),
      (∀ ν, closure (U ν) ⊆ U (ν + 1) ∧ closure (U ν) ⊆ D) ∧
      (∀ ν, IsPseudoconvex (U ν) ∧ HasSmoothBoundary (U ν)) ∧
      (⋃ ν, U ν) = D :=
  CConvexGromov.Paper.thm_18_29 D hb hpc

end CConvexGromov.Cited
