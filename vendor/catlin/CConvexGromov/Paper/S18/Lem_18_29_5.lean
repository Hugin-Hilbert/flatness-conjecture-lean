import CConvexGromov.Standard.HormanderExhaustion.Sublevel

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.29.5 (`lem:HE-between`): smoothly bounded pseudoconvex set between two sublevel sets

Helper lemma for `hormander-exhaustion`. The general statement and its proof are in
`CConvexGromov/Standard/HormanderExhaustion/Sublevel.lean` (`exists_smooth_pseudoconvex_sublevel`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set
open scoped ContDiff

/-- [lem:HE-between] For a continuous plurisubharmonic exhaustion `u` of a bounded open set
`D ⊂ ℂⁿ` and every `c ∈ ℝ` there is a pseudoconvex open set `U` with smooth boundary such that
`{u ≤ c} ⊆ U` and `closure U ⊆ {u ≤ c + 2}`. -/
theorem lem_18_29_5 {n : ℕ} {D : Set (Cn n)} {u : Cn n → ℝ} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hu : IsContinuousPSH D u)
    (hc : ∀ c : ℝ, IsCompact {z | z ∈ D ∧ u z ≤ c}) (c : ℝ) :
    ∃ U : Set (Cn n), IsPseudoconvex U ∧ HasSmoothBoundary U ∧
      {z | z ∈ D ∧ u z ≤ c} ⊆ U ∧ closure U ⊆ {z | z ∈ D ∧ u z ≤ c + 2} :=
  Standard.HormanderExhaustion.exists_smooth_pseudoconvex_sublevel hD hb hu hc c

end CConvexGromov.Paper
