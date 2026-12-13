import CConvexGromov.Standard.Mkh.Defs
import CConvexGromov.Paper.S18.Lem_18_18_8

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- `[lem:mkh-collar]` The signed distance of a bounded open set with smooth boundary is `C^∞` with
unit gradient on a tubular neighbourhood of the boundary. -/
theorem signedDist_collar {n : ℕ} (U : Set (Cn n)) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hs : HasSmoothBoundary U) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ (signedDist U) (tubularNbhd U r) ∧
      ∀ x ∈ tubularNbhd U r, ‖fderiv ℝ (signedDist U) x‖ = 1 := by
  have hC : ∀ p ∈ frontier U, ∃ ρ : Cn n → ℝ,
      Standard.SignedDistance.IsLocalDefFun ((⊤ : ℕ∞) : WithTop ℕ∞) U p ρ := hs
  obtain ⟨r, hr, ν, hν, hfoot⟩ := Paper.lem_18_18_8 hU hb ⊤ le_top hC
  have hfun : signedDist U = Standard.SignedDistance.sdist U := rfl
  have hfootx : ∀ x ∈ tubularNbhd U r, ∃ p ∈ frontier U, x = p + signedDist U x • ν p :=
    fun x hx => hfoot hx.1 x
  refine ⟨r, hr, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := hfootx x hx
    have h := ((hν p hp).2 (signedDist U x) hx.2).2.1
    rw [← hfun, ← hxp] at h
    exact h.contDiffWithinAt
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := hfootx x hx
    have h := ((hν p hp).2 (signedDist U x) hx.2).2.2
    rw [← hfun, ← hxp] at h
    rw [h, innerSL_apply_norm, (hν p hp).1]

end CConvexGromov.Standard.Mkh
