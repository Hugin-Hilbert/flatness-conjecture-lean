import Flatness.Psh
import Flatness.PshPairCore

/-! Add the coordinate logarithms needed for the terminal cutoff.
The isolated failure is preserved because the point is on the torus. -/
noncomputable section
open Catlin Catlin.Standard.Psh MeasureTheory Filter
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {ψ : Weight n} {x : Point n}

theorem LogForm.psh_pair (h : LogForm ψ) (hx : OnTorus x)
    (hi : IsolatedFailure x ψ) (a : V n) (ha : 0 ≤ a) :
    ∃ φ : Cn n → EReal, IsERealPshOn Set.univ φ ∧
      (∀ᵐ z ∂(volume : Measure (Point n)), φ (WithLp.toLp 2 z) =
        ((2 * (ψ z + Flatness.Local.pairing a (logModuli z)) : ℝ) : EReal)) ∧
      (∀ U ∈ 𝓝 x, (∫⁻ z in U, EReal.exp (-φ (WithLp.toLp 2 z))) = ⊤) ∧
      (∀ᶠ y in 𝓝 x, y ≠ x →
        ∃ U ∈ 𝓝 y, (∫⁻ z in U, EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤) := by
  have hu := h.add (LogForm.pairing a ha)
  obtain ⟨φ,hφ,he⟩ := (hu.scale zero_le_two).psh
  have hlocal := hi.add_pairing hx a
  have htest (y : Point n) := psh_integral_iff (φ := fun z => φ (WithLp.toLp 2 z))
    (x := y) hu.measurable he
  refine ⟨φ,hφ,he,fun U hU => ?_,?_⟩
  · by_contra hne
    exact hlocal.1 ((htest x).mpr ⟨U,hU,lt_top_iff_ne_top.mpr hne⟩)
  · filter_upwards [hlocal.2] with y hy
    exact fun hne => (htest y).mp (hy hne)

end Flatness.Local
