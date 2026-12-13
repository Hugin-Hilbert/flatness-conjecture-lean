import Flatness.Threshold
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Wirtinger derivative in lattice coordinates. -/
noncomputable section
namespace Flatness.Local

def barDeriv {n : ℕ} (g : Point n → ℂ) (z : Point n) (i : Fin n) :=
  (1/2:ℂ) * (fderiv ℝ g z (Pi.single i 1) +
    Complex.I * fderiv ℝ g z (Pi.single i Complex.I))

end Flatness.Local
