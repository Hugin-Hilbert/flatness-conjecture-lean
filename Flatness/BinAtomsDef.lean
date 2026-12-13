import Flatness.BinData

/-! The basic semialgebraic tests needed for exponential bins. -/
noncomputable section
open MvPolynomial
namespace Flatness.Local
variable {n : ℕ}

def SAAtom (ψ : Weight n) : Prop :=
  ∀ {k : ℕ} (x : Point n) (q : MvPolynomial ((Unit ⊕ Fin k) ⊕ Fin (n+n)) ℝ),
    TS.IsSemialgebraic {z : BinSpace n k |
      Real.exp (ψ (chartPoint x (z (.inl (.inl ()))) (fun i => z (.inr i)))) ≤ eval z q}

end Flatness.Local
