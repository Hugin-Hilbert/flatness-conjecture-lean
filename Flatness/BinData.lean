import Flatness.LogForms
import TSBridge

/-! Real coordinates on a complex ball and exponential bins. -/
noncomputable section
open Real Set
namespace Flatness.Local
variable {n k : ℕ}

def chartPoint (x : Point n) (r : ℝ) (y : V (n+n)) : Point n :=
  fun i => x i + (r : ℂ) * ((y (Fin.castAdd n i) : ℂ) + (y (Fin.natAdd n i) : ℂ) * Complex.I)

abbrev BinSpace (n k : ℕ) := ((Unit ⊕ Fin k) ⊕ Fin (n+n)) → ℝ

def gridVal {ι : Type} (m : ι → ℕ) : ι → ℝ := fun i => exp (-(m i:ℝ))

def binAt (S : Set (BinSpace n k)) (r : ℝ) (m : Fin k → ℕ) : Set (V (n+n)) :=
  {y | Sum.elim (Sum.elim (fun _ => r) (gridVal m)) y ∈ S}

def binDot (a : V k) (m : Fin k → ℕ) := ∑ i, a i * (m i : ℝ)

structure BinData (x : Point n) (ψ v : Weight n) (k : ℕ) where
  S : Set (BinSpace n k)
  sa : TS.IsSemialgebraic S
  bounded : ∀ p : Unit ⊕ Fin k → ℝ, ∀ y : V (n+n), Sum.elim p y ∈ S → ∀ i, |y i| ≤ 1
  a : V k
  b : V k
  b_nonneg : ∀ i, 0 ≤ b i
  partition : ∀ r : ℝ, 0 < r → ∀ y : V (n+n),
    (∃! m, y ∈ binAt S r m) ∧ chartPoint x r y ∈ Metric.ball x r ∨
    (∀ m, y ∉ binAt S r m) ∧ chartPoint x r y ∉ Metric.ball x r
  approx : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ∀ y ∈ binAt S r m,
    |ψ (chartPoint x r y) + binDot a m| ≤ C ∧ |v (chartPoint x r y) + binDot b m| ≤ C

end Flatness.Local
