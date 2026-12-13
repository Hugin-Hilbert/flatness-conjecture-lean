import Flatness.Translate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! Euclidean notation for an arbitrary full-rank lattice, specified
by the linear isomorphism sending the coordinate vectors to a basis. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise
namespace Flatness.LRR

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev BasisMap (n : ℕ) := V n ≃L[ℝ] Space n
variable {n : ℕ}

def lattice (B : BasisMap n) : Set (Space n) := Set.range (fun z : Z n => B (grid z))
def ConvexBody (K : Set (Space n)) := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
def LatticeFree (B : BasisMap n) (K : Set (Space n)) := Disjoint (interior K) (lattice B)
def dual (B : BasisMap n) := {y : Space n | ∀ z ∈ lattice B, ∃ k : ℤ, ⟪y,z⟫ = (k : ℝ)}
def widthLower (B : BasisMap n) (K : Set (Space n)) (w : ℝ) :=
  ∀ y ∈ dual B, y ≠ 0 → ∃ a ∈ K, ∃ b ∈ K, w ≤ ⟪y, a-b⟫
def width (B : BasisMap n) (K : Set (Space n)) :=
  sInf {t : ℝ | ∃ y ∈ dual B, y ≠ 0 ∧ ∀ a ∈ K, ∀ b ∈ K, ⟪y, a-b⟫ ≤ t}
def mu (B : BasisMap n) (K : Set (Space n)) :=
  sInf {r : ℝ | 0 ≤ r ∧ lattice B + r • K = univ}

end Flatness.LRR
