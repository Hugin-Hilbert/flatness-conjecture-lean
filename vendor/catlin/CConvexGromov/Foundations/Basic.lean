import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Basic notation for the formalization

* `Cn n` is `ℂⁿ` with its Hermitian norm, i.e. `EuclideanSpace ℂ (Fin n)`.
* `bdist D z` is the boundary distance `δ_D(z) = dist(z, ∂D)`.
* `ell t` is `ℓ(t) = log(e/t)` (paper, §1.3).
* `dirRadius D z v` is the directional radius `r_D(z;v)` of (1.3) and
 `maxDirRadius D z` is `𝓡_D(z) = sup_{|v|=1} r_D(z;v)`.

Core foundational definitions shared across the formalization.
-/

namespace CConvexGromov

/-- Complex Euclidean space `ℂⁿ` with the Hermitian norm. -/
abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

/-- `[def:boundary-distance]` The boundary distance `δ_D(z) = dist(z, ∂D)`. -/
noncomputable def bdist (D : Set (Cn n)) (z : Cn n) : ℝ :=
  Metric.infDist z (frontier D)

/-- `[def:ell]` `ℓ(t) = log(e/t)` for `0 < t ≤ 1`. -/
noncomputable def ell (t : ℝ) : ℝ :=
  Real.log (Real.exp 1 / t)

/-- A domain: a connected open set (connected includes nonempty). -/
def IsDomain (D : Set (Cn n)) : Prop :=
  IsOpen D ∧ IsConnected D

/-- The slice of `D` by the complex line through `a` in the direction `v`,
parametrised by `ζ ↦ a + ζ v`. -/
def lineSlice (D : Set (Cn n)) (a v : Cn n) : Set ℂ :=
  {ζ : ℂ | a + ζ • v ∈ D}

/-- `[def:radius]` The directional radius (paper, (1.3)):
`r_D(z;v) = sup {r > 0 : z + ζ v/|v| ∈ D for every |ζ| < r}`. -/
noncomputable def dirRadius (D : Set (Cn n)) (z v : Cn n) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ D}

/-- `𝓡_D(z) = sup_{|v| = 1} r_D(z;v)`. -/
noncomputable def maxDirRadius (D : Set (Cn n)) (z : Cn n) : ℝ :=
  ⨆ v : {v : Cn n // ‖v‖ = 1}, dirRadius D z v

/-- The boundary separation `S(x,y) = ‖x - y‖ + δ_Ω(x) + δ_Ω(y)` (paper, §6, Theorem 6.1). -/
noncomputable def boundarySep (Ω : Set (Cn n)) (x y : Cn n) : ℝ :=
  ‖x - y‖ + bdist Ω x + bdist Ω y

/-- The truncated boundary distance `δ_*(x) = min(δ_U(x), 1/2)` (paper, §10, Lemma 10.2). -/
noncomputable def truncBdist (U : Set (Cn n)) (x : Cn n) : ℝ :=
  min (bdist U x) (1 / 2)

end CConvexGromov
