import CConvexGromov.Foundations.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# ℂⁿ as a real inner product space

Fourier analysis and Lebesgue measure in Mathlib live on *real* finite-dimensional inner
product spaces. We give `ℂⁿ` the real inner product `Re⟪x, y⟫_ℂ`; its Haar measure from
`measureSpaceOfInnerProductSpace` is Lebesgue measure on `ℝ²ⁿ`.

Review note: this instance is the one place where a typeclass diamond could appear
(`NormedSpace ℝ (Cn n)` from `NormedSpace.complexToReal`). Both come from restriction of
scalars, so they agree definitionally; `SanityInstances.lean` checks this with `rfl`.
-/

namespace CConvexGromov

/-- `ℂⁿ` as a real inner product space. -/
noncomputable instance instInnerProductSpaceRealCn (n : ℕ) : InnerProductSpace ℝ (Cn n) :=
  InnerProductSpace.complexToReal

end CConvexGromov
