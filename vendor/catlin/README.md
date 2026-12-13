# Hörmander's weighted existence theorem

This directory contains the part of Amar Deep Sarkar's formalizations required by [`Catlin.Cited.w9Hormander`](Catlin/Cited/W9Hormander.lean). All upstream source files are used under Apache 2.0.

| Source | Pinned revision | Attribution and license |
| --- | --- | --- |
| [Catlin](https://github.com/amardeepsarkar/Catlin) | [`a16484131ef24b85ad0f112e63dedbd46e4afaa6`](https://github.com/amardeepsarkar/Catlin/tree/a16484131ef24b85ad0f112e63dedbd46e4afaa6) | [CITATION.cff](Catlin/CITATION.cff), [LICENSE](Catlin/LICENSE) |
| [CConvexGromov](https://github.com/amardeepsarkar/CConvexGromov) | [`28f5d83f4b9f12ff2ad2d077f5a6767c27451bfb`](https://github.com/amardeepsarkar/CConvexGromov/tree/28f5d83f4b9f12ff2ad2d077f5a6767c27451bfb) | [CITATION.cff](CConvexGromov/CITATION.cff), [LICENSE](CConvexGromov/LICENSE) |

The upstream packages use Lean 4.34.1. This port targets Lean and mathlib 4.32.0. It keeps the general theorem `w9Hormander` and its scalar specialization `w9Hormander_zero_deg`. The proof in [LimitSolve.lean](Catlin/Standard/DbarTheory/Hormander/LimitSolve.lean) applies to a plurisubharmonic extended-real weight on a pseudoconvex domain. Its output factor is $(1+\|z\|^2)^{-2}$.

The original import closure has 48 Catlin and 131 CConvexGromov modules. This subset has 25 Catlin and 131 CConvexGromov modules. The changes are marked in the affected files.

* The subset omits the other applications of the main theorem, including the adapter for Levi-pseudoconvex domains and the results it uses. It keeps the Wirtinger and Laplacian sections of `HarmonicHomogeneous` and imports `Catlin.Core.Domain` in the exhaustion proof.
* [W9Basic.lean](Catlin/Standard/Psh/W9Basic.lean) separates the extended-real definition and monotone limits from the Hessian characterization in `W9Psh`.
* [SmoothCutoff.lean](CConvexGromov/Port/SmoothCutoff.lean) constructs a smooth cutoff using two smooth support functions. Other changes adapt library names, tactics and measure-theory hypotheses to mathlib 4.32.0.
* The port makes helper lemmas in the `WeightedMkh`, `SmoothPshSolve` and `LimitSolve` namespaces available to other files.
