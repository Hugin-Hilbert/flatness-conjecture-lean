# Guide to the Lean proof

The [paper](paper/flatness-order.pdf) and this development establish the same projection inequality and orders of growth. The proof uses polynomial algebra, real quantifier elimination, weighted complex analysis and geometry of numbers. It avoids resolution of singularities and the use of algebraic varieties in the local argument.

## Statements to check first

All the following names are available after `import Flatness`. Their proofs are in [Elementary.lean](Flatness/Elementary.lean).

| Lean theorem | Statement |
| --- | --- |
| `Flatness.LRR.rank` | Theorem 1, equation (1), for an arbitrary basis and convex body in positive dimension |
| `Flatness.LRR.subspace` | Covering radius at most $3e^3 H_n R_*$ |
| `Flatness.LRR.flatness` | Width at most $(24e^2/\pi)n$ if the interior misses the lattice |
| `Flatness.LRR.constants` | Both pairs of explicit inequalities for the suprema in dimension $n>0$ |
| `Flatness.LRR.growth` | Both asymptotic equivalences up to constants, using `Asymptotics.IsTheta` at infinity |
| `Flatness.Elementary.rank`, `Flatness.Elementary.unconditional`, `Flatness.Elementary.growth` | The corresponding statements in lattice basis coordinates |

### Lattices and projections

[Basis maps](Flatness/LRRBasis.lean) send the integer grid to full-rank lattices. [`basis_exists`](Flatness/LRRConstants.lean) supplies such a map for any discrete `IsZLattice` in Euclidean space. A convex body is compact, convex over the reals and has nonempty interior. The condition `LatticeFree` permits lattice points on the boundary.

[Covering](Flatness/LRRCover.lean) and [width](Flatness/LRRWidth.lean) are defined using the Euclidean lattice and its dual. The proofs identify both quantities with their coordinate versions and show that the defining minima are attained.

For each [orthogonal projection](Flatness/LRRProjection.lean), a basis of the target subspace generates the projected lattice over the integers. Expressing the projection in this basis gives an integral surjection $q$ onto $\mathbb Z^d$. The change of variables divides the projected volume by the covolume. Conversely, [`orthogonal_realization`](Flatness/LRRQuotients.lean) realizes every such quotient using the orthogonal complement of the kernel in the original space. Thus `profile_eq` identifies the two sets of ratios at each rank.

[`subspace_constant` and `flatness_constant`](Flatness/LRRConstants.lean) identify the Euclidean suprema with `C_KL` and `Flt`. In [RankSum.lean](Flatness/RankSum.lean) the summation starts at zero, so slot $i$ uses the maximum over $i+1\le d\le n$.

## Where the estimates enter

[Main.lean](Flatness/Main.lean) isolates the local estimates required by the descent. [Solved.lean](Flatness/Solved.lean) proves `Flatness.local_data` from `0 < n` alone. [Orders.lean](Flatness/Orders.lean) applies this theorem, removes the choice of center and proves the explicit bounds. [Growth.lean](Flatness/Growth.lean) passes to asymptotic notation.

### 1. Integrability and the choice of a point

The proof follows the local integrability of products of real powers of polynomial norms. The boundary of the integrable region controls when a new factor can be added. The two instances of Appendix A used in Lean are [`ball_tables` and `damping`](Flatness/PowerIntegrals.lean).

The formal proof uses a discrete argument. Put each normalized positive factor in a bin $(e^{-m-1},e^{-m}]$. A [successive fiber length estimate](Flatness/VolumeBoxes.lean) gives lower bounds on bin volume by products of lengths and an upper bound by a constant times their sum. [Real quantifier elimination](vendor/qe/README.md) gives finitely many polynomial sign tests for these bounds.

On the [exponential grid](Flatness/GridSign.lean), a separated leading term determines the sign. When two exponents are close, their integer difference has finitely many possible values and the terms can be combined exactly. The resulting linear comparisons have a fixed set of normal vectors. [Dickson's lemma](Flatness/GridRays.lean) then gives a finite list of possible directions independent of the ball radius. Integrability is equivalent to strict decay along the relevant directions, by [necessity](Flatness/BinNecessary.lean) and [sufficiency](Flatness/BinSufficient.lean). For damping by a power of a polynomial, integrability away from its zero set handles directions on which its order is zero. A sufficiently large power handles all other directions.

[Splitting a maximum](Flatness/Split.lean) uses a weighted extension on an auxiliary complex line and [Fourier coefficients](Flatness/SliceSolution.lean). The [threshold calculation](Flatness/Threshold.lean) and [change of point](Flatness/Move.lean) make it possible to reduce the number of first-order variables before imposing Taylor conditions.

### 2. Division with one scalar equation

In Section 4, $d$ is the number of algebraically independent coordinates and $E$ counts the remaining first-order variables. The [cone construction](Flatness/ConeWeight.lean) chooses $d$ linear forms $w$ and an integrability weight $\Theta$. For a polynomial $h$ vanishing to order $2d+1$ at $x$, a [cutoff](Flatness/DivisionCutoff.lean) agrees with $h$ near the kernel of $w$. With $r=\lVert z-x\rVert$ and $M=2l(n+1)+1$, [DivisionOrder.lean](Flatness/DivisionOrder.lean) uses the weight

$$
2\Theta+(2d+1)\log\max\{\lVert w\rVert,r^M\}.
$$

Solving a scalar $\bar\partial$ equation produces an [entire function of polynomial growth](Flatness/EntirePolynomial.lean). Its polynomial representative belongs to the ideal defined by local integrability. If the required Taylor coefficients did not agree on the kernel, the integral over a [thin tube](Flatness/ThinTube.lean) would grow at least as fast as $t^{2l(n-d+1)-M}$ for small positive $t$. The negative exponent contradicts finiteness.

The descent uses only the inclusion modulo the next ideal power, at $l=2d+2$. [OneLayer.lean](Flatness/OneLayer.lean) propagates this information. The resulting [Taylor bound](Flatness/Taylor.lean) is $\binom{E+d}{2d}\binom{l+d-1}{d}$.

### 3. A projection for each stage

[Specialization](Flatness/Specialize.lean) produces evaluations with independent growth rates. A [single quotient](Flatness/Projection.lean) of rank $d$ separates enough [Laurent monomials](Flatness/Monomials.lean). Counting these monomials and comparing with the Taylor bound gives a nonzero class of the desired order. Each step may choose its own quotient.

If $\tau$ is the radial integrability threshold, [Potential.lean](Flatness/Potential.lean) uses $u=(E^2\tau)^{1/3}$. A change of point can reduce $E$ at zero cost. When adding a polynomial factor at rank $d$, we have $u\le d$ and the cost is bounded by a multiple of $(u-u')R_d/(d!)^{1/d}$, with an arbitrarily small relative slack. The [sum over unit intervals](Flatness/RankSum.lean) and [termination argument](Flatness/Descent.lean) give the maximum over each suffix of ranks in equation (1).

### 4. From the last point to a lattice covering

At dimension zero, [isolated failure of integrability](Flatness/Isolated.lean) allows an [entire extension](Flatness/ExteriorBridge.lean). The growth of the accumulated polynomial factors is bounded by the [support function](Flatness/Envelope.lean) of the body. [Angular Fourier analysis](Flatness/Mode.lean) gives an integral frequency with finite weighted integral. [Strict separation](Flatness/Separation.lean) forces membership in the enlarged body. Lean permits a small box in the error term, which shrinks to zero in the [limit](Flatness/Endpoint.lean).

### 5. Consequences and lower bounds

The width calculation uses [Minkowski's theorem](Flatness/Minkowski.lean), a [difference body estimate](Flatness/Difference.lean) and a [symmetric volume product estimate](Flatness/Mahler.lean). [Simplex examples](Flatness/Examples.lean) and the [supremum and infimum arguments](Flatness/Constants.lean) give the matching lower orders. The factorial bound from [Khinchin's theorem](Flatness/Khinchin.lean) supplies an independent finiteness bound. The linear estimate comes from the projection inequality.

## Mathematical dependencies

| Source and revision notes | Use in the proof |
| --- | --- |
| [mathlib v4.32.0](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997) | Algebra, analysis, volumes, lattices and Fourier theory |
| [Catlin and CConvexGromov](vendor/catlin/README.md) | Hörmander's weighted existence theorem on pseudoconvex domains |
| [Tarski–Seidenberg](vendor/qe/README.md) | Elimination of quantifiers from real polynomial sign tests |
| [OpenAI's symmetric Mahler theorem](vendor/mahler/README.md) | The estimate $4^d/d!$ implies the $\pi^d/d!$ bound used in the paper |
| [CSLib Frontier](vendor/cslib/README.md) | Khinchin's theorem and completion of a primitive integer vector to a basis |

For the compactly supported division data, the [fixed exponent](Flatness/WeightedDivision.lean) from Catlin suffices. For the auxiliary line and the final extension, [Weighted.lean](Flatness/Weighted.lean) proves a version with $0<\epsilon\le1$. Its output weight is $(1+\lVert z\rVert^2)^{-\epsilon}$, and the input has the factor $\epsilon^{-1}(1+\lVert z\rVert^2)^{2-\epsilon}$. The last step requires arbitrarily small positive $\epsilon$.

## Verification scope

Run the [build commands](README.md#verify-the-proofs) from the repository root.

1. [Audit.lean](scripts/Audit.lean) applies the public results at explicit signatures. This matters because an additional theorem premise would be invisible to an axiom report. It also traverses the project and imported source modules, rejects axiom declarations in those modules and checks the transitive axiom dependencies of every declaration. The allowed list consists of `propext`, `Classical.choice` and `Quot.sound`. In particular, a proof using `sorryAx` fails this check.
2. [Replay.lean](scripts/Replay.lean) reads the import graph of `Flatness` and imports the external Lean and mathlib dependencies once. It then submits the project and adapted library declarations in dependency order to `Lean.Environment.replay`. The script checks that the kernel received the declarations and that the main theorems are present. It excludes compiler-generated executable recursion helpers with a matching logical definition. The logical definitions are replayed. The external library environment is taken as given.
3. [check_paper.py](scripts/check_paper.py) checks the PDF against the local build, verifies equation and statement numbering, and checks the public theorem names against the audit. Mathematical verification applies to the Lean statements. The prose and its correspondence to those statements remain open to independent review.
