# The Flatness Conjecture and the Subspace Flatness Conjecture in Lean 4

[Read the paper (PDF)](paper/flatness-order.pdf) · [LaTeX source](paper/flatness-order.tex) · [Main theorems](Flatness/Elementary.lean) · [Proof guide](FORMALIZATION.md)

This repository proves the linear bound for **lattice width** and the logarithmic bound for the **covering radius** in terms of the Kannan–Lovász projection bound. Both follow from one inequality that keeps track of the dimension of each projection. The Lean theorems have no unproved analytic or geometric premises.

| Problem | Order of growth | Explicit bounds for $n\ge 1$ |
| --- | --- | --- |
| Subspace Flatness Conjecture (Kannan–Lovász) | $C_{\mathrm{KL}}(n)=\Theta(\log(2n))$ | $H_n\le C_{\mathrm{KL}}(n)\le 3e^3H_n$ |
| Classical Flatness Conjecture | $\mathrm{Flt}(n)=\Theta(n)$ | $n\le \mathrm{Flt}(n)\le (24e^2/\pi)n$ |

Here $H_n=\sum_{i=1}^n 1/i$. The statements apply to every full-rank lattice $\Lambda$ in Euclidean space and every compact convex body $K$ with nonempty interior. Central symmetry is unnecessary.

## The projection inequality

Write $\mu(\Lambda,K)$ for the least dilation $r$ such that $\Lambda+rK$ covers space. For each nonzero subspace $W$ for which the orthogonal projection $\Pi_W\Lambda$ is a lattice, put

$$
R_W=\left(\frac{\det(\Pi_W\Lambda)}{\mathrm{Vol}_{\dim W}(\Pi_W K)}\right)^{1/\dim W},
\qquad R_d=\sup_{\dim W=d}R_W,\qquad R_*=\sup_W R_W.
$$

The determinant denotes covolume in $W$. Theorem 1 of [*Two flatness bounds by Euclidean estimates*](paper/flatness-order.pdf) gives

$$
R_*\le\mu(\Lambda,K)\le 3e^2\sum_{i=1}^n\max_{i\le d\le n}\frac{R_d}{(d!)^{1/d}}.
$$

* The subspace flatness constant $C_{\mathrm{KL}}(n)$ is the supremum of $\mu/R_{\ast}$. Each summand is at most $eR_{\ast}/i$.
* The flatness constant $\mathrm{Flt}(n)$ is the supremum of the minimum width in a nonzero dual lattice direction, over bodies whose **interior** contains no lattice point. Each summand is at most $8/(\pi w_\Lambda(K))$, and such a body has $\mu\ge1$.

The notation follows [Letwin, Reis and Rothvoss](https://arxiv.org/pdf/2610.29238v2#page=4). For the logarithmic formulation and the connection with integer programming, see [Reis and Rothvoss, Conjecture 1](https://arxiv.org/pdf/2303.14605v5#page=3). The results here are geometric existence theorems.

## Verify the proofs

With Git, Python 3, GNU Make and [elan](https://github.com/leanprover/elan) installed, run

```sh
git clone https://github.com/Hugin-Hilbert/flatness-conjecture-lean.git
cd flatness-conjecture-lean
make prepare
lake exe cache get
make check
make replay
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and mathlib to 4.32.0. The first build needs network access and can take substantial time. The Makefile defaults to three Lean threads. On a memory-constrained machine, run `LEAN_NUM_THREADS=1 make check`.

* `make prepare` fetches the pinned [real quantifier elimination sources](vendor/qe/README.md) and verifies their hashes.
* `make check` builds `Flatness` and runs the [axiom and signature audit](scripts/Audit.lean). It rejects new axioms and any dependency outside `propext`, `Classical.choice` and `Quot.sound`.
* `make replay` [replays the proof modules](scripts/Replay.lean) in the Lean kernel over their external library imports. The [proof guide](FORMALIZATION.md#verification-scope) explains the scope of these checks.
* `make check-paper` builds and checks the paper separately. It requires `latexmk`, pdfLaTeX with the Palatino fonts, and `pdftotext`.

To inspect the public statements in Lean, use

```lean
import Flatness

#check Flatness.LRR.rank
#check Flatness.LRR.constants
#check Flatness.LRR.growth
#print axioms Flatness.LRR.growth
```

## Status and credits

The paper is a research draft awaiting independent review. AI assistance was used in the mathematical development, formalization and writing. The [proof guide](FORMALIZATION.md) explains where the formal proof takes a different route from the paper.

The project builds on [mathlib](https://github.com/leanprover-community/mathlib4), [OpenAI's symmetric Mahler proof](vendor/mahler/README.md), [Catlin and CConvexGromov](vendor/catlin/README.md), [CSLib Frontier](vendor/cslib/README.md) and [Ji Ho Bae's Tarski–Seidenberg proof](vendor/qe/README.md). The linked notes document the revisions, adaptations and upstream notices.
