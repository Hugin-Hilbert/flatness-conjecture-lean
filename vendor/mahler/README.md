# Symmetric Mahler inequality

The source is [openai/math, revision `0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Analysis/Mahler), distributed under the [Apache License 2.0](LICENSE). This directory contains exactly the 229 Lean files reachable from [`OAI.Analysis.Mahler.MainTheorem`](OAI/Analysis/Mahler/MainTheorem.lean) through imports within that project. The proof used is `OAI.SymmetricMahler.symmetric_mahler`. The upstream comparator challenge is excluded.

Upstream targets Lean 4.34.1 and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Here 203 files are byte-identical to the pinned originals. The other 26 carry a modification notice for the port to Lean and mathlib 4.32.0. The changes update the real-number import, set membership and restriction names, conditional rewrites, and proofs affected by the behavior of `convert` and `simp`. The theorem and polar definition are unchanged.

The project checks the proof with `make check` and `make replay`. The adapter is [Flatness/Mahler.lean](../../Flatness/Mahler.lean).
