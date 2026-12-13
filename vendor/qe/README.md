# Quantifier elimination over the real numbers

[TSBridge.lean](TSBridge.lean) connects the real polynomial sign tests in the flatness proof to the [Tarski–Seidenberg implementation by Ji Ho Bae](https://github.com/jbaelaw/tarski-seidenberg-lean-20261011/tree/994053f73b57405cff423f7efb9406aa71e5b321). See the [upstream attribution](https://github.com/jbaelaw/tarski-seidenberg-lean-20261011/blob/994053f73b57405cff423f7efb9406aa71e5b321/README.md#attribution). Upstream revision `994053f73b57405cff423f7efb9406aa71e5b321` targets Lean 4.34.1.

Run `python3 vendor/qe/prepare.py` at the project root before the first Lake build. The script retrieves the pinned Git objects on demand. For an offline build, pass `--repo /path/to/existing/checkout` pointing to a repository containing that commit. The generated `TS/` and `TS.lean` are local build inputs excluded from Git. The script compares all generated files against [sources.sha256](sources.sha256) and preserves any local edits.

For Lean 4.32.0 the adaptation renames `mem_ofPred_eq` to `mem_setOf_eq` and `degree_sub_lt_left` to `degree_sub_lt`. It selects specific mathlib imports to reduce compilation overhead. All theorem statements are retained.

The interface includes polynomial preimages, polynomial images, measurability and a finite list of polynomial sign tests. [GridCells.lean](../../Flatness/GridCells.lean) specializes those tests to the integer exponential grid with real parameters.
