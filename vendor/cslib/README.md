# Khinchin's flatness theorem

Source files from [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier/tree/9d6cdf5ea35746351b2775315c01bf2a1cda3d66) at revision `9d6cdf5ea35746351b2775315c01bf2a1cda3d66` are distributed under the [Apache License 2.0](LICENSE). The upstream [NOTICE](NOTICE) is included. The repository used Lean 4.37.0-rc2. Both files here were adapted to 4.32.0.

- [Minimum.lean](CslibFrontier/Foundations/Analysis/Lattice/Minimum.lean) retains Karn Seth's two Minkowski lemmas for the supremum norm bound. Unused material on successive minima and Euclidean balls has been omitted.
- [Flatness.lean](CslibFrontier/Foundations/Geometry/Flatness.lean) retains Edward Lockhart's proof of `Cslib.Geometry.khinchin_flatness`. The port uses mathlib's determinant and injectivity lemmas for 4.32.0, expands four uses of `sum_ring` into ordinary finite-sum rewrites and ring identities, and exposes the primitive-vector and unimodular-completion lemmas for use in [IntegerWidth.lean](../../Flatness/IntegerWidth.lean).

The port uses ordinary imports and the mathlib dependency of the enclosing package. The original statement of `khinchin_flatness` and the function `flatnessConst` are unchanged.
