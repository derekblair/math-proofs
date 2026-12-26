# First 16 adaptive Poisson numerical boxes checked in Lean

From the first 16 adjoining boxes in the published adaptive cover, Lean checks that all 1,211 prepared rows match the deterministic constructor, then verifies both sums at all 17 rates. All 544 directed bounds pass. The boxes span [16/1024, 1722/1024] on the intensity axis. This is the numerical layer for those intervals, not a claim that the full adaptive cover has been formally checked.

Run `lake env lean PoissonAdaptiveFirst16.lean` with Lean 4.34.1 / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The standalone 205,661-byte source has SHA-256 `c04497db4651e7240537eccf3f5f51d6367557afd6a18d962b6d7dc340c01bda`, exited 0, and includes the checked tree evaluator. The 16 raw equalities use only `propext`; the 16 numerical cap theorems use `propext` and `Quot.sound`.

The continuous transfer of the adaptive sums and the rest of the numerical cover remain separate work. The full Lean proof of IV.2 is not finished.
