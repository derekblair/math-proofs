# Lean replay of the reduced Poisson geometry and rate mesh

For n ≥ 655360, 0 ≤ p ≤ 1/2, and variance at most 16384, Lean proves np ≤ 16816 by three rational refinements. The 1,071 adjoining boxes from the reduced external run cover every intensity from 1/64 to 16816. Lean checks that partition without axioms. The standalone proof also verifies the widened 9/10-budget rate mesh, including the exact 7/8 anchor and all 16 supporting tangents.

Run `lake env lean ReducedPoissonRateMesh.lean` in the pinned Lean 4.34.1 / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` environment. Checked source SHA-256 `4bb2994a7e4beb79d143eb01a3940803ca528b1089d40ffb2c171da12fa2fb52`; 37,038 bytes, exit 0. The analytic conclusions report only `propext`, `Classical.choice` and `Quot.sound`.

The reduced box inequalities were independently replayed in exact C++/GMP, not yet in Lean. This file verifies their domain and how node-budget conclusions extend in rate; it does not certify the inequalities or the full conjecture.
