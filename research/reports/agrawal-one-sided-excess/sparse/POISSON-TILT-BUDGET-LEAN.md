# Exact signed-Poisson tangent budgets

The cached Poisson computation uses 17 residual-rate nodes. The passage to a continuous interval requires a common tangent at both adjacent endpoints, not simply comparison to the target at each node. This standalone Lean replay verifies the rational pivot check for all 16 adjacent pairs (32 comparisons). It verifies both the floor of 1/16 needed for the far-tail budget and the exact conversion of the capped Poisson sum to a binomial node allowance.

Lean 4.34.1 / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`:
run `lake env lean PoissonTiltBudget.lean`. The verified stdin source hash was `3d3250ffbab97e31c86eb464df2d409393d0054ab15ebe7166becf88b2291724` (4,477 bytes, exit 0). The kernel checks the integer tangent table. `signedTiltPivots_checked` uses only `propext`; the three printed analytic theorems use only `propext`, `Classical.choice` and `Quot.sound`.

This certifies the tangent budgets, not the signed Poisson sum at all intensities or the full IV.2 theorem. The 1,847-box Poisson numerical census and the finite-binomial census still need complete Lean replays.
