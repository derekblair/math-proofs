# Lean-checked Gaussian and unimodal lattice sums

The [normal-regime proof](MIDDLE-COMPACTIFICATION.md) has two distinct lattice estimates. These files verify the two summation mechanisms on arbitrary finite shifted lattices.

* `NormalMidpoint.lean` checks a midpoint rule with a telescoping derivative-variation budget. In a cell of width h, compare the integrand with two affine minorants through its midpoint. The midpoint tangent contributes zero error, leaving h²/8 times the variation budget of the two half-cells. The variation function telescopes along the grid. For the ordinary two-sided Gaussian its slope increases, decreases, then increases; its entire variation is bounded by 4 sqrt(b). The resulting normalized estimate is exactly the baseline term 1 + b h²/5 used in the written proof.
* `NormalUnimodal.lean` checks the integral-plus-peak inequality for a nonnegative integrable unimodal function. The proof keeps one sampled value and charges the lesser of that value and the next sample to the next interval. The endpoint-minimum property gives the required comparison across the whole interval, even when it crosses the mode.

Replay independently with `lake env lean NormalMidpoint.lean` and `lake env lean NormalUnimodal.lean` on Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Source hashes are in `SHA256-IV1`; the printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`. These files do not yet compute the three correction integrals and peaks, handle the split-rate Gaussian, or assemble the high-variance MGF theorem.
