# Kernel-checked pointwise Gaussian comparison

The [normal-regime proof](MIDDLE-COMPACTIFICATION.md) needs a pointwise bound on each interior binomial count before it can sum the Gaussian and the corrections. This replay checks that bound for the literal binomial mass multiplied by the exponential of its exact Bernoulli KL deviance.

* `selfMode_stirling_bound` proves the interior Stirling prefactor by combining the Poisson self-mode and the monotone Stirling-sequence comparison. It needs positive success and failure counts.
* `normalWeight_left` and `normalWeight_right` prove the two normalized summand bounds at every rate b ≥ 0. With z = b t²/2 and r = t/σ, the baseline is exp(−z); the corrections are r exp(−z) and (r/12 + z r) exp(−3z/4), respectively. The right-hand correction charges the exponent and variance losses separately.
* The local KL geometry is in [NORMAL-CURVATURE-LEAN.md](NORMAL-CURVATURE-LEAN.md) and the final scalar comparison is in [NORMAL-BUDGET-LEAN.md](NORMAL-BUDGET-LEAN.md).

Replay: `bash VerifyNormalSummands.sh lake env lean --stdin` on Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The stitched input has SHA-256 `58cae807ae9a75b747b66806bab7f4488dcbdcc879e82228941c3b5df3116009`. The base tilt is from the #211 stack. All printed theorems use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The Gaussian lattice sums, the outside-window deduction, and the complete normal-regime MGF estimate are not checked by this replay.
