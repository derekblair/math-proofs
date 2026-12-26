# Lean raw Poisson deviance intervals

`bash verify-poisson-deviance.sh lean -j1 --stdin` builds the 419978-byte source with SHA-256 `6971662236146f00b9449e2b8a0af474d4fc00affd92d274dd1db6022ba8d92f`. It exited 0 on Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

`AgrawalIV1.signedPoissonRaw_sound` proves the exact fixed-point interval for each integer count and each positive intensity tick. It covers zero count, equality, both orders of count versus intensity, and directed center and remainder rounding. `AgrawalIV1.signedGridBlock_clipped_sound` checks the saturation at 2^63, the Stirling square guard controls mode envelopes, and integer count-block multiplicities are exact. Each analytic theorem uses only standard axioms. Six regression cases, including a raw upper endpoint above the saturation threshold, were checked by `decide +kernel`.

The complete numerical cover and unrestricted theorem are not yet Lean-verified.
