# End-to-end Lean proof of the high-variance branch

`AgrawalIV1.agrawal_IV1_normal` proves the literal two-sided binomial KL moment bound from Conjecture IV.1 whenever `sqrt(n p (1-p)) ≥ 20` and `1/8 ≤ x ≤ 5/6`. It does not restrict the sample size or assume any rational certificate beyond the closed Lean scalar theorems. It reflects p > 1/2 by complementing the actual counts.

The proof partitions the exact binomial sum. The inner window uses the upper bound on each tilted mass and the single-rate Gaussian baseline plus three nonnegative correction sums on the entire shifted lattice. The complement is contained in the event with deviance at least `n p (1-p)/24`, so the exact finite-binomial Chernoff tilt bound applies. The scalar budget yields the claimed target.

Replay: `bash VerifyNormalAssemble.sh lake env lean --stdin`. Uses Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The checked stitched stream has SHA-256 `2a1ab989c14cd4d23cd94cfa1366d84c777809cecfc07e1bcb08b24da3b0ac73`. The final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

This closes the high-variance middle branch in Lean, not the full conjecture. Low variance still needs complete kernel verification of the guards. The small-tilt and sharper large-tilt branches still need full formalization; the one-sided statement is a separate problem.
