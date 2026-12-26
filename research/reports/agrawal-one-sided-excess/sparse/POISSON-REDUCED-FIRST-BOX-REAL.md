# First reduced Poisson box, including the real inequality

Lean theorem `AgrawalIV1.signedPoissonReducedFirstBox` checks both signed truncated Poisson excesses for every real q in [1/64, 1/32] and every one of the 17 listed residual rates. It composes the checked raw rows and the signed rectangle estimate with the exact comparison to both rate caps. The balanced-tree evaluator is proved extensionally equal to the original prepared-row evaluator for any input rows, not just for this example.

Replay using `bash verify-poisson-reduced-first-box-real.sh lean -j1 --stdin` in Lean 4.34.1 / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. This 609,669-byte source exited 0 and has SHA-256 `733d2c0d1bb0f7f8ee451ce2aaf5bb7c141b351bf5840e487de1f907098bcdee`. The real theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

This is the first of 1,071 adjoining intervals in the reduced large-sample route. It is not a full numerical recheck or an unrestricted Lean proof of Agrawal IV.2.
