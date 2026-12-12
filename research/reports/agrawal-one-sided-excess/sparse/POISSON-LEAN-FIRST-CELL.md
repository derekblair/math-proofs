# First end-to-end Lean Poisson rectangle

`bash verify-poisson-cell.sh lean -j1 --stdin` assembles the 462084-byte stream with SHA-256 `acb3be18b7dc4f79ca8fc7c6f1aa46b94acfc8b97f7208231c88cb217d053172`. It exited 0 on Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

`AgrawalIV1.tinyBoxSignedRateOne` bounds the real-valued lower and upper signed sums simultaneously for every real intensity q in [1/64,1/32], at remaining rate 1/169, with cutoff 65536. Lean verifies the endpoints, 377 contiguous count blocks, every fixed-point mode cap, clipped exponential weights, and both sums. The theorem uses only propext, Classical.choice, and Quot.sound. The partition and integer comparisons use the Lean kernel, not native evaluation.

Only this rectangle and single rate are closed here, not the full Poisson or finite binomial cover and not Agrawal IV.2.
