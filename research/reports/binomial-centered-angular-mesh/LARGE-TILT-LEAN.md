# Agrawal IV.1 for all large tilts, end-to-end in Lean

`BinomialAngularKL.agrawal_IV1_large_tilt` proves the original finite
binomial KL moment bound for **every n ≥ 1, p ∈ [0,1], and 5/6 ≤ x < 1**:

    tiltedSum(n,p,x) ≤ 2/√(1−x) − 1.

The theorem combines the literal finite-to-Poisson angular reduction
with the checked real-valued compact guard and the unbounded tail. In
the tail, one angular coordinate at least 3 forces the integer sample
size to be at least 22. The other coordinate is covered by the four
closed intervals [0,2/5], [2/5,3/5], [3/5,7/10], [7/10,4/5] and the ray
[4/5,∞). Every comparison is an exact Lean kernel check, and reflection
covers either angular coordinate. For n=1 the verification is analytic
via concavity in p and a chord of the exponential. The p=0 and p=1 cases
use the exact endpoint moments.

Replay with the pinned angular base revisions present and Mathlib on
the Lean search path:

    bash VerifyLargeTilt.sh /path/to/math-proofs lean -j1 --stdin

Stitched source SHA-256:
`9cbe2d30be68ef56143cedf1455c46e2781be41c23d06fd2510f0d9be1d27d2c`.
Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
exited zero. The printed axioms for the terminal theorem are
`propext`, `Classical.choice`, and `Quot.sound`.

This does not yet verify the full conjecture for all tilts. Sparse
middle guard certificates and the global assembly remain.
