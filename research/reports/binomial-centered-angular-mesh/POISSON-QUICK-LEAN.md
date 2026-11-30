# Poisson row bound without repeated logarithms or factorial sums

The grouped large-sample sparse reduction now has a cheaper executable
certificate. Three odd terms in the atanh expansion give a directed
lower deviance. Below the mean, multiplying the directed geometric
remainder by its coefficient cancels the factor 1−q, so the bound is
well behaved near count zero, which is handled exactly. For k ≥ 8, the
upper self-mode mass uses Stirling and a rounded integer square root.
The smaller count cases keep their original bound. The exponential
index is rounded down to a multiple of eight.

Lean verifies all three directed approximations and
`large_n_sparse_of_poisson_fast_blocked`, a reduction to the remaining
integer predicate `PoissonFastBlockedGuard`. The exact external check
passes all 2,718 comparisons on 97,437 count blocks with margin at
least 0.004789. That finite predicate itself is not yet kernel-verified.

    bash VerifyPoissonQuick.sh lean -j1 --stdin
    python3 replay-poisson-quick.py

Stitched SHA-256:
`4c2a21381b88f30c10389eaac5fce734c5413583a10e2c0fe97c78c40b2eae15`.
Lean 4.34.1 / Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 exited zero;
the reduced branch depends only on standard axioms.
