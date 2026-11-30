# Large-sample sparse middle branch, verified end to end

`AgrawalIV1.agrawal_IV1_large_n_sparse` proves the literal binomial KL
moment bound, with no numerical premise, for n ≥ 55,000,
0 < p ≤ 1/2, np(1−p) ≤ 400, and 1/6 ≤ a=1−x ≤ 7/8.

The integer-only deviance bound uses one division per count block.
Lean checks all 2,718 comparisons across 906 intensity cells using
57 separate `decide +kernel` batches, then covers the entire continuous
region through the formal Poisson transfer and the secant bounds.
The external audit independently compares the integer and rational
deviance values on every count block where they are used.

    bash VerifyPoissonIntCensus.sh lean -j1 --stdin
    python3 replay-poisson-int.py

The stitched input SHA-256 is
`9460603c8db4a618cbe811bc6e800da59601f0f2139491607021cdb44f917ac4`.
Lean 4.34.1 / Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 exited
zero. The final theorem uses only propext, Classical.choice and
Quot.sound. No native_decide or custom axioms.

The finite low-variance middle branch below n=55,000 and assembly of
all tilt ranges are still required for the full conjecture.
