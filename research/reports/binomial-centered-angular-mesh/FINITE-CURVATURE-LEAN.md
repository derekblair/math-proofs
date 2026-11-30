# Curvature reduces the finite sparse certificate to 5,732 intervals

On an intensity interval with a positive lower endpoint, the grouped
first count moment and the grouped mass bound give a lower bound on
the second derivative of the tilted head. The tilted head lies below
its endpoint chord plus a quadratic correction. The correction is
rounded upward using two natural-integer divisions. Near zero the
verifier can use the earlier, pointwise clamp instead.

Lean verifies the derivatives, convexity and chord arguments, the
directed arithmetic for both moments, the three rate comparisons
as a sound interval-checking procedure, and the complete
sample-size reduction conditional on the checked route predicates.
The main conditional theorem is
`AgrawalIV1.agrawal_IV1_sparse_finite_of_mixed_slabs`.

    bash VerifyFiniteCurvature.sh lean -j1 --stdin

The exact input SHA-256 is
`5ac9a5eb9ee173ac615837d5be28a81953d243b4562c7009f873e831b0b982a0`.
Lean 4.34.1 with mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` exited zero; the
terminal theorem uses only the standard axioms.

Generate the external exact certificate:

    g++ -O3 -std=c++20 finite-curvature-cover.cpp -lgmpxx -lgmp -o /tmp/finite-curvature-cover
    python3 replay-finite-curvature.py /tmp/finite-curvature-cover 128 12 6 > finite-mixed.tsv
    python3 emit-finite-mixed-lean.py finite-mixed.tsv > finite-mixed.lean

The 76 sample-size slabs have 5,732 intervals, with 5,579 curved
checks and 153 clamp checks. All 17,196 rate bounds pass strictly in
exact external arithmetic. The directed TSV hash (including the
method column and summary line) is
`ed4b189a11deee396cb9f851d30dd5d475e829003304ed586bc7230f87fb98e8`.

The generated file is a Lean proof candidate, not a trusted
axiom or a substitute for the kernel. The full finite certificate
and the unconditional theorem have not yet passed a joint replay.
