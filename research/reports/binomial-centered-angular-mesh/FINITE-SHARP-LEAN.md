# Sharper finite sparse certificate for Agrawal IV.1

The admissible intensity (q=np) is bounded by (N/2) and 800 on the
sample-size slab (L\le n\le N). For (L\ge1600), the lower size bound
also gives (q(1-q/L)\le400) and (q\le L/2). Solving the quadratic,
and rounding its square root down, gives a sharper certified upper
endpoint on the 1/1024 lattice. Lean verifies this exact integer-real
transfer (`finiteSharpCap_sound`).

Lean also verifies that computing the three rate numerators together
is extensionally the same as the three independent grouped checks.
The terminal theorem `agrawal_IV1_sparse_finite_of_sharp_slabs` still
takes the slab predicates as inputs.

    bash VerifyFiniteSharp.sh lean -j1 --stdin

The proof-only replay exited zero on Lean 4.34.1 with mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`; the exact input hash is
`c1a46efd66008f51f8e8396f84aebf2285aee65bd70d4815cba3457acc0b9736`.
The terminal theorem uses only the standard axioms.

The regenerated external integer certificate has 76 adjoining size
slabs, 24,201 intensity intervals and 72,603 strict comparisons, with
depth at most 14. Its exact TSV hash is
`07ac6337a6b89397d1b5ac31358e759476b07c2df917562d9159674cf744c3a3`.

    g++ -O3 -std=c++20 finite-sharp-cover.cpp -lgmpxx -lgmp -o /tmp/finite-sharp-cover
    python3 replay-finite-sharp.py /tmp/finite-sharp-cover 128 12 6 > finite-sharp.tsv

The external computation is not accepted as a Lean premise.
`emit-finite-sharp-lean.py` emits kernel-checkable candidates from the
endpoint list; the full finite replay is still pending. The conjecture
is not yet fully Lean-verified.
