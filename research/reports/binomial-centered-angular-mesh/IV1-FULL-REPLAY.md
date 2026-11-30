# End-to-end IV.1 replay candidate

This is the complete proposed Lean theorem for Agrawal's two-sided
binomial KL moment bound. The proof uses no additional axiom for the
finite cases: the generated arithmetic comparisons are explicit
`decide +kernel` goals, organized into adjoining finite slabs. The
terminal declaration is `BinomialAngularKL.agrawal_IV1`.

Generate the exact directed TSV as described in
[FINITE-CURVATURE-LEAN.md](FINITE-CURVATURE-LEAN.md), then run:

    bash VerifyIV1Full.sh /path/to/math-proofs finite-mixed.tsv lean -j1 --stdin

The checkout must contain the pinned angular dependency commits.
The proposed proof source is 1,109,276 bytes, SHA-256
`383fc51b04d8ef69a8ff51deeaa618c697e8ee11d4b30a699681b322fd5af50f`.

**Status: full kernel replay in progress.** The preceding conditional
assembly is verified. The new mixed checker has also verified the
215 intensity intervals through sample size 18 and eight intervals
in the 1,460–1,581 slab. The remaining numerical comparisons and
terminal unconditional theorem have not yet completed joint Lean
replay. This draft does not claim a fully verified solve or priority.
