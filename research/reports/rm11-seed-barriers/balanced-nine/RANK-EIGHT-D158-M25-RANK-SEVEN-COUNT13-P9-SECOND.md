# Fourteen more nine-active-point count-13 slots excluded

Exact external computation excludes 14 more slots in the rank-seven
short side of the 25-point minimum-cut-eight, affine-rank-eight,
weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The selected slots have 53 rooted representatives. The audit checks
11,270 shards and 11,516,836 lift branches, extracts 9,191 pins, and
performs 2,549 direct Walsh controls. An independent quota recount
matches both opposite-side implementations: 11,342 calls per mode,
zero live pins. The archive records each selected slot, its exact
audit, and the hashes of its rooted record and lift seals.

This brings the coverage to 27 of 42 nine-active slots and 98 of 266
count-13 representatives. The [previous batch](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P9-FIRST.md)
contains the direct quartet enumeration and the first 13 exclusions.
These are exact external computations, not Lean proofs or a solution
of the full open problem.

Concatenate the archive parts in order and base64-decode.
Gzip SHA-256: `532eb3769d7fbc8843b6edecaf62c1dc5bff4ffa314a5917a270eb57f6f3fcb4`.
Extract and run `bash replay.sh` using Python 3 and a C++20 compiler.
The live checks passed; the full fresh replay of this batch is pending.

- [Part 00](m25-r7-k13-p9-second-1302-part-00)

- [Part 01](m25-r7-k13-p9-second-1302-part-01)

- [Part 02](m25-r7-k13-p9-second-1302-part-02)
