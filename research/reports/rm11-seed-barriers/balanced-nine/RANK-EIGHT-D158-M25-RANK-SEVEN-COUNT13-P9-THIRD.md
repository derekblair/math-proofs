# Eleven more nine-active-point count-13 slots excluded

The exact external checks cover 11 more slots in the rank-seven short
side of the 25-point minimum-cut-eight, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

This batch covers 73 rooted representatives, 20,331 shards and
20,780,787 lift branches. The audit extracts 11,674 local pins,
checks 2,446 by direct Walsh transforms and independently recounts
admissible quotas. Both opposite-side implementations reject all
14,720 calls. Exact slot keys, audit records and lift hashes are
in the archive under `expected/`.

The [previous nine-active batch](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P9-SECOND.md)
and this batch cover 38 of 42 nine-active slots. Including the
[zero-, two- and three-active exclusions](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P0-P2-P3.md),
125 of 266 count-13 representatives are excluded. This is exact external
computation, not a Lean proof or a solution of the full open problem.

Concatenate the archive parts in order and base64-decode.
Gzip SHA-256: `0905c7cf2ca0184a645bfdd097fcdff98e2570d57e6dad88d559b40cda64091f`.
Extract and run `bash replay.sh` using Python 3 and a C++20 compiler.
Live search and audits passed; a fresh archive replay is pending.

- [Part 00](m25-r7-k13-p9-third-1312-part-00)

- [Part 01](m25-r7-k13-p9-third-1312-part-01)

- [Part 02](m25-r7-k13-p9-third-1312-part-02)
