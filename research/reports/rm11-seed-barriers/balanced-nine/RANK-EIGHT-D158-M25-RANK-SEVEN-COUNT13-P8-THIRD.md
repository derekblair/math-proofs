# The eight-active count-13 slot 2-8-2-7-1 is excluded

This is an exact external result for one slot in the rank-seven short
side of the 25-point minimum-cut-eight, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The computation covers 33 rooted representatives, 9,415 shards and
9,623,221 lift branches. The audit extracts 6,870 pins, checks 256 direct
Walsh transforms and independently recounts the admissible quotas.
Both opposite-side implementations reject all 6,870 calls each.

The earlier [eight-active batches](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P8-SECOND.md)
and this one exclude 17 out of 27 eight-active slots. The
[complete coverage ledger](m25-r7-k13-coverage-1412.tsv) identifies
the exact evidence for each of 209 exclusions and the 57 open
representatives. This is not Lean verification or a solution of the
full open problem.

Concatenate the archive parts and base64-decode. Gzip SHA-256:
`d98a4e8e3a6e01cd08dda964dd828856ab31b98232d501f4aff5f112ca2f890a`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live checks passed; a fresh archive replay is pending.

- [Part 00](m25-r7-k13-p8-third-1412-part-00)

- [Part 01](m25-r7-k13-p8-third-1412-part-01)

- [Part 02](m25-r7-k13-p8-third-1412-part-02)
