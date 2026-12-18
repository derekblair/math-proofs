# The eight-active count-13 slot 2-8-1-7-1 is excluded

This exact computation concerns the rank-seven short side of the
25-point minimum-cut-eight, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The slot has 132 rooted representatives. The audit covers 30,927
shards and 31,606,574 lift branches, extracts 9,892 pins and checks
256 by direct Walsh transform. Both opposite-side implementations
reject all 9,892 admissible quota calls.

The [coverage ledger](m25-r7-k13-coverage-1502.tsv) records 226 of 266
exact exclusions, including 23 of 27 eight-active slots. There is
no Lean proof of the full open problem. The live audit passed; a
fresh archive replay is pending.

Concatenate the archive parts and base64-decode. Gzip SHA-256:
`753fb062ab70d51b7344727cf6a41a427b81f07227489814bff8f58548d5707b`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.

- [Part 00](m25-r7-p8-seventh-1502-part-00)

- [Part 01](m25-r7-p8-seventh-1502-part-01)

- [Part 02](m25-r7-p8-seventh-1502-part-02)
