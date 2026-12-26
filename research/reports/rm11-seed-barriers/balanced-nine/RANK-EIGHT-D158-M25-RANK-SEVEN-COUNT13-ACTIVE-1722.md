# 4 exact count-13 exclusions

These slots belong to the rank-seven short side of the 25-point
minimum-cut-eight, affine-rank-eight, weight-136, half-distance-158 branch
of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot | Rooted representatives | Lift branches | Pins | Quota tests per implementation | Direct Walsh controls |
|---|---:|---:|---:|---:|---:|
| 2-7-2-31-0 | 6,560 | 65,108 | 1,429 | 1,429 | 256 |
| 3-6-0-127-1 | 65 | 5,124 | 0 | 0 | 0 |
| 3-6-2-127-1 | 87 | 844 | 392 | 784 | 256 |
| 3-7-0-31-0 | 694 | 31,956 | 1,368 | 1,368 | 256 |

Every listed quota test was rejected by both opposite-side implementations.
Live audits passed; fresh full reference archive replay is pending.

The [coverage ledger](m25-r7-k13-coverage-1722.tsv) records 251 of 266 exact exclusions,
with 15 remaining. This is not Lean verification and does not resolve
the published question.

Concatenate the ordered parts, base64-decode, and verify the gzip hash
`ad4e5b83b400e172012956813786f39db953228ef1d7b54c127d13a252ca781f`. Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.

- [m25-r7-k13-active-1722-part-00](m25-r7-k13-active-1722-part-00)
- [m25-r7-k13-active-1722-part-01](m25-r7-k13-active-1722-part-01)
- [m25-r7-k13-active-1722-part-02](m25-r7-k13-active-1722-part-02)
- [m25-r7-k13-active-1722-part-03](m25-r7-k13-active-1722-part-03)
