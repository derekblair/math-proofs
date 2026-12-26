# 6 exact count-13 exclusions

These slots belong to the rank-seven short side of the 25-point
minimum-cut-eight, affine-rank-eight, weight-136, half-distance-158 branch
of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot | Rooted representatives | Lift branches | Pins | Quota tests per implementation | Direct Walsh controls |
|---|---:|---:|---:|---:|---:|
| 3-7-1-31-0 | 3,483 | 145,688 | 5,881 | 5,881 | 256 |
| 4-6-0-127-1 | 65 | 2,316 | 0 | 0 | 0 |
| 4-6-2-127-1 | 87 | 980 | 0 | 0 | 0 |
| 4-6-4-127-1 | 12 | 10 | 0 | 0 | 0 |
| 5-6-1-127-1 | 130 | 1,578 | 0 | 0 | 0 |
| 5-6-3-127-1 | 44 | 258 | 0 | 0 | 0 |

Every listed quota test was rejected by both opposite-side implementations.
Live audits passed; fresh full reference archive replay is pending.

The [coverage ledger](m25-r7-k13-coverage-1732.tsv) records 257 of 266 exact exclusions,
with 9 remaining. This is not Lean verification and does not resolve
the published question.

Concatenate the ordered parts, base64-decode, and verify the gzip hash
`ee3e2754c97e6c0bb627ee7432208aba30d4d06978e0a15cc9906f66a927416b`. Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.

- [m25-r7-k13-active-1732-part-00](m25-r7-k13-active-1732-part-00)
- [m25-r7-k13-active-1732-part-01](m25-r7-k13-active-1732-part-01)
- [m25-r7-k13-active-1732-part-02](m25-r7-k13-active-1732-part-02)
- [m25-r7-k13-active-1732-part-03](m25-r7-k13-active-1732-part-03)
