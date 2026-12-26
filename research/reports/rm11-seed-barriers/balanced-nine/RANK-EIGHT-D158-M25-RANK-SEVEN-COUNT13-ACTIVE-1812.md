# 4 exact count-13 exclusions

These slots belong to the rank-seven short side of the 25-point
minimum-cut-eight, affine-rank-eight, weight-136, half-distance-158 branch
of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot | Rooted representatives | Lift branches | Pins | Quota tests per implementation | Direct Walsh controls |
|---|---:|---:|---:|---:|---:|
| 3-6-3-127-1 | 44 | 220 | 0 | 0 | 0 |
| 3-7-1-79-0 | 9,520 | 436,981 | 17,540 | 17,540 | 256 |
| 4-6-3-127-1 | 44 | 134 | 32 | 32 | 32 |
| 5-6-2-127-1 | 87 | 1,050 | 0 | 0 | 0 |

Every listed quota test was rejected by both opposite-side implementations.
Live audits passed; fresh full reference archive replay is pending.

The [coverage ledger](m25-r7-k13-coverage-1812.tsv) records 266 of 266 exact exclusions,
with 0 remaining. This is not Lean verification and does not resolve
the published question.

Concatenate the ordered parts, base64-decode, and verify the gzip hash
`f7652d20a2c3e0cb21849634d1d2af01d41406137ac52025a5b6bd27c9bdc871`. Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.

- [m25-r7-k13-active-1812-part-00](m25-r7-k13-active-1812-part-00)
- [m25-r7-k13-active-1812-part-01](m25-r7-k13-active-1812-part-01)
- [m25-r7-k13-active-1812-part-02](m25-r7-k13-active-1812-part-02)
- [m25-r7-k13-active-1812-part-03](m25-r7-k13-active-1812-part-03)

## Count-13 coverage audit

The final ledger has 266 distinct keys, exactly the 266 normalized keys in
the independent source census, all assigned an evidence report. Along with
the previously excluded feasible correction counts 5, 7, 9, 11, 15, and 17,
this closes the rank-seven short-side chart of this specific 25-point
branch by exact computation. Rank-six charts and the general question
remain open. This is not a Lean proof.
