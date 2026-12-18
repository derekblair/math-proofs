# 4 exact count-13 exclusions

These slots belong to the rank-seven short side of the 25-point
minimum-cut-eight, affine-rank-eight, weight-136, half-distance-158 branch
of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot | Rooted representatives | Lift branches | Pins | Quota tests per implementation | Direct Walsh controls |
|---|---:|---:|---:|---:|---:|
| 2-7-2-79-0 | 18,284 | 195,147 | 4,304 | 4,304 | 256 |
| 3-6-1-127-1 | 130 | 4,034 | 0 | 0 | 0 |
| 4-6-1-127-1 | 130 | 3,308 | 0 | 0 | 0 |
| 5-6-0-127-1 | 65 | 0 | 0 | 0 | 0 |

Every listed quota test was rejected by both opposite-side implementations.
Live audits passed; fresh full reference archive replay is pending.

The [coverage ledger](m25-r7-k13-coverage-1802.tsv) records 262 of 266 exact exclusions,
with 4 remaining. This is not Lean verification and does not resolve
the published question.

Concatenate the ordered parts, base64-decode, and verify the gzip hash
`2487ef6aa7f36c6928144496560cf86397e263db05736168931d72da07694a23`. Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.

- [m25-r7-k13-active-1802-part-00](m25-r7-k13-active-1802-part-00)
- [m25-r7-k13-active-1802-part-01](m25-r7-k13-active-1802-part-01)
- [m25-r7-k13-active-1802-part-02](m25-r7-k13-active-1802-part-02)
- [m25-r7-k13-active-1802-part-03](m25-r7-k13-active-1802-part-03)
