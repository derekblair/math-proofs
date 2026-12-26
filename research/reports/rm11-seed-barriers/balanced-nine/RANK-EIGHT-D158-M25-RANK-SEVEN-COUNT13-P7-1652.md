# Four more seven-active count-13 slots excluded

These slots belong to the rank-seven short side of the 25-point
minimum-cut-eight, affine-rank-eight, weight-136, half-distance-158 branch
of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot | Rooted representatives | Lift branches | Pins | Quota tests per implementation |
|---|---:|---:|---:|---:|
| 2-7-0-1-0 | 2,088 | 18,599 | 5,154 | 5,154 |
| 2-7-0-64-0 | 411 | 6,124 | 1,698 | 1,698 |
| 2-7-0-79-0 | 1,897 | 187,602 | 7,863 | 15,726 |
| 2-7-1-31-0 | 3,483 | 187,916 | 4,984 | 4,984 |

Both opposite-side implementations rejected all 27,562 quota tests.
There were 1,024 direct Walsh controls. Live audits passed; a fresh full
archive replay of the reference implementation is pending.

The [coverage ledger](m25-r7-k13-coverage-1652.tsv) records 246 of 266
exact exclusions, with 20 remaining. This is not Lean verification and
does not resolve the published question.

Concatenate the ordered parts, base64-decode, and verify the gzip hash
`8991268f03db14e508c596fff2715055f3c632bf1b20ca5f9f9f5ce4d9f7eb79`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.

- [m25-r7-k13-active-1652-part-00](m25-r7-k13-active-1652-part-00)
- [m25-r7-k13-active-1652-part-01](m25-r7-k13-active-1652-part-01)
- [m25-r7-k13-active-1652-part-02](m25-r7-k13-active-1652-part-02)
- [m25-r7-k13-active-1652-part-03](m25-r7-k13-active-1652-part-03)
