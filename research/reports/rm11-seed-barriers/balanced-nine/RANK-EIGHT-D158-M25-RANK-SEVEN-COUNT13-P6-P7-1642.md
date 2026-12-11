# Six more exact count-13 exclusions

These slots belong to the rank-seven short side of the 25-point
minimum-cut-eight, affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot | Rooted representatives | Lift branches | Pins | Quota tests per implementation |
|---|---:|---:|---:|---:|
| 1-7-1-79-0 | 9,520 | 190,745 | 2,823 | 5,646 |
| 2-6-0-127-1 | 65 | 2,232 | 0 | 0 |
| 2-6-0-67-1 | 479 | 167,192 | 13,588 | 13,588 |
| 2-6-1-127-1 | 130 | 1,956 | 1,088 | 3,264 |
| 2-6-2-127-1 | 87 | 1,372 | 24 | 72 |
| 2-7-0-31-0 | 694 | 62,589 | 2,615 | 5,230 |

All 27,800 quota tests were rejected in both implementations. There were
1,048 direct Walsh controls. Live audits passed; a fresh full replay of
the archived reference implementation is pending.

The [coverage ledger](m25-r7-k13-coverage-1642.tsv) records 242 of 266
exact exclusions, with 24 still open. This is not Lean verification and
does not resolve the published question.

Concatenate the ordered parts, base64-decode, and verify the gzip hash
`c530eb10a264896fc2387b4852c875cb714eab520bcf031e8e72200cfce6fef5`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.

- [m25-r7-k13-active-1642-part-00](m25-r7-k13-active-1642-part-00)
- [m25-r7-k13-active-1642-part-01](m25-r7-k13-active-1642-part-01)
- [m25-r7-k13-active-1642-part-02](m25-r7-k13-active-1642-part-02)
- [m25-r7-k13-active-1642-part-03](m25-r7-k13-active-1642-part-03)
