# Two more exact count-13 exclusions

This covers part of the rank-seven short side of the 25-point
minimum-cut-eight, affine-rank-eight, weight-136, half-distance-158 branch
of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

- Seven-active slot `1-7-1-67-0`: 12,881 rooted representatives,
  174,099 lift branches, and 6,251 pins. Both opposite-side implementations
  rejected all 6,251 quota calls.
- Six-active slot `2-6-0-7-1`: 478 rooted representatives,
  167,286 lift branches, and 13,582 pins. Both opposite-side implementations
  rejected all 13,582 quota calls.
- Each slot has 256 direct Walsh controls. Live audits passed; a fresh
  full archive replay of the reference implementation is pending.

The [coverage ledger](m25-r7-k13-coverage-1632.tsv) records 236 of 266
exact exclusions, with 30 remaining. This is not Lean verification
and does not resolve the published question.

Concatenate the ordered parts, base64-decode, and verify the gzip hash
`45f5948107955091401fb1ca9fca8b4de50076fc4005c2a2606e58602bdb7019`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.

- [m25-r7-k13-active-1632-part-00](m25-r7-k13-active-1632-part-00)
- [m25-r7-k13-active-1632-part-01](m25-r7-k13-active-1632-part-01)
- [m25-r7-k13-active-1632-part-02](m25-r7-k13-active-1632-part-02)
- [m25-r7-k13-active-1632-part-03](m25-r7-k13-active-1632-part-03)
