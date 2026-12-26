# Two more exact count-13 exclusions

This concerns the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

- Eight-active slot `2-8-0-67-1`: 169 rooted representatives, 23,474
  shards and 23,948,691 lift branches. The audit yielded 3,098 pins.
  Each opposite-side implementation rejected all 3,098 quota calls.
- Seven-active slot `1-7-1-7-0`: 13,426 rooted representatives and 174,026
  lift branches. The audit yielded 6,258 pins. Each opposite-side
  implementation rejected all 6,258 quota calls.
- Each slot has 256 direct Walsh controls. Live audits passed. The packages
  preserve the reference algorithms; fresh full archive replays are pending.

The [coverage ledger](m25-r7-k13-coverage-1552.tsv) records 231 of 266
exact exclusions, including 26 of 27 eight-active slots. This is not
Lean verification and does not resolve the published question.

Concatenate the numbered parts within each bundle, base64-decode, verify
the gzip hash, extract, and run `bash replay.sh` with Python 3 and a
C++20 compiler.

## p8 bundle

Gzip SHA-256: `73f0be5147b56a7712d19f2fdb68de900fb83c464d49498ccb99d88c23591f2b`.

- [m25-r7-p8-1552-part-00](m25-r7-p8-1552-part-00)
- [m25-r7-p8-1552-part-01](m25-r7-p8-1552-part-01)
- [m25-r7-p8-1552-part-02](m25-r7-p8-1552-part-02)
- [m25-r7-p8-1552-part-03](m25-r7-p8-1552-part-03)

## active bundle

Gzip SHA-256: `b2808c9aa864b653a6d3a0aeeac0d681cce0cb93f3e123b8af509c5f2618b0bd`.

- [m25-r7-k13-active-1552-part-00](m25-r7-k13-active-1552-part-00)
- [m25-r7-k13-active-1552-part-01](m25-r7-k13-active-1552-part-01)
- [m25-r7-k13-active-1552-part-02](m25-r7-k13-active-1552-part-02)
- [m25-r7-k13-active-1552-part-03](m25-r7-k13-active-1552-part-03)

