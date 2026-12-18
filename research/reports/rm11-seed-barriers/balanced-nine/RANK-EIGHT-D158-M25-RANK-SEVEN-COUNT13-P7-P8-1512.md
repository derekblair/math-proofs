# Two more count-13 slots excluded in the rank-seven chart

This exact computation addresses part of the rank-seven short side of the
25-point minimum-cut-eight, affine-rank-eight, weight-136, half-distance-158
branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

- Eight-active slot `1-8-0-67-1`: 134 rooted representatives, 19,425
  shards, and 19,831,901 lift branches. It yielded 1,820 pins. Each of
  two opposite-side implementations rejected all 3,640 quota calls.
- Seven-active slot `1-7-1-1-0`: 15,126 rooted representatives and 29,468
  lift branches in the transcript. It yielded 4,146 pins. Each opposite-side
  implementation rejected all 4,146 quota calls.
- Each slot has 256 direct Walsh controls. The live audits passed. Both
  packages retain the reference algorithms for replay; fresh full archive
  replays are pending.

The [coverage ledger](m25-r7-k13-coverage-1512.tsv) records 228 of 266
exact exclusions. Three eight-active slots remain. These are computational
subcases, not a Lean proof or a resolution of the published problem.

Concatenate the numerically ordered parts within each bundle, base64-decode,
verify the gzip hash, extract, and run `bash replay.sh` with Python 3 and a
C++20 compiler.

## p8 bundle

Gzip SHA-256: `d57d02f1e744ba55e5e1f31a19650312345975b1607fce7908e53140d519b818`.

- [m25-r7-p8-1512-part-00](m25-r7-p8-1512-part-00)
- [m25-r7-p8-1512-part-01](m25-r7-p8-1512-part-01)
- [m25-r7-p8-1512-part-02](m25-r7-p8-1512-part-02)

## active bundle

Gzip SHA-256: `9cba8d6670b2d37b988b2a3e5711824922c0ecf733c2daf40618c587a3e2547f`.

- [m25-r7-k13-active-1512-part-00](m25-r7-k13-active-1512-part-00)
- [m25-r7-k13-active-1512-part-01](m25-r7-k13-active-1512-part-01)
- [m25-r7-k13-active-1512-part-02](m25-r7-k13-active-1512-part-02)
- [m25-r7-k13-active-1512-part-03](m25-r7-k13-active-1512-part-03)

