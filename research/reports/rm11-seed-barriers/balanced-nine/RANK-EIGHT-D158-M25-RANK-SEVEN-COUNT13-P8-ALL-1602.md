# All eight-active count-13 slots are excluded

This covers the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

- Last eight-active slot `2-8-0-7-1`: 186 rooted representatives,
  23,479 shards and 23,954,625 lift branches. Both opposite-side
  implementations rejected all 3,098 quota calls. There were 256 direct
  Walsh controls.
- Seven-active slots `1-7-1-31-0` and `1-7-1-64-0`: 6,311 rooted
  representatives and 73,167 lift branches total. Both opposite-side
  implementations rejected all 3,450 quota calls from 2,508 pins.
  There were 512 direct Walsh controls.
- Live audits passed. Fresh full reference archive replays are pending.
  Together with the earlier five independently empty slots and 21 audited
  slots, the eight-active chart is exhausted.

The [coverage ledger](m25-r7-k13-coverage-1602.tsv) records 234 of 266
exact exclusions; all 32 remaining slots are six- or seven-active. This
is not Lean verification or a resolution of the published question.

Concatenate the numbered parts within each bundle, base64-decode, verify
the gzip hash, extract, and run `bash replay.sh` with Python 3 and a
C++20 compiler.

## p8 bundle

Gzip SHA-256: `c335e0185db9346256d1c79cf29ce6f1268e72f92dcedf9dc45d7383a22118a1`.

- [m25-r7-p8-1602-part-00](m25-r7-p8-1602-part-00)
- [m25-r7-p8-1602-part-01](m25-r7-p8-1602-part-01)
- [m25-r7-p8-1602-part-02](m25-r7-p8-1602-part-02)
- [m25-r7-p8-1602-part-03](m25-r7-p8-1602-part-03)

## active bundle

Gzip SHA-256: `cce0522e199b5e90e2de5651a1078293cab7b66f73ba2abfbf50cf9f24f51db3`.

- [m25-r7-k13-active-1602-part-00](m25-r7-k13-active-1602-part-00)
- [m25-r7-k13-active-1602-part-01](m25-r7-k13-active-1602-part-01)
- [m25-r7-k13-active-1602-part-02](m25-r7-k13-active-1602-part-02)
- [m25-r7-k13-active-1602-part-03](m25-r7-k13-active-1602-part-03)

