# Three more seven- and eight-active count-13 slots excluded

This exact external computation concerns the rank-seven short side of
the 25-point minimum-cut-eight, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

- Seven-active slots `1-7-0-67-0` and `1-7-0-79-0`: 3,574
  rooted representatives, 99,153 canonical phases, 296,587
  lift branches, 8,587 pins and 512 direct Walsh controls.
  Each opposite-side implementation rejects all 13,004 calls.
- Eight-active slot `1-8-0-7-1`: 132 rooted representatives,
  19,400 shards, 19,800,377 lift branches, 1,788 pins and 256
  direct Walsh controls. Each opposite-side implementation
  rejects all 3,576 calls.

The [coverage ledger](m25-r7-k13-coverage-1452.tsv) records 225 of
266 exact exclusions. These are not Lean proofs or a solution of the
full open problem. The live checks passed; fresh archive replays
are pending.

Concatenate each archive's parts and base64-decode. Extract and
run `bash replay.sh` with Python 3 and a C++20 compiler.

- Seven-active gzip SHA-256:
  `f82d9f6b5da6b2c5304ca93b491d49f22b4b12f337efa745ed3b740bf7302a7a`.
- Eight-active gzip SHA-256:
  `18aa418422d8c22ea4b4f37588116f70ca5f10a705f8f4a0be2ac44fafc35221`.

Seven-active parts:

- [Part 00](m25-r7-k13-p7-q1-second-1452-part-00)

- [Part 01](m25-r7-k13-p7-q1-second-1452-part-01)

- [Part 02](m25-r7-k13-p7-q1-second-1452-part-02)

- [Part 03](m25-r7-k13-p7-q1-second-1452-part-03)

Eight-active parts:

- [Part 00](m25-r7-p8-sixth-1452-part-00)

- [Part 01](m25-r7-p8-sixth-1452-part-01)

- [Part 02](m25-r7-p8-sixth-1452-part-02)
