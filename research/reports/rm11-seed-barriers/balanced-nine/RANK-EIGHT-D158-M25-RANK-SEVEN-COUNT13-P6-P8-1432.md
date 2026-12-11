# Four more six- and eight-active count-13 slots excluded

These exact external computations concern the rank-seven short side of
the 25-point minimum-cut-eight, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

- Six-active slots `1-6-1-67-1` and `1-6-1-127-1`: 2,845
  rooted representatives, 299,939 canonical phases, 599,878
  lift branches and 7,685 pins. The audit checks 360 direct Walsh
  controls. Each opposite-side implementation rejects 7,997 calls.
- Eight-active slots `2-8-2-67-1` and `1-8-0-1-1`: 79 rooted
  representatives, 17,016 shards, 17,383,535 lift branches,
  and 7,326 pins. The audit checks 512 direct Walsh controls.
  Each opposite-side implementation rejects 7,326 calls.

The [coverage ledger](m25-r7-k13-coverage-1432.tsv) lists 218 of 266
exact exclusions and 48 open cases. These are not Lean proofs or
a solution of the full open problem. The live audits passed; fresh
archive replays are pending.

Concatenate the parts for each archive and base64-decode. Extract
and run `bash replay.sh` using Python 3 and a C++20 compiler.

- Six-active gzip SHA-256:
  `0c83a2d8b9e3efa22a756fe3da984580678ab962bebe052a978bb44200a1a87a`.
- Eight-active gzip SHA-256:
  `64a3f0c298f7c8f2f07836887c00c0f87b4faafec97434fce7a9eacde8367d8b`.

Six-active parts:

- [Part 00](m25-r7-k13-p6p7-fourth-1432-part-00)

- [Part 01](m25-r7-k13-p6p7-fourth-1432-part-01)

- [Part 02](m25-r7-k13-p6p7-fourth-1432-part-02)

- [Part 03](m25-r7-k13-p6p7-fourth-1432-part-03)

Eight-active parts:

- [Part 00](m25-r7-p8-fifth-1432-part-00)

- [Part 01](m25-r7-p8-fifth-1432-part-01)

- [Part 02](m25-r7-p8-fifth-1432-part-02)
