# Five more six- and eight-active count-13 slots excluded

The scope is the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
Slot keys and per-slot receipts are in the two archives.

- Three six-active slots: 4,750 rooted representatives, 415,575
  canonical phases, 831,150 lift branches and 15,546 local pins.
  The audit checks 768 direct Walsh controls. Both opposite-side
  implementations reject all 15,546 calls each.
- Two eight-active slots: 68 rooted representatives, 16,271 shards,
  16,622,667 lift branches and 2,342 local pins. The audit checks
  512 direct Walsh controls. Both opposite-side implementations
  reject all 4,964 calls each.

The [coverage ledger](m25-r7-k13-coverage-1422.tsv) records 214 of
266 exact exclusions and 52 open cases. This does not establish a
Lean proof or solve the full open problem. Both live audits passed;
fresh archive replays are pending.

For each archive, concatenate its parts in order and base64-decode;
extract and run `bash replay.sh` using Python 3 and a C++20 compiler.
The active-side archive regenerates the evidence with the reference
phase checker.

- Six-active gzip SHA-256:
  `11de0b3cc301070db92d7dd57f4f150f8e1b23660995235e4537239815de65a1`.
- Eight-active gzip SHA-256:
  `feae5c8545dfb32287de35ae683fc76ffe7ca6ad4c97afdb56e1a969a06fa19d`.

Six-active parts:

- [Part 00](m25-r7-k13-p6p7-third-1422-part-00)

- [Part 01](m25-r7-k13-p6p7-third-1422-part-01)

- [Part 02](m25-r7-k13-p6p7-third-1422-part-02)

- [Part 03](m25-r7-k13-p6p7-third-1422-part-03)

Eight-active parts:

- [Part 00](m25-r7-p8-fourth-1422-part-00)

- [Part 01](m25-r7-p8-fourth-1422-part-01)

- [Part 02](m25-r7-p8-fourth-1422-part-02)
