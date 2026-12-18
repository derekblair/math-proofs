# All six twelve-active-point count-13 slots excluded

This covers the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
The pinned paired-moment screen regenerates 4,728 raw count-13 slots;
the centered Walsh stabilizer (order 5,040) reduces them to 266
representatives. Exactly six have twelve active sites.

For each of the six, the inactive half has one signed correction at a
zero of the chart. A direct original-coordinate search checks all 46
possibilities and agrees byte-for-byte with the rooted checker after
the basis change. The only allowed signed atom is (120,+1) at radical
7 or (60,−1) at radical 67. This singleton reduction alone does not
exclude a slot: both signs are locally available to the quadratic
phase at every frequency.

The phase and lift replays cover 50 shards and 49,339 branches.
Four slots yield no pins. The other two yield six and eight pins;
direct Walsh transforms check every pin. Both opposite-side search
implementations make the same 14 quota-three calls and return zero
live pins. The archive also checks per-slot rooted, lift, bank and
audit hashes. Compressed shard sizes are deliberately not compared:
the gzip container may differ even when the exact evidence matches.

Six of 266 representative slots are excluded here. This is an exact
external computation, not a Lean proof or a solution of the full
open problem. Other count-13 slots remain outside this report.

Concatenate the archive parts in order and base64-decode. The gzip
SHA-256 is `48e22787dbaa2a3a59018d9c01da5aed1293bc75076174e532c97f2a35a7c5bf`.
After extraction, run `bash replay.sh` using Python 3 and a C++20 compiler.
A fresh replay from this archive passed, including every recorded digest.

- [Part 00](m25-r7-k13-p12-1222-part-00)
- [Part 01](m25-r7-k13-p12-1222-part-01)
- [Part 02](m25-r7-k13-p12-1222-part-02)
