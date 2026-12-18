# First 13 nine-active-point count-13 slots excluded

This covers the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The normalized count-13 chart has 42 slots with nine active sites. The
independent original-coordinate enumeration tries 16,260,984 signed
quartets and retains 15,108 locally feasible quartets. Four slots are
empty, and an independent rooted enumeration agrees in all 42 slots
on whether the local bank is empty. The rooted enumerator reduces the
38 nonempty slots to 187 representatives.

This batch exhausts nine nonempty slots, comprising 19 rooted
representatives, 3,672 shards and 3,746,184 lift branches. The audit
extracts 958 pins, checks 928 direct Walsh controls and independently
recounts admissible quotas. The two opposite-side implementations
make 1,931 calls each, with zero live pins. The exact keys and audit
receipts are in the archive under `expected/`.

Thirteen nine-active slots are excluded by this batch, leaving 29
in that class. Combining with the [previous batches](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P10.md),
84 of 266 representatives are excluded. This is exact external
computation, not a Lean proof or a solution of the full open problem.

Concatenate the archive parts in order and base64-decode. Gzip SHA-256:
`8f7982f4eb3f5bbf2ac411bcaa4fdd8fb0295208aed0d5bb96ff892454100318`.
Extract and run `bash replay.sh` using Python 3 and a C++20 compiler.
The live computations and terminal audits passed; an end-to-end fresh
replay from this archive is pending.

- [Part 00](m25-r7-k13-p9-first-1252-part-00)

- [Part 01](m25-r7-k13-p9-first-1252-part-01)

- [Part 02](m25-r7-k13-p9-first-1252-part-02)
