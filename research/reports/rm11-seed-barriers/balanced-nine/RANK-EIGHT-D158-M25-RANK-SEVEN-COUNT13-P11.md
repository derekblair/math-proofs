# All 34 eleven-active-point count-13 slots excluded

This covers the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The normalized count-13 chart contains 34 slots with eleven active
sites. Two corrections are inactive. Direct enumeration of 36,114
signed pairs in the original coordinates leaves 84 locally feasible
pairs across 12 slots; the other 22 slots are empty. A separate rooted
enumerator independently gives the same empty/nonempty decisions for
all 34 slots. Each of the 12 nonempty slots has one rooted representative.

The phase and lift replays audit 238 shards, covering 238,492 lift
branches. They produce 289 signed pins. Direct Walsh transforms check
every pin. Each opposite-side implementation makes 320 calls and reports zero live pins.
The archive verifies each rooted record and the per-slot lift and bank
hashes. Gzip shard sizes are irrelevant to the exact evidence.

Including the [six twelve-active-point exclusions](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P12.md),
40 of 266 count-13 representatives are excluded. The results are exact
external computations, not Lean proofs or a solution of the full open problem.

Concatenate the parts in order and base64-decode. The gzip SHA-256 is
`75e53f6d4b80650f2f03ea1aa500bdfd8addc0841a0c5ba508df0437e6368026`.
After extraction, run `bash replay.sh` using Python 3 and a C++20 compiler.
A fresh replay from the extracted archive passed every recorded digest.

- [Part 00](m25-r7-k13-p11-1222-part-00)

- [Part 01](m25-r7-k13-p11-1222-part-01)

- [Part 02](m25-r7-k13-p11-1222-part-02)
