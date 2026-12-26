# Count-17 eight-active bank: exact checkpoint

The 25-point, affine-rank-eight, weight-136, half-distance-158 search
for [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
now has the complete fixed active bank for `p=8, a=0, z=127, h=1`.
It contains 6,472,830 attained rows and 1,574 chart orbits. This bank
is shared by the `q=0` and `q=1` slots: the fixed active quota is
zero in both, and the marginal tests use the same complement size and
scalar palette. Their opposite lift constraints are still separate.
Neither slot is excluded by this checkpoint.

Across seven fixed representatives, including three with no compatible
phases and four with positive phase counts, the
[dual phase census](RANK-EIGHT-D158-M25-DUAL-PINNED-PHASE-ENUMERATION.md)
produced byte-identical phase files to the original implementation.
Caching the common chart action also produced byte-identical input
files on those controls and avoids rebuilding the same stabilizer
inputs for each representative.

A smaller-memory variant marks verified membership by indexing the
sorted compact roster and storing a single visitation bit per row,
rather than also retaining a hash table. It matched the compact
generator byte-for-byte on the four-active control. Large-bank
validation of that indexed variant remains open.

Base64-decode [the source and control replay](m25-r7-k17-p8-checkpoint-part-00).
Gzip SHA-256: `7e3e0673b250e4f2ea28324c6b1c6c9f706ed806a28f94a4627c265201140928`.
Run `bash replay-controls.sh` after extraction. Scope results are
not certified in Lean.
