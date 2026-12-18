# Eighteen corrections are excluded in rank-five class 0

This is one case within the 25-point, affine-rank-eight,
weight-136, distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
With the earlier [count-12](RANK-EIGHT-D158-M25-RADICAL-ORBITS-AND-RANK-FIVE-COUNTS.md)
and [count-14](RANK-EIGHT-D158-M25-RANK-FIVE-CLASS-ZERO-FOURTEEN-EXCLUDED.md)
exclusions, count 16 is the only count left in this signed
class. The full problem remains open. This is exact external
computation, not an end-to-end Lean proof.

The 53 normalized radical slots at count 18 give 2,451,647
projected fibre joins. The exact omitted-pair completion
leaves 248,082 seeds. The split Walsh lift, with the affine
fibre gauge, enumerates 960,363,264 physical assignments with
full seed and lift count readback across 16 shards. Of these,
2,584,344 pass the scalar palette, 1,766,760 have quadratic
phase rank six, and 292,704 satisfy the signed pins.

The total correction budget is 18, so only opposite quota
zero is available. Both plain and optimized checkers reject
all 292,704 calls on the raw signed pin bank. A separate
checker independently verifies every shard's seed/lift and
opposite quota counts and evaluates 256 direct Walsh controls.
No orbit quotient of the signed pin bank is used.

Concatenate [part 0](m25-r5-j0-eighteen-part-00) and
[part 1](m25-r5-j0-eighteen-part-01), then base64-decode.
The gzip SHA-256 is
`7f17860fc2c7e935660f58bde2452ba314a4abe303351e70259ba25cd4e95fe7`.
After extraction, run `bash replay-r5-j0.sh` to reproduce
the local and opposite-side replays. Earlier reports justify
the upstream chart and symmetry reductions.
