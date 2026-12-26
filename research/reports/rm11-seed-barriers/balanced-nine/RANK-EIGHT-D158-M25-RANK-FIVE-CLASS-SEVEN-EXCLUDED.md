# Rank-five signed class 7 is excluded

In the 25-point, minimum-cut-eight, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
rank-five signed class 7 has no remaining correction count. This brings the
branch to 15 of 18 signed classes excluded and finishes the rank-five layer.
Rank-six classes 0 and 3 and rank-seven class 0 remain. The full conjecture
remains open. This is exact external computation, not an end-to-end Lean proof.

Earlier replays exclude counts [12](RANK-EIGHT-D158-M25-RADICAL-ORBITS-AND-RANK-FIVE-COUNTS.md),
[14](RANK-EIGHT-D158-M25-RANK-FIVE-SEVEN-FOURTEEN-AND-RANK-SEVEN-SMALL.md)
and [18](RANK-EIGHT-D158-M25-RANK-FIVE-CLASS-SEVEN-EIGHTEEN-EXCLUDED.md).
Here all 338 normalized count-16 scopes give 17,573,882 tangent joins and
2,235,630 off-hull seeds. The 64 independently audited shards cover
5,399,524,608 physical lifts: 46,395,040 pass the scalar test, 28,189,698
pass the phase-rank test, and 4,725,330 give signed pins.

The fibre-sign-count quotient reduces the pins to 208,231 representatives.
It first minimizes the sign counts on each four-point fibre under lower
symmetries, then minimizes the attained signed pin record over the tied
symmetries. Equivalent inputs have the same minimizing set; equality of
attained records also implies equivalence. The computation considers
4,752,984 retained lower symmetries instead of 61,757,952 candidates on
this bank. This is a replay count, not a general running-time claim.

All 228,659 optimized opposite feasibility checks finish with no survivor,
in 32 sealed shards. An independent checker verifies each shard's exact
quota count and evaluates 256 direct signed Walsh controls. The optimized
replay is the only full opposite check claimed here.

Concatenate [part 0](m25-r5-j7-sixteen-part-00) and
[part 1](m25-r5-j7-sixteen-part-01), then base64-decode.
After extraction, run `bash replay.sh`.
Gzip SHA-256: `f53615ee23a982f67b11f7b7c75a68e23e76e305296af47e42585094317b0516`.
