# Rank-five signed class 0 is excluded

In the 25-point, minimum-cut-eight, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
rank-five signed class 0 has no remaining correction count. This brings
the number of completely excluded signed classes in this branch to 14 of 18.
The remaining classes are rank-five class 7, rank-six classes 0 and 3, and
rank-seven class 0. This does not settle the 25-point branch or the full problem.

The [count atlas](RANK-EIGHT-D158-M25-RADICAL-ORBITS-AND-RANK-FIVE-COUNTS.md)
excludes count 12; the earlier [count-14](RANK-EIGHT-D158-M25-RANK-FIVE-CLASS-ZERO-FOURTEEN-EXCLUDED.md)
and [count-18](RANK-EIGHT-D158-M25-RANK-FIVE-CLASS-ZERO-EIGHTEEN-EXCLUDED.md)
replays leave only count 16, which is excluded here:

- 200 projected scopes give 11,986,166 tangent joins and 1,043,364 off-hull seeds.
- The 64 sealed physical shards cover 4,059,809,152 lifts: 25,349,780 pass
  the scalar test, 13,625,292 pass the bounded-rank test, and 1,805,988 give a signed pin.
- The [audited affine quotient](RANK-EIGHT-D158-M25-RANK-FIVE-AFFINE-PIN-QUOTIENT.md)
  reduces those pins to 32,278 representatives. Both the plain and optimized
  opposite-side checkers reject all 35,586 eligible tests. Independent validation
  counts 800 tests at opposite quota 0, 9,753 at 1, and 25,033 at 2,
  and compares 256 pins against direct Walsh evaluation.

This is an exact external computation, not an end-to-end Lean certificate.
The scope data, sources, checks, and original shard summaries are included.
Concatenate [part 0](m25-r5-j0-sixteen-part-00) and [part 1](m25-r5-j0-sixteen-part-01),
then base64-decode. The gzip SHA-256 is
`90b680d242285649f12dc8f8c38cd5afa7fe6ee8ca992e52f5a600950c3dceae`.
After extraction, run `sha256sum -c SHA256SUMS` and
`bash replay-r5-j0-k16.sh`.
