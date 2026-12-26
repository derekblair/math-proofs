# Rank-five class 7: eighteen corrections excluded

This is a case of the 25-point, minimum-cut-eight, affine-rank-eight,
weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
The exact external calculation excludes count 18 in rank-five signed class 7.
With count 12 ruled out in the [atlas](RANK-EIGHT-D158-M25-RADICAL-ORBITS-AND-RANK-FIVE-COUNTS.md)
and count 14 in the [earlier replay](RANK-EIGHT-D158-M25-RANK-FIVE-SEVEN-FOURTEEN-AND-RANK-SEVEN-SMALL.md),
only correction count 16 remains in this class. No new full class is excluded,
and the full conjecture remains open. This is not an end-to-end Lean certificate.

The 88 normalized scopes give 403,786 tangent joins and 12,045 off-hull
seeds. The split lift visits 37,579,776 assignments. Of those, 255,882 pass the
scalar test, 176,436 pass the bounded-rank test, and 20,460 satisfy the signed
pin conditions. The [affine quotient](RANK-EIGHT-D158-M25-RANK-FIVE-AFFINE-PIN-QUOTIENT.md)
covers these signed pins with 895 representatives. Separate plain and optimized
checkers agree: all 895 opposite quota-zero tests are infeasible. The optimized
checker independently rejects all 20,460 raw pins without using the quotient. The
independent audit recounts the quotas and evaluates 256 direct Walsh controls.

Concatenate [part 0](m25-r5-j7-eighteen-part-00) and [part 1](m25-r5-j7-eighteen-part-01)
and base64-decode. After extraction, run `bash replay.sh`.
Gzip SHA-256: `ffcc534ead6208180821f8fc18dab0bd8d386f532936075d84e7c4f97da5ba62`.
