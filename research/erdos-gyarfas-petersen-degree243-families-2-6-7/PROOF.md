# Three more complete 243-sheet Petersen cover families

Every connected 243-sheet Petersen cover with 3-group monodromy that factors through first-stage representative **2, 6 or 7** of the normalized 13-class list has a simple dyadic cycle. This extends [the two previously checked degree-243 families](../erdos-gyarfas-petersen-degree243-family9/PROOF.md), 9 and 12. It does not settle all degree-243 covers.

As in the [degree-81 proof](../erdos-gyarfas-petersen-degree81-all-three-primary/PROOF.md), refine the stabilizer index into cyclic three-cover steps. We work in the 90-vertex second-stage graph; then three cyclic lifts remain.

## Equal-connector chart coverage

Representatives 2 and 6 have an equal-connector doubled square of scale 4 or 8 for every one of the 43,046,720 nonzero second-stage voltage tuples. For representative 7 the same holds outside the signed orbit of the second-stage voltage code 61,236. Here codes read the 16 normalized ternary coordinates from least to most significant, and the signed orbit is derived only from adjacency-verified first-stage graph permutations and sheet inversion. No claim of inequivalence of the representatives is needed for this coverage proof.

The 4,168, 4,176 and 3,500 charts for representatives 2, 6 and 7 are literal adjacency-checked witnesses. Their projected sheet-offset equations and noncollision constraints cover the needed voltage spaces by the same exact predicate union as in the [degree-81 cylinder certificate](../erdos-gyarfas-petersen-degree81-all-three-primary/CYLINDERS.md), additionally checking that the two connectors are equal. The equal-connector case of the [three-lift atlas](../erdos-gyarfas-petersen-degree81-ten-families/PROOF.md) covers all three remaining steps, uniformly dyadically rescaled for scale 8.

## The residual signed orbit in representative 7

In the actual 90-vertex graph of code 61,236, verify 22 concrete doubled squares of scale 4. If some third-stage voltage were not to give a dyadic cycle after the last two steps, each such chart would have to be one of the pure connector twists, since the [rank-five extension](../erdos-gyarfas-doubled-square-rank5-options/PROOF.md) certified every other local assignment. In particular, its two local cycle voltages would vanish. Check one target doubled square, and use Gaussian elimination to express its connector-return row in the span of the 44 cycle rows from the 22 concrete charts (rank 29). The return must therefore also vanish. Applying the atlas to the target shows that the avoiding assignment was impossible. All sign and orientation conventions are computed from the actual spanning-tree gauge.

Run `bash replay.sh` to repeat the exact literal checks, rank-29 implication and full nonzero voltage coverage. Expected final lines are `2 4168 0`, `6 4176 0`, and `7 3500 0`. The last zero is the number of unaccounted codes, after the verified exceptional orbit is allowed in representative 7. The exact computation is not end-to-end Lean.
