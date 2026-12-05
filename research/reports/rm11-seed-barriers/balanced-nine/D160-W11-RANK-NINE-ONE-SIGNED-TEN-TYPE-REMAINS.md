# Only one signed ten-site type remains at correction rank nine

At half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the [rank-nine cut reduction](D160-W11-RANK-NINE-FORCES-LOW-PAIR-TEN-CUT.md) leaves two of the 54 signed ten-site groups. Both use centered weight 74 and normalized extras 63+, 71−. They have eight or ten local corrections. Neither is excluded here.

This checkpoint removes two other groups of ten local corrections using [the signed affine quotient](D160-W11-TEN-CUT-SIGNED-AFFINE-ORBITS.md):

| Centered weight | Signed normalized extras | Zero-pair budgets | One-pair budgets | Signed orbit mean tests | Surviving means |
|---:|---|---:|---:|---:|---:|
| 80 | 62−, 94− | 13,537 | 8,032 | 5,360 | 0 |
| 86 | 56−, 88− | 24 | 102 | 22 | 0 |

Both groups have 384 verified signed maps and 192 maps fixing the chosen peak. The checks cover every allowed peak quota and both pair counts; timed-out unquotiented shards are not evidence.

In the remaining type the three affine relation lengths are 8, 6, 6. The product of the signs is positive on the length-eight relation and negative on each length-six relation. The relations together cover all ten sites, so no site is an affine coloop: each site is in the affine span of the other nine. Equivalently no tangent linear cut isolates a singleton. The independent check counts smaller-side sizes 2, 3, 4, 5 as 13, 32, 50, 32. Thus any other ambient ten-site side meets a surviving low-pair side in at least two sites: disjointness would give a cut with smaller side nine, and intersection in exactly one site would isolate that site in the surviving side. This is a structural restriction, not a proof that the remaining type is impossible.

Decode [the exact replay bundle](w11-ten-one-signed-type-1642.tar.gz.b64), unpack and run `bash replay.sh` with Python 3 and C++20. The exclusions are exact computations, not Lean-verified, and do not close rank nine or the full conjecture.
