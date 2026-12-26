# Half-distance 160 is excluded; one quadratic profile remains

In [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), a hypothetical balanced nine-variable Boolean function of nonlinearity 242 must, after the previous reductions, have one of two rank-eight quadratic residue profiles. Their quadratic weights are 120 and 136. The [previous cap](RANK-EIGHT-D162-FINAL-EXCLUSION.md) puts their half-distance (d) at most 160, with (d) even. This note rules out (d=160) in both profiles. Combined with [the lower bounds](RANK-EIGHT-DEFECT-MOMENTS.md), the remaining possibilities are:

| Quadratic residue weight | Remaining half-distances |
|---:|---|
| 120 | None |
| 136 | 154, 156, 158 |

This does not settle the existence question. The proof consists of written reductions and exact computational replays, not an end-to-end Lean proof. The prior classification and bounds remain dependencies.

## The last correction count

At (d=160), the ternary spectral size and the number of correction positions satisfy (m+w=40), with (m) odd and at least 15. Thus (w) ranges over the positive odd integers through 25. The only remaining count is (w=11), with (m=29).

Original affine ranks [nine](D160-W11-ORIGINAL-CORRECTION-RANK-NINE-EXCLUDED.md), [eight](D160-W11-ORIGINAL-CORRECTION-RANK-EIGHT-EXCLUDED.md) and [seven](D160-W11-ORIGINAL-CORRECTION-RANK-SEVEN-EXCLUDED.md) were already ruled out. At rank at most six the [annihilator-plane replay](D160-W11-LOWER-RANK-NINE-SITE-EXCLUDED.md) rules out any nine-site cut. Earlier bounds exclude smaller cuts, and the no-nine anchored profiles force a ten-site cut. Its smaller side must have affine rank seven: a nonzero tangent form constant on the ten points would give one of its lifts at most nine points from the opposite nineteen, a contradiction.

The 27 signed normalized ten-site charts are obtained from their exact signed affine relation spaces. The scalar palette, XOR parity, quadratic phase and opposite radical capacity screen is tested at all total collapsed pair counts (p=0,dots,5) and all occupied local counts (kle11-p). When (p=0), the rank of the projected correction set is at most six; when (p>0), a correction difference lies in the kernel of the projection, so it is at most five. This upper rank bound is tested only on the already known occupied local positions. No stronger assumption about inferred positions at an opposite-mean leaf is needed.

| Total collapsed pairs | Exact chart/count groups | Surviving means |
|---:|---:|---:|
| 0 | 94 | 0 |
| 1 | 80 | 0 |
| 2 | 65 | 0 |
| 3 | 51 | 0 |
| 4 | 38 | 0 |
| 5 | 27 | 0 |

These 355 terminal checks exclude the last eleven-correction branch. Decode and unpack [the lower-rank ten-site replay](w11-lowrank-none9-1740.tar.gz.b64), then run `bash replay.sh` with Python 3 and C++20. It checks the exact expected chart set and rejects incomplete or timed-out rows.

## The complete correction cover at 160

The other counts are excluded in the following reports:

- [1](RANK-EIGHT-D160-ONE-FLIP-SIXTEEN-SITE-REPLAY.md), [3](RANK-EIGHT-D160-THREE-FLIPS-EXCLUDED.md), [5](RANK-EIGHT-D160-FIVE-FLIPS-EXCLUDED.md), [7](RANK-EIGHT-D160-SEVEN-FLIPS-EXCLUDED.md), [9](RANK-EIGHT-D160-NINE-CORRECTIONS-EXCLUDED.md).
- [13](D160-W13-THIRTEEN-CORRECTIONS-EXCLUDED.md), [15](D160-W15-FIFTEEN-CORRECTIONS-EXCLUDED.md), [17](RANK-EIGHT-D160-SEVENTEEN-FLIPS-EXCLUDED.md), [19](RANK-EIGHT-D160-NINETEEN-FLIPS-EXCLUDED.md).
- [21](RANK-EIGHT-D160-TWENTYONE-FLIPS-EXCLUDED.md), [23](RANK-EIGHT-D160-TWENTYTHREE-FLIPS-EXCLUDED.md), [25](RANK-EIGHT-D160-TWENTYFIVE-FLIPS-EXCLUDED.md).

Together with the new exclusion at 11, the lists cover every allowed correction count at (d=160). Since (d) is even, (dle158). In particular the weight-120 profile, which required (dge160), is impossible.
