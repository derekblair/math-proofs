# Rank-six eight-site directions of weight 58 are excluded

This narrows the 17-flip case at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4) to centered weights 76 and 82 on the eight-site side. It is not a Lean proof or a solution of the full problem.

The [rank-six flag census](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-FULL-AND-TEN.md) identifies the weight-58 row with the positive extra point (63) in the normalized spectral frame, and only the half-XOR mode is possible. Apply the two-slot cardinality cuts in the six-dimensional spectral quotient, as in the prior [rank-six weight census](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-RANK6-WEIGHTS.md). When choosing the marked zero cosets, axes with identical incidences in all already selected cosets, the extra point, and the affine flag vector can be permuted. The lexicographically least sorted occupied zero cosets therefore suffice. There is no loss of lifts in the unmarked choices.

## Quotient curvature

Use the split frequency coordinates ((y,v)\in\mathbb F_2^6\times\mathbb F_2), with the centered spectrum zero for (v=1). Each correction has projected spatial coordinate (x_i\in\mathbb F_2^6). In that outside fiber, the palette determines the phase bit as (lfloor n(y,1)/2\rfloor) plus a constant, where (n) counts the signed negative terms. The count bit is (inom{n}{2}\pmod 2). Each term being counted is an affine function of (y) with linear part (x_i). The off-diagonal quadratic coefficients are therefore the entries of
[
 left(\sum_i x_i\right)left(\sum_i x_i\right)^{\mathsf T}+\sum_i x_i x_i^{\mathsf T}.
]
The first term is zero by the projected XOR, so all these coefficients are known before placement in the two-slot period. A quadratic phase has identical quadratic parts on the two fibers. On the inside fiber the signed scalar palette fixes the phase exactly. Reject a projection if its inside phase disagrees with that known quadratic part. The inside polar rank must also be at least four: crossing from a six-dimensional subspace to the full seven-dimensional phase adds at most two to rank. In each lifted search, the difference of the two fibers must be affine on the six quotient coordinates.

For weight 58 at 12 and 14 local corrections, no projected assignment passes the scalar and curvature tests. At 16 corrections the replay retains 318,360 quotient assignments, 3,918,131 scalar lifts and 3,493,264 rank-six phases. None passes the signed pins. These counts cover every occupied-pair count (0\le j\le17-k).

## Pair bounds for the remaining weights

Some opposite parameter pairs have no scalar candidate in the prior [high-count census](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-COUNTS.md). This rejection does not depend on a paired-site budget, as it precedes all pin tests. In the table below the excluded (p) values have opposite pairs ((17-p-k,145-3p-w)) in that census's exact zero-scalar list.

| Local (k) | Centered (w) | Excluded (p) | Opposite pairs |
|---:|---:|---:|---|
|12|76|4, 5|(1,57), (0,54)|
|12|82|4, 5|(1,51), (0,48)|
|14|76|3|(0,60)|
|14|82|2, 3|(1,57), (0,54)|
|16|82|1|(0,60)|

## Replay

From `exploratory/`:
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r6-means-hull.cpp -o /tmp/rm9-r6-hull
for k in 12 14 16; do
  for j in $(seq 0 "$((17-k))"); do /tmp/rm9-r6-hull "$k" "$j" 6 58 1; done
done
```
