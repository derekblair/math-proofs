# Affine-rank-six eight-site sides are excluded in the fifteen-flip branch

This finishes the rank-six eight-site cases at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is a partial exact result, not Lean verification.

The [weight screen](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE8-88-94-AND-SIZE9-SEVEN.md) and the [count-12 replay](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE8-TWELVE.md) leave only count 14 and centered weights 76 and 82. The [signed affine equivalences](RANK-EIGHT-D160-FIFTEEN-FLIP-RELATION-ORBIT-SCREEN.md) permit the representative extra mask 15 negative (weight 76, flag b=0 and v=48) and extra mask 3 positive (weight 82, half-XOR rule).

There is at most one collapsed pair. Enumerate the two possible paired-site counts, with the correct quotient palette for each template. With no paired site, exhaust the three possible multiplicities at each of the first two unpaired quotient cosets. In weight 82 refine the (0,0) branch into nine disjoint third/fourth multiplicity keys. The rank and pins are local exact tests; the opposite mean search uses the 17 opposite occupied sites. Every opposite mean test fails.

| Weight | Groups | Projected | Scalar | Rank six | Pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|---:|
|76|10|6,071,622|55,481,318|47,142,982|1,147,790|899,026|
|82|18|16,908,640|153,098,154|130,151,221|9,061,499|841,376|

With the earlier low-rank and low-count replays, the remaining eight-site cases have full affine rank and counts 13 or 15. A nine-site direction needs at least nine corrections. The overall half-distance cap is still 160.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w15-r6-means.cpp -o /tmp/rm9-eight
export R6_TOTAL=15 R6_MAXP=1
/tmp/rm9-eight 14 1 4 76 -1 0 48
/tmp/rm9-eight 14 1 2 82 1
for a in {0..2}; do for b in {0..2}; do
  R6_PREFIX="$a$b" /tmp/rm9-eight 14 0 4 76 -1 0 48
  if [ "$a$b" != 00 ]; then
    R6_PREFIX="$a$b" /tmp/rm9-eight 14 0 2 82 1
  fi
done; done
for c in {0..2}; do for d in {0..2}; do
  R6_PREFIX="00$c$d" /tmp/rm9-eight 14 0 2 82 1
done; done
```
