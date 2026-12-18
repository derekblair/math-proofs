# More fifteen-flip splits excluded: eight-site weights 88 and 94, and nine-site count seven

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). The distance cap is unchanged. No Lean verification is claimed.

## Rank-six eight-site directions

The surviving rank-six weights at 12 or 14 local corrections are 58, 76, 82, 88, 94 and 112. Weight 58 has no projected rows at either count in the [invariant local replay](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-WEIGHT58.md). Weight 112 violates the necessary correlation bound at both counts. Weight 88 and count 12 have no local signed pins at the [previously replayed pair counts](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-RANK6-WEIGHTS.md), which include all of the current counts.

At weight 94 the opposite correlation must be (2k-2+4p), while a Walsh hyperplane contains at most 30 centered zeros. Thus (p\le2) at count 12; at count 14 the total budget already gives (p\le1). At weight 88 and count 14 the total budget likewise gives (p\le1). The new 15-flip two-fiber checks give:

| Centered weight | Corrections | Groups | Projected | Scalar lifts | Rank six | Pins | Correlation passes |
|---:|---:|---:|---:|---:|---:|---:|---:|
|94|12|6|384|2304|2304|0|0|
|94|14|4|39456|340272|333792|864|0|
|88|14|4|8832360|78823744|66901291|2833094|0|

The only remaining rank-six weights are 76 and 82.

## Seven corrections on nine-site directions

By the [nine-site scalar census](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-LOW-COUNTS.md), seven corrections force full rank and centered weight 81. The normalized positive affine basis has a positive extra coefficient at site 15 or 31. The opposite side has 16 spectral sites, centered weight (62-3p) and (8-p) corrections. The exact sign-count and polar-rank checks leave 475,380 scalar placements, 397,260 rank-six phases and 24,840 signed pins per shape.

For each shape the (p=0,1,2,3,4) budgets are 24,480, 24,840, 24,840, 360 and 360; larger (p) have no correlation passes. Apply the opposite mean test with 16 spectral sites. All 149,760 assignments to that test are rejected. Thus a nine-site direction needs at least eight local corrections.

## Replay

From `exploratory/`:
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w15-r6-means.cpp -o /tmp/rm9-eight
for e in 4 5; do
  for j in {0..2}; do R6_TOTAL=15 R6_MAXP=2 /tmp/rm9-eight 12 "$j" "$e" 94 1; done
  for j in 0 1; do R6_TOTAL=15 /tmp/rm9-eight 14 "$j" "$e" 94 1; done
done
for j in 0 1; do
  R6_TOTAL=15 /tmp/rm9-eight 14 "$j" 2 88 -1 1 60
  R6_TOTAL=15 /tmp/rm9-eight 14 "$j" 3 88 -1 0 7
done
g++ -O3 -std=c++20 rank-eight-d160-w15-size9-r7-k7-means.cpp -o /tmp/rm9-nine
for e in 4 5; do /tmp/rm9-nine 7 "$e" 1 8; done
```
