# Thirteen flips force a nine- or ten-site direction with at most one collapsed pair

At half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), all eight-site sides have now been excluded for thirteen total flips. This is a partial exact result, not a Lean proof.

The [full affine rank cases](RANK-EIGHT-D160-THIRTEEN-FLIP-SIZE8-FULL-RANK.md) were treated separately. A deficient eight-site side has an even correction count. The [eight- and ten-count local screens](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE8-LOW-COUNTS.md) transfer wherever they reject before opposite means: the local constraints are unchanged and the required opposite correlation rises by four. The only eight- or ten-count case previously requiring means had ten corrections, weight 82 and one occupied paired site, with upper correlation 14. Its new requirement is 14+4p≥18. None survives.

At count twelve, the [low-rank and weight screens](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE8-LOW-RANK.md) and [rank-six weight checks](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE8-88-94-AND-SIZE9-SEVEN.md) leave only rank six, centered weights 76 and 82. The total correction budget gives p≤1. The opposite side has 19 occupied spectral sites. Use the signed affine representatives and the exact quotient and lift cuts of the [earlier count-twelve replay](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE8-TWELVE.md), but recompute its opposite means at the new size and budget.

| Weight | Groups | Projected | Scalar | Rank six | Pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|---:|
|76|10|414,960|2,581,112|2,115,608|38,112|49,296|
|82|10|2,043,228|12,953,836|10,918,969|383,858|27,648|

Each count covers the one occupied paired-site group and the nine first-two quotient multiplicity keys for zero occupied paired sites. Every opposite mean check fails.

The [affine-code distribution bound](RANK-EIGHT-D160-THIRTEEN-FLIP-SHORT-DIRECTIONS.md) now gives at least 48 directions with smaller side nine or ten. Since there are only 78 collapsed pairs summed over all directions, at least nine of those directions have at most one pair. Thus the 13-flip branch reduces to the nine- or ten-site problem with at most one collapsed pair. The distance cap remains 160.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w13-size8-r6-means.cpp -o /tmp/rm9-13-r6
export R6_TOTAL=13 R6_MAXP=1
/tmp/rm9-13-r6 12 1 4 76 -1 0 48
/tmp/rm9-13-r6 12 1 2 82 1
for a in {0..2}; do for b in {0..2}; do
  R6_PREFIX="$a$b" /tmp/rm9-13-r6 12 0 4 76 -1 0 48
  R6_PREFIX="$a$b" /tmp/rm9-13-r6 12 0 2 82 1
done; done
```
