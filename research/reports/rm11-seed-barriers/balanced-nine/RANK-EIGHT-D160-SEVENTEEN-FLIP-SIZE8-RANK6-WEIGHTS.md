# Rank-six eight-site sides can only have centered weights 58, 76 or 82

This narrows the last rank family in the [half-distance-160, 17-flip reduction](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-RANK5-CLOSED.md). The surviving local counts are 12, 14 and 16. Neither the distance cap nor the status of the [full problem](https://arxiv.org/html/2610.17897v2#S4) changes. This is not Lean-verified.

At these counts the signed rank-six shape and phase census gives weights 58, 76, 82, 88, 94 and 112. Weight 112 is impossible: it has only 16 centered zeros and the opposite correlation requires (2k+6+4p>16). For weight 88 and count 12, exact character sums bound the number of centered zeros in a Walsh hyperplane by 32, hence (ple4). The projected two-slot bitset replay of both signed forms for (j=0,1,2,3,4) gives 598,272 projections, 4,154,226 scalar lifts, 3,341,754 rank-six phases and no signed pins.

For the other cases of weight 88 and for weight 94, one can reuse the older exact **opposite** pin censuses without redoing the large shape bank. There are 15 sites on the opposite side. Its centered weight is (145-3p-w), and it uses (17-p-k) local corrections. Exact hyperplane character sums at weight 94 give an upper bound of 30 centered zeros, so (ple3,2,1) at the respective counts 12, 14 and 16. All resulting opposite correction counts are either at most four or odd, so the opposite spectral support has full affine rank.

The earlier [distance-162 size-eight census](RANK-EIGHT-D162-FOURTEEN-FLIP-FULL-S8-EXCLUSION.md) and the [distance-160 high-count census](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-COUNTS.md) reject all opposite pin assignments for their exact count and weight targets. The replay locally allows any number of occupied pairs through the stated cap, with freely assigned signs at those positions. Thus failure at either old cap implies failure at a smaller current cap, provided the opposite weight and correction count agree. The transfer checker verifies inclusion with the correct cap for each of the 15 current parameter triples.

## Replay

From `exploratory/`:
```bash
set -euo pipefail
python3 rank-eight-d160-w17-size8-r6-transfer.py
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r6-means-fast.cpp -o /tmp/rm9-r6-fast
for j in {0..4}; do
  /tmp/rm9-r6-fast 12 "$j" 2 88 -1 1 60
  /tmp/rm9-r6-fast 12 "$j" 3 88 -1 0 7
done
```
