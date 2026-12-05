# Eight-site sides at fifteen flips require at least eleven local corrections

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). The [15-flip reduction](RANK-EIGHT-D160-FIFTEEN-FLIP-SHORT-DIRECTIONS.md) guarantees an eight- or nine-site direction. The full case remains open and is not Lean-verified.

For a given small side, reducing the total flips from 17 to 15 raises the necessary opposite correlation by four and leaves all local scalar and signed pin conditions unchanged. Any direct local exclusion below therefore transfers; an earlier opposite mean test at a different support size does not transfer without replay.

## Full affine rank

As in the [17-flip replay](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-COUNTS.md), a full-rank eight-site side has centered weight 85 and an odd local correction count starting at seven. At seven corrections only (j=3) occupied pairs pass the signed pins, with upper correlation 14. The new requirement is (2k-8+4p), at least 18.

At nine corrections the same eight peak frequencies and symmetric coordinate search apply. The opposite side now has 17 sites, centered weight (58-3p), and count (15-p-k). Test this opposite family directly. The 14 groups at (j=0,\ldots,6) and both peak-count choices have 99,300 scalar placements, 84,237 rank-six phases and 869 signed pin passes. All 827 opposite mean checks fail.

## Deficient affine rank

The phase census leaves the same local eight- and ten-correction possibilities as in the [17-flip low-count](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-COUNTS.md) and [ten-count](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-FULL-AND-TEN.md) replays. At eight corrections, weight 112 fails the correlation bound and weight 82 has no pins across the entire local range. At ten corrections, weight 112 still fails the bound and weights 76, 88 and 94 have no local pins in the admissible pair ranges.

Only ten corrections at weight 82 need a new mean check. For these two normalized shapes only (j=1) yields signed pins. The [previous local calculations](RANK-EIGHT-D162-TWELVE-FLIP-EIGHT-SITE-EXCLUSION.md) bound (U) by 14 for precisely those shapes. The fifteen-flip requirement is (10+4p), so (p=1) is the only possibility. Replay with 17 opposite sites. The two shapes give 3,456 checks each and neither has an opposite mean pass.

## Replay

From `exploratory/`:
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-peak-means.cpp -o /tmp/rm9-w15-full
g++ -O3 -std=c++20 rank-eight-d160-w15-r6-means.cpp -o /tmp/rm9-w15-r6
for j in {0..6}; do /tmp/rm9-w15-full 9 "$j"; done
for e in 2 3; do
  R6_TOTAL=15 R6_MAXP=1 /tmp/rm9-w15-r6 10 1 "$e" 82 1
done
```
