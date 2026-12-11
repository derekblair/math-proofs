# Fifteen-flip nine-site directions with at most one pair require eleven corrections

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is not a Lean proof or a change to the cap.

The [one-pair direction theorem](RANK-EIGHT-D160-FIFTEEN-FLIP-ONE-PAIR-DIRECTIONS.md) and [rank argument](RANK-EIGHT-D160-FIFTEEN-FLIP-NINE-SITE-RANK.md) reduce the problem to a full-rank nine-site direction with at most one collapsed pair. The previous [local count exclusion](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-NINE.md) gives at least ten corrections.

At ten corrections the [signed templates](RANK-EIGHT-D160-FIFTEEN-FLIP-RELATION-ORBIT-SCREEN.md) have negative extras of masks 3, 15 or 63, with centered weights 84, 90 or 72. The weight-84 replay exhausts both possible counts of positive terms at its peak: zero, with a four-bit negative-position prefix, or two, with sixteen shards of the positive symmetry orbits. It first computes the quadratic phase via the signed correction count modulo sixteen, then applies the necessary correlation bound using the actual radical half. The weight-90 search is over all thirteen single-positive orbits; its replay covers every pair budget up to five, so the required budgets are included. At weight 72 the scalar search gives no candidate even with the larger pair range.

| Weight or subcase | Exact groups | Scalar placements | Rank six after applicable early tests | Signed pins | Opposite means rejected for p≤1 |
|:---|---:|---:|---:|---:|---:|
|84, positive count 0|16|8,804,640|4,414,800|492,240|587,280|
|84, positive count 2|16|14,454,924|6,428,686|218,380|269,608|
|90|13|5,485,914|4,497,066|260,982|16,200|
|72|1|0|0|0|0|

No opposite test survives, so at least eleven corrections are necessary in the chosen direction. The full 15-flip branch remains open.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-phase-w11.cpp -o /tmp/rm9-15-phase
for i in {0..15}; do
  R7_POS_QTY=0 R7_NPRE=4 R7_BPRE="$i" /tmp/rm9-15-phase 15 10 3 -1 -1 0 1
  R7_POS_QTY=2 R7_POS_TOTAL=16 R7_POS_INDEX="$i" /tmp/rm9-15-phase 15 10 3 -1 -1 0 1
done
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-shards.cpp -o /tmp/rm9-15-shards
for i in {0..12}; do
  R7_POS_QTY=1 R7_POS_TOTAL=13 R7_POS_INDEX="$i" /tmp/rm9-15-shards 15 10 15 -1 -1 0 5
done
/tmp/rm9-15-shards 15 10 63 -1 -1 0 5
```
