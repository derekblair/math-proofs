# Fifteen-flip nine-site sides need at least twelve corrections

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not a Lean proof. It applies to the full-rank nine-site sides with at most one collapsed pair from the [short-direction reduction](RANK-EIGHT-D160-FIFTEEN-FLIP-ONE-PAIR-DIRECTIONS.md).

The [count-ten result](RANK-EIGHT-D160-FIFTEEN-FLIP-NINE-SITE-TEN.md) already excluded local counts through ten. Count eleven has two signed affine templates: positive extra point 3, centered weight 87; or positive extra point 15, centered weight 81. At the distinguished peak the weight-87 row requires exactly one positive correction, while the weight-81 row allows zero or two. The exact cover uses 16 positive-orbit residues, all 16 four-bit negative prefixes, and 32 positive-orbit residues respectively. Orbit actions preserve the signed template and peak. No assumptions are made about the distribution of pairs between the two sides beyond the cap of one.

| Weight | Positive count at peak | Groups | Scalar placements | Rank six | Signed pins | Opposite checks |
|---:|---:|---:|---:|---:|---:|---:|
|87|1|16|38,085,192|8,888,184|248,640|266,208|
|81|0|16|53,629,560|29,183,760|2,751,840|3,527,280|
|81|2|32|40,347,816|19,527,486|754,368|962,712|

All opposite checks reject with 16 opposite spectral sites and the fifteen-flip budget. Higher local counts are not excluded by this report, and the half-distance cap remains 160.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-phase-w11.cpp -o /tmp/rm9-nine
for i in {0..15}; do
  R7_POS_QTY=1 R7_POS_TOTAL=16 R7_POS_INDEX="$i" /tmp/rm9-nine 15 11 3 -1 1 0 1
  R7_POS_QTY=0 R7_NPRE=4 R7_BPRE="$i" /tmp/rm9-nine 15 11 15 -1 1 0 1
done
for i in {0..31}; do
  R7_POS_QTY=2 R7_POS_TOTAL=32 R7_POS_INDEX="$i" /tmp/rm9-nine 15 11 15 -1 1 0 1
done
```
