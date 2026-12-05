# Eleven flips: a nine-site side needs all eleven corrections

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification. It applies to the nine- or ten-site sides with at most two collapsed pairs supplied by the [short-direction reduction](RANK-EIGHT-D160-ELEVEN-FLIP-NINE-SITE-LOW-COUNTS.md).

For nine sites, counts through nine were already excluded. At ten corrections there can be at most one pair. The deficient-rank replay in the [affine hull report](RANK-EIGHT-D160-ELEVEN-FLIP-SHORT-HULLS.md) does not depend on the corrected energy term and excludes that rank. The three remaining full-rank cases have weights 72, 84, and 90. The first has zero scalar placements. The last produces 4,539,240 scalar placements, none meeting the early correlation requirement at rank six. The corrected weight-84 replay performs 2,016 opposite tests at zero pairs and 3,744 at one pair, all rejected. It uses opposite weight 55−3p and 20 occupied opposite spectral sites. Hence nine sites need eleven corrections, and by the [high-count radical replay](RANK-EIGHT-D160-HIGH-NINE-RADICAL-REPLAYS.md) only the weight-81 template remains.

For ten sites, the [deficient cases](RANK-EIGHT-D160-ELEVEN-FLIP-LARGER-DEFICIENT.md) are already excluded. At full rank, apply the scalar and moment screen to the direct signed relation bank and replay every resulting signed template through seven corrections using the cap of two pairs. The solver tries both possible phases, so repeated templates from the phase screen are tested once. The opposite side has 19 occupied spectral sites. Counts zero and one have no surviving scalar template. The corrected replays give:

| Local count | Groups | Scalar | Rank six | Pins | Opposite checks |
|---:|---:|---:|---:|---:|---:|
|2|3|18|12|0|0|
|3|5|0|0|0|0|
|4|7|3,393|642|0|0|
|5|10|7,605|2,960|472|896|
|6|13|328,052|103,384|7,246|18,118|
|7|11|1,018,291|255,131|15,550|26,297|

All opposite checks fail. Ten sites therefore need at least eight corrections. The eleven-site branch is not covered by this report.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-phase-w11.cpp -o /tmp/rm9-nine
for e in 3 15 63; do /tmp/rm9-nine 11 10 "$e" -1 -1 0 1; done
g++ -O3 -std=c++20 rank-eight-d160-full-short-phase.cpp -o /tmp/rm9-short
python3 rank-eight-d160-signed-relation-direct.py 10 7 |
python3 rank-eight-d160-w11-short-hull-screen.py 10 7 |
awk '$4<=7 {print $4,$6,$7,$8,$9}' |
sort -u | while read -r k x y a b; do
  /tmp/rm9-short 11 "$k" "$x" "$y" "$a" "$b" 2
done
```
