# Rank-five eight-site directions: only two local cases remain

In the 17-flip half-distance-160 case of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), an eight-site side of affine rank five now requires 16 local corrections, centered spatial weight 52 or 64, and zero occupied paired corrections on that side. This does not eliminate rank-six sides or lower the overall cap. Exact replays only, not Lean verification.

The local phase and moment screen leaves weights 52, 64, 76, 88, 100 and 112 at these counts. Weight 112 cannot supply the required opposite correlation: its 16 centered zeros are fewer than the requirement (2k+6+4p), even at (p=0). Use the signed affine-orbit normalization from [the low-rank replay](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-RANK.md) on the other five weights, giving ten orbit representatives. An ordered affine basis may be taken to (0,e_1,ldots,e_5); multiply coefficients by the unique affine sign character taking the selected basis signs to positive. The script exhausts all eight-point normalized signed sets and lists every orbit representative.

For a given shape, let (Z) be the maximum number of centered zeros in an affine hyperplane. Exact character sums compute (Z). If there are (j) occupied paired corrections and (k-j) other corrections, at least (k-j-(w-64+Z)) of the latter lie in the relevant hyperplane, whenever this expression is nonnegative. Thus the opposite alignment is at most (min(Z,2Z+w-64-k+j)). Combine this with (jle p) and the necessary lower bound (2k+2(w-103)/3+4p). Enumerate both phase flags and use the exact local Parseval screen.

The projection and orbit normalization work as in the rank-four replay, now with four slots per coset. The lifted cuts enforce the 96 remaining frequencies and the period XOR, then check phase rank, signed pins and exact opposite means. These groups are fully replayed:

| Local count | Centered weight | Groups | Projected rows | Signed orbits | Pins | Opposite means checks |
|---:|---:|---:|---:|---:|---:|---:|
|12|52|6|49|3|0|0|
|12|64|6|108876|925|0|0|
|12|76|12|1615|49|0|0|
|14|52|4|13003|69|0|0|
|14|64|4|645584|4399|2280|5340|
|14|76|8|54137|1067|9756|16452|
|14|88|8|0|0|0|0|
|14|100|1|0|0|0|0|
|16|52, (j=1)|1|24732|76|0|0|
|16|64, (j=1)|1|113084|915|13392|13392|
|16|76|4|137901|2726|72180|26532|
|16|88|6|0|0|0|0|

In every completed group, the number of surviving opposite means is zero. This report makes no claim about the two omitted (j=0) groups.

## Replay

Run from `exploratory/` with assertions enabled.
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-lowrank-projection.cpp -o /tmp/rm9-r5-proj
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r5-means.cpp -o /tmp/rm9-r5-lift
python3 rank-eight-d160-w17-size8-lowrank-shape-orbits.py 5 52 64 76 88 100 |
python3 rank-eight-d160-w17-size8-r5-flag-bank.py |
while read -r k w b cap x y s t; do
  for j in $(seq 0 "$cap"); do
    if [ "$k" = 16 ] && [ "$j" = 0 ] && { [ "$w" = 52 ] || [ "$w" = 64 ]; }; then continue; fi
    /tmp/rm9-r5-proj 5 "$k" "$j" "$b" "$x" "$y" "$s" "$t" |
      python3 rank-eight-d160-w17-size8-lowrank-projection-orbits.py 5 "$x" "$y" "$s" "$t" > /tmp/rm9-r5-proj-row
    /tmp/rm9-r5-lift "$k" "$w" "$b" "$(wc -l < /tmp/rm9-r5-proj-row)" "$x" "$y" "$s" "$t" < /tmp/rm9-r5-proj-row
  done
done
```
