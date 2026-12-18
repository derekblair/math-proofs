# Nine flips force a ten-, eleven-, or twelve-site side with at most one pair

This is a partial exact result at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification. The [nine-flip short-direction reduction](RANK-EIGHT-D160-NINE-FLIP-SHORT-DIRECTIONS.md) produces at least seven directions with at most one collapsed pair and smaller side of size 9–12. No such direction has size nine.

The [nine-site local shapes](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-LOW-COUNTS.md) up through six corrections were excluded locally. The signed relation census leaves no deficient shapes at seven or nine corrections. At eight, the other deficient rows were excluded locally by the [count-eight analysis](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-EIGHT.md). The weight-72 circuit is replayed at the new budget and opposite size. It gives 25 projected representatives, 14 signed pins, and 28 rejected opposite mean checks, counting both pair budgets. The exact full-rank rows are:

| Local count | Weight | Scalar | Rank six | Pins | Opposite checks |
|---:|---:|---:|---:|---:|---:|
|7|81|337,140|127,260|360|360|
|8|84|1,420,767|63,369|0|0|
|8|90|0|0|0|0|
|9|87|1,352,160|57,600|2,880|2,880|
|9|81|1,139,856|427,536|6,048|6,048|

All opposite checks reject. At nine corrections no pairs are possible. Opposite counts and weights are recomputed, not transferred. A separate fixed-half replay also agrees that no case survives, after its stronger admissible early cuts.

For full-rank size ten at at most one pair, the direct signed bank and scalar screen leave no counts zero and one. The exact lower rows give 3, 5, 7 and 10 templates at counts 2, 3, 4 and 5; their opposite checks total 0, 0, 0 and 424, all rejected. This last result does not exclude deficient ten-site sides.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w9-full-nine-ten-phase.cpp -o /tmp/rm9-nine
/tmp/rm9-nine 9 7 15 -1 1 0 1
/tmp/rm9-nine 9 8 3 -1 -1 0 1
/tmp/rm9-nine 9 8 15 -1 -1 0 1
for e in 3 15; do /tmp/rm9-nine 9 9 "$e" -1 1 0 0; done
g++ -O3 -std=c++20 rank-eight-d160-w9-size9-r6-k8-circuit.cpp -o /tmp/rm9-circuit
R6_TOTAL=9 R6_MAXP=1 /tmp/rm9-circuit 8 0 15 51 72 1 1 1 0
g++ -O3 -std=c++20 rank-eight-d160-w9-full-short-phase.cpp -o /tmp/rm9-short
python3 rank-eight-d160-signed-relation-direct.py 10 7 |
python3 rank-eight-d160-w9-short-hull-screen.py 10 7 |
awk '$4<=5 {print $4,$6,$7,$8,$9}' |
sort -u | while read -r k x y a b; do
  /tmp/rm9-short 9 "$k" "$x" "$y" "$a" "$b" 1
done
```
