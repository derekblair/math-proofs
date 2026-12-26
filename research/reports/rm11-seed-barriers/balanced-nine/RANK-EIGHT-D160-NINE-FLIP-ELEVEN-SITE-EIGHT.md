# Nine-flip eleven-site sides use all nine corrections

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification.

The [count-through-seven reduction](RANK-EIGHT-D160-NINE-FLIP-ELEVEN-SITE-SEVEN.md) leaves full-rank eleven-site sides with at most one pair and eight or nine local corrections. At count eight, the signed scalar and moment bank gives 54 distinct template rows. The [radical correlation screen](RANK-EIGHT-D160-NINE-FLIP-LARGER-RADICAL-SCREEN.md) excludes eleven of these even with no pair, and in eleven of the remaining rows forces a zero-pair cap. Replay each of the 43 remaining rows at its appropriate pair cap.

The replay gives 23,847,408 scalar placements, 4,118,116 rank-six phases, 273,395 signed pins, and 326,547 opposite checks. All opposite checks reject with 20 opposite spectral sites and the actual nine-flip budget. A selected eleven-site side therefore needs all nine local corrections and cannot have a collapsed pair. Its count-nine branch remains open, as do other side sizes. The overall half-distance bound is unchanged.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w9-full-short-phase.cpp -o /tmp/rm9-w9s11
python3 rank-eight-d160-basis-only-relation-bank.py 11 7 |
python3 rank-eight-d160-w9-short-hull-screen.py 11 7 |
python3 rank-eight-d160-w9-larger-hull-radical-screen.py 9 |
awk '$2==8&&$NF>=0 {cap=$NF;if(cap>1)cap=1;print $2,$4,$5,$6,$7,$8,$9,cap}' |
sort -u | while read -r k x y z a b c cap; do
  /tmp/rm9-w9s11 9 "$k" "$x" "$y" "$a" "$b" "$cap" "$z" "$c"
done
```
