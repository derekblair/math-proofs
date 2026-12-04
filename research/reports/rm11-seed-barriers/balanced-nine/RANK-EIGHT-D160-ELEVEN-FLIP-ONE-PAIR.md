# Eleven flips force a ten- or eleven-site side with at most one pair

This is an exact partial result at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification.

## Nine-site directions at most two pairs are impossible

The earlier [low-count](RANK-EIGHT-D160-ELEVEN-FLIP-NINE-SITE-LOW-COUNTS.md) and [ten-count](RANK-EIGHT-D160-ELEVEN-FLIP-SHORT-HULLS.md) exclusions leave only all eleven corrections on the chosen nine-site side. Then there are no collapsed pairs. The two full-rank shapes have positive extra masks 3 and 15 and weights 87 and 81. With twenty opposite occupied sites and zero opposite corrections, the exact radical means reject 576 and 247,224 feasible correlation checks, respectively.

## Refine the pair budget for the larger sides

Suppose there is no size-ten or size-eleven direction with at most one pair. Every nine-site direction consumes at least three unordered flip pairs by the preceding exclusion, and each size-ten or size-eleven direction consumes at least two. Their total pair budget is 55, so there can be at most 27 such short directions. The [length-29 residual certificate](RANK-EIGHT-D162-EIGHT-FLIP-RESIDUAL-SPLIT.md) applies to this shelf: among the exact affine code distributions with at most 28 short directions, only 18 pass the distinguished-size-eleven test. The verifier repeats the integer column inequalities and reports
```
min (3 a9 + 2 a10 + 2 a11) = 61
```
across those remaining distributions. This contradicts 55. Thus a size-ten or size-eleven direction with at most one pair exists.

## Local counts through five

Deficient sides need even counts at least six by the [local palette lemma](RANK-EIGHT-D162-FINAL-EXCLUSION.md). At full rank, apply the direct signed template banks, exact scalar/phase/moment screens and the full-rank search. Test at most two pairs on the ten-site side (slightly more than required) and at most one on the eleven-site side. All 80 screened groups at counts two through five fail, with no scalar template at counts zero or one.

| Side size | Exact groups | Scalar | Rank six after applicable early tests | Signed pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|10|25|11,016|3,614|472|896|
|11|55|65,203|27,174|5,267|8,963|

The eleven-flip branch therefore reduces to ten- or eleven-site directions with at most one pair and at least six corrections.

```bash
cd exploratory
python3 rank-eight-d160-w11-residual-pair-cap.py
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-phase-w11.cpp -o /tmp/rm9-eleven-nine
for e in 3 15; do /tmp/rm9-eleven-nine 11 11 "$e" -1 1 0 0; done
g++ -O3 -std=c++20 rank-eight-d160-full-short-phase.cpp -o /tmp/rm9-eleven-full
python3 rank-eight-d160-signed-relation-direct.py 10 7 |
  python3 rank-eight-d160-w11-short-hull-screen.py 10 7 |
  awk '$4<=5 {print $4,$6,$7,$8,$9}' | sort -u |
  while read -r k x y a b; do /tmp/rm9-eleven-full 11 "$k" "$x" "$y" "$a" "$b" 2; done
python3 rank-eight-d160-signed-relation-direct.py 11 7 |
  python3 rank-eight-d160-w11-short-hull-screen.py 11 7 |
  awk '$4<=5 {print $4,$6,$7,$8,$9,$10,$11}' | sort -u |
  while read -r k x y z a b c; do /tmp/rm9-eleven-full 11 "$k" "$x" "$y" "$a" "$b" 1 "$z" "$c"; done
```
