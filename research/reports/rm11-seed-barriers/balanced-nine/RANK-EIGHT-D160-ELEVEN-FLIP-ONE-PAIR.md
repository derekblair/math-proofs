# Eleven flips force a ten- or eleven-site side with at most one pair

This is an exact partial result at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification.

**Audit resolution (Dec 4):** The result below supersedes the withdrawal after the opposite-centered-weight audit. The corrected sum of the two centered weights is 128+T−3p. The [corrected low counts](RANK-EIGHT-D160-ELEVEN-FLIP-NINE-SITE-LOW-COUNTS.md) and [count-ten replay](RANK-EIGHT-D160-ELEVEN-FLIP-FULL-SHORT-LOW.md) exclude counts through ten on nine-site directions with at most two pairs. At count eleven, p=0. The [radical-half replay](RANK-EIGHT-D160-HIGH-NINE-RADICAL-REPLAYS.md) excludes weight 87. The last weight-81 row at count eleven (extra 15 positive) gives 21,969,900 scalar placements, 7,789,284 rank-six phases, and 247,224 signed pins. All 247,224 opposite checks fail using the corrected weight, 58, and 20 opposite spectral sites. Thus every nine-site direction must have at least three collapsed pairs.

For the 29-site affine code, at least 22 directions have a smaller side of size nine, ten, or eleven. If there are at least 28, the 55-pair budget forces at least one with at most one pair. It cannot have size nine. If there are at most 27, the exact length-18 residual certificate applies: assuming all ten- and eleven-site directions have at least two pairs, while nine-site directions have at least three, each admissible paired weight enumerator requires a total pair cost of at least 61, which is impossible. This proves that some ten- or eleven-site direction has at most one pair. It does not assume the absence of nine-site directions altogether.

The [deficient replays](RANK-EIGHT-D160-ELEVEN-FLIP-LARGER-DEFICIENT.md) then force that selected side to have full rank. A selected ten-site side already needs at least eight corrections from the [low-count replay](RANK-EIGHT-D160-ELEVEN-FLIP-FULL-SHORT-LOW.md). The eleven-flip branch remains open.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-phase-w11.cpp -o /tmp/rm9-nine
/tmp/rm9-nine 11 11 15 -1 1 0 0
python3 rank-eight-d160-w11-residual-pair-cap.py
```
