# Nine-flip short sides are full-rank, and ten sites leave one template

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification.

The [short-side reduction](RANK-EIGHT-D160-NINE-FLIP-NINE-SITE-EXCLUDED.md) gives a side of size ten, eleven or twelve with at most one collapsed pair. The earlier checks already force rank seven on [ten sites](RANK-EIGHT-D160-NINE-FLIP-DEFICIENT-HULLS.md) and [eleven sites](RANK-EIGHT-D160-NINE-FLIP-ELEVEN-SITE-RANK.md). A twelve-site side has rank at least five and [rank six fails](RANK-EIGHT-D160-NINE-FLIP-TWELVE-SITE-RANK-SIX.md). The remaining rank-five bank has 21 unsigned and 272 signed affine configurations, from the [basis-only enumerator](exploratory/rank-eight-d160-basis-only-relation-bank.py). The local scalar and moment screen rejects all 272 at both admissible deficient counts, six and eight. Thus all selected short sides are full-rank.

A selected ten-site side already needs at least six local corrections. At full rank the 27 signed shapes, after scalar and moment tests and phase-mode deduplication, give the following counts. All rows use at most one pair, with cap zero when k=9. The opposite side has 21 occupied spectral sites and the actual nine-flip budget.

| Corrections | Exact groups | Scalar | Rank six | Signed pins | Opposite checks |
|---:|---:|---:|---:|---:|---:|
|6|13|176,696|58,858|5,686|10,872|
|7|11|598,613|127,937|8,608|10,747|
|8, checked subset|14|4,030,077|479,477|33,518|37,794|
|9|12|5,927,651|1,044,888|52,081|52,081|

None survived. The single unclosed row is count eight, normalized extra points 63 and 71 with signs + and − respectively, centered weight 74. Eleven- and twelve-site full-rank searches remain unfinished.

```bash
set -euo pipefail
cd exploratory
python3 rank-eight-d160-basis-only-relation-bank.py 12 5 |
python3 rank-eight-d160-w9-size12-deficient-screen.py 12 5

g++ -O3 -std=c++20 rank-eight-d160-w9-full-short-phase.cpp -o /tmp/rm9-w9short
python3 rank-eight-d160-signed-relation-direct.py 10 7 |
python3 rank-eight-d160-w9-short-hull-screen.py 10 7 |
awk '$4>=6 {print $4,$6,$7,$8,$9}' |
sort -u | while read -r k x y a b; do
  if [ "$k $x $y $a $b" = '8 63 71 1 -1' ]; then continue; fi
  cap=1; if [ "$k" -eq 9 ]; then cap=0; fi
  /tmp/rm9-w9short 9 "$k" "$x" "$y" "$a" "$b" "$cap"
done
```
