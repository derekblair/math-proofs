# Nine flips force at least fourteen unpaired twelve-site directions

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification.

The [previous short-direction reduction](RANK-EIGHT-D160-NINE-FLIP-FULL-RANK-SHORT-SIDES.md) gives sides of size 10–12 with at most one collapsed pair. An eleven-site side needs all nine local corrections by the [count-eight replay](RANK-EIGHT-D160-NINE-FLIP-ELEVEN-SITE-EIGHT.md). Its final count-nine replay exhausts the 32 scalar-compatible rows remaining after the radical bound and rules out each at zero pairs. This gives 19,278,505 scalar placements, 6,582,375 rank-six phases and 580,413 opposite mean checks, all rejected.

For ten sites, all but one row had already failed. The last row is count eight, extras 63 and 71 with signs + and −, and centered weight 74. At the distinguished peak it allows zero, two, or four positive correction terms. Exhaust the sixteen four-bit prefixes for the first mode, sixteen positive-orbit residues for the second, and 32 for the third. Their respective scalar totals are 366,012, 1,239,176 and 922,780; the opposite checks total 10,944, 111,584 and 57,144, all rejected at the actual pair budgets.

It follows that every direction of size nine, ten or eleven consumes at least two of the 36 collapsed-pair budget. Let a_j count directions of smaller-side size j. A strengthened exact weight-enumerator replay shows that `2*(a9+a10+a11)+a12 >= 50` over all 301,027 admissible length-31 paired weight enumerators of minimum size nine. The bound uses the second moment and all even MacWilliams coefficients. If Z of the twelve-site directions have zero collapsed pairs, the actual pair cost is at least the left-hand side minus Z. Hence `Z >= 50-36 = 14`.

All these selected twelve-site sides have full affine rank. It now suffices to handle size twelve with **zero pairs**, not the preceding one-pair cap. That branch remains open and the overall half-distance bound is unchanged.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w9-short-weighted.cpp -o /tmp/rm9-weighted
/tmp/rm9-weighted 31 9 12
g++ -O3 -std=c++20 rank-eight-d160-w9-full-short-phase.cpp -o /tmp/rm9-w9short
for i in {0..15}; do
  R7_POS_QTY=0 R7_NPRE=4 R7_BPRE="$i" /tmp/rm9-w9short 9 8 63 71 1 -1 1
  R7_POS_QTY=2 R7_POS_TOTAL=16 R7_POS_INDEX="$i" /tmp/rm9-w9short 9 8 63 71 1 -1 1
done
for i in {0..31}; do
  R7_POS_QTY=4 R7_POS_TOTAL=32 R7_POS_INDEX="$i" /tmp/rm9-w9short 9 8 63 71 1 -1 1
done
python3 rank-eight-d160-basis-only-relation-bank.py 11 7 |
python3 rank-eight-d160-w9-short-hull-screen.py 11 7 |
python3 rank-eight-d160-w9-larger-hull-radical-screen.py 9 |
awk '$2==9&&$NF>=0 {print $4,$5,$6,$7,$8,$9}' |
sort -u | while read -r x y z a b c; do
  /tmp/rm9-w9short 9 9 "$x" "$y" "$a" "$b" 0 "$z" "$c"
done
```
