# Nine-flip eleven-site sides need eight or nine corrections

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not a Lean proof.

By the [short-side and hull reduction](RANK-EIGHT-D160-NINE-FLIP-FULL-RANK-SHORT-SIDES.md), the selected eleven-site side has full affine rank and at most one collapsed pair. The scalar and moment screen gives no rows at counts zero and one. The [earlier low-count replay](RANK-EIGHT-D160-NINE-FLIP-LARGER-LOW-COUNTS.md) left just one count-four footprint: extras 57, 62, and 119 all positive, centered weight 82. Its exact replay gives 896 scalar placements, 608 signed pins, and 736 opposite checks, all rejected. This completes counts through five.

For counts six and seven the scalar screen gives 41 and 35 signed rows. The [radical correlation screen](RANK-EIGHT-D160-NINE-FLIP-LARGER-RADICAL-SCREEN.md) eliminates four and two, respectively, and clips the pair cap of the remaining rows. Every exact replay uses the actual nine-flip opposite budget and 20 opposite spectral sites.

| Corrections | Exact groups | Scalar placements | Rank six | Signed pins | Opposite checks |
|---:|---:|---:|---:|---:|---:|
|4|21|6,934|3,874|736|992|
|6|37|618,204|246,966|31,988|41,012|
|7|33|3,518,756|1,230,861|136,124|189,432|

None survive. Counts eight and nine, and the other short-side sizes, still require additional work. The overall half-distance bound is unchanged.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w9-full-short-phase.cpp -o /tmp/rm9-w9s11
/tmp/rm9-w9s11 9 4 57 62 1 1 1 119 1
python3 rank-eight-d160-basis-only-relation-bank.py 11 7 |
python3 rank-eight-d160-w9-short-hull-screen.py 11 7 |
python3 rank-eight-d160-w9-larger-hull-radical-screen.py 9 |
awk '($2==6||$2==7)&&$NF>=0 {cap=$NF;if(cap>1)cap=1;print $2,$4,$5,$6,$7,$8,$9,cap}' |
sort -u | while read -r k x y z a b c cap; do
  /tmp/rm9-w9s11 9 "$k" "$x" "$y" "$a" "$b" "$cap" "$z" "$c"
done
```
