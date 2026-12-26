# Low-correction checks on eleven- and twelve-site sides at nine flips

This is an exact partial result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification. It applies to full-rank sides with at most one pair in the [nine-flip reduction](RANK-EIGHT-D160-NINE-FLIP-FULL-RANK-SHORT-SIDES.md).

The [basis-only signed relation bank](RANK-EIGHT-D160-NINE-FLIP-ELEVEN-SITE-RANK.md) and the local scalar and moment tests give the following low-count cases. The full-rank driver now accepts a fourth extra point when there are twelve sites. It includes all four points in the signed-column permutation key, so the positive-subset symmetry preserves the full template. The opposite side has 20 or 19 occupied spectral sites, respectively, and the exact nine-flip budget.

| Sites | Local corrections | Groups tested | Scalar | Rank six | Signed pins | Opposite checks |
|---:|---:|---:|---:|---:|---:|---:|
|11|2|3|22|12|0|0|
|11|3|8|485|41|32|64|
|11|4, checked subset|20|6,038|3,266|128|256|
|11|5|23|57,762|21,709|4,221|7,205|
|12|1|6|6|2|1|2|
|12|2|29|145|25|13|26|
|12|3, checked subset|69|1,395|540|198|344|

All opposite checks reject. The scalar screen has no eleven-site rows at counts zero and one, or twelve-site rows at count zero. Thus eleven sites rule out counts 0–3 and 5; twelve sites rule out counts 0–2. The unclosed low-count templates are eleven-site count 4, extras 57,62,119 all positive, centered weight 82, and twelve-site count 3, extras 9,14,57,119 all positive, centered weight 75. Neither larger-size branch is closed.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w9-full-short-phase.cpp -o /tmp/rm9-w9s11
g++ -O3 -std=c++20 rank-eight-d160-w9-size12-full-phase.cpp -o /tmp/rm9-w9s12

python3 rank-eight-d160-basis-only-relation-bank.py 11 7 |
python3 rank-eight-d160-w9-short-hull-screen.py 11 7 |
awk '$4<=5 {print $4,$6,$7,$8,$9,$10,$11}' |
sort -u | while read -r k x y z a b c; do
  if [ "$k $x $y $z $a $b $c" = '4 57 62 119 1 1 1' ]; then continue; fi
  /tmp/rm9-w9s11 9 "$k" "$x" "$y" "$a" "$b" 1 "$z" "$c"
done

python3 rank-eight-d160-basis-only-relation-bank.py 12 7 |
python3 rank-eight-d160-w9-short-hull-screen.py 12 7 |
awk '$4<=3 {print $4,$6,$7,$8,$9,$10,$11,$12,$13}' |
sort -u | while read -r k x y z t a b c d; do
  if [ "$k $x $y $z $t $a $b $c $d" = '3 9 14 57 119 1 1 1 1' ]; then continue; fi
  /tmp/rm9-w9s12 9 "$k" "$x" "$y" "$a" "$b" 1 "$z" "$c" "$t" "$d"
done
```
