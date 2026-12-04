# Five and seven flips rule out unpaired eleven-site sides

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification.

The [short-direction result](RANK-EIGHT-D160-FEW-FLIPS-ZERO-PAIR-DIRECTIONS.md) forces at least twenty full-rank, zero-pair directions with smaller sides of size 11–14 at five flips, or at least seven with size 11–13 at seven flips. None of those directions can have size eleven.

The basis-only rank-seven signed bank and the scalar and moment screen give no local counts zero or one. The exact replays below use no collapsed pairs and the true opposite side sizes, respectively 24 and 22, with their own total flip budgets.

| Total flips | Local count | Groups | Scalar | Rank six | Signed pins and opposite checks |
|---:|---:|---:|---:|---:|---:|
|5|2|3|8|0|0|
|5|3|8|180|32|32|
|5|4|21|2,291|1,737|256|
|5|5|23|14,145|4,904|1,542|
|7|2|3|8|0|0|
|7|3|8|180|32|32|
|7|4|21|2,291|1,821|256|
|7|5|23|14,145|7,299|2,984|
|7|6|41|145,210|67,698|9,024|
|7|7|35|756,934|329,058|53,308|

Every opposite check rejects. The selected unpaired sides must have size 12–14 at five flips or 12–13 at seven flips, in both cases at full rank. This does not rule out eleven-site directions with one or more collapsed pairs.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-few-flip-full-short-phase.cpp -o /tmp/rm9-few
for t in 5 7; do
  python3 rank-eight-d160-basis-only-relation-bank.py 11 7 |
  python3 rank-eight-d160-w9-short-hull-screen.py 11 7 |
  awk -v t="$t" '$4<=t {print $4,$6,$7,$8,$9,$10,$11}' |
  sort -u | while read -r k x y z a b c; do
    /tmp/rm9-few "$t" "$k" "$x" "$y" "$a" "$b" 0 "$z" "$c"
  done
done
```
