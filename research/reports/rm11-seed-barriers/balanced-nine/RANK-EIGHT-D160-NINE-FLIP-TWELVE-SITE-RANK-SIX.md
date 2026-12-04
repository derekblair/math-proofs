# Nine-flip twelve-site sides cannot have affine rank six

This is a partial exact result at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is not Lean verification. It applies to the selected short sides with at most one collapsed pair.

A twelve-site side has rank at least five. The overall minimum smaller-side size is at least nine, so every nonconstant character has absolute sum at most 13. If the twelve-site side is deficient, each nontrivial annihilator character and its two extensions force the absolute signed count on the opposite nineteen sites to be exactly one. For a quotient of size q, with occupancies cᵢ and r=19 mod q, Parseval gives q∑cᵢ²−19²=q−1. The integer minimum is r(q−r), so equality requires r=1 or q−1; for a power of two q this implies q≤4. Thus only ranks five, six and seven were possible.

For rank six, the [basis-only signed bank](RANK-EIGHT-D160-NINE-FLIP-ELEVEN-SITE-RANK.md) has 759 rows. The deficient-rank palette restricts the local correction count to six or eight. The exact scalar and moment screen gives three and 114 signed shape/phase rows. For each, replay zero and one locally occupied pairs. The opposite side has 19 occupied spectral sites. The checks use the actual T=9 budget and do not rely on an opposite energy filter.

| Local count | Groups | Projected | Scalar | Rank six | Pins | Opposite checks |
|---:|---:|---:|---:|---:|---:|---:|
|6|6|4,116|4,116|1,890|0|0|
|8|228|337,320|510,103|343,884|1,596|3,192|

All opposite checks reject. The rank-five and full-rank cases remain separate.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w9-size12-r6-means.cpp -o /tmp/rm9-w9s12r6
python3 rank-eight-d160-basis-only-relation-bank.py 12 6 |
python3 rank-eight-d160-w9-larger-deficient-screen.py 12 6 |
while read -r sz r w k mode rest; do
  read -r -a v <<< "$rest"
  n=$((sz-7)); args=()
  for ((i=0;i<n;i++)); do args+=("${v[i]}" "${v[n+i]}"); done
  b=-1; f=0
  if [ "$mode" = flag ]; then b="${v[2*n]}"; f="${v[2*n+1]}"; fi
  for j in 0 1; do
    R6_TOTAL=9 R6_MAXP=1 /tmp/rm9-w9s12r6 "$sz" "$k" "$j" "$w" "$b" "$f" "${args[@]}"
  done
done
```
