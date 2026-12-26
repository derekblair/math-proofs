# Nine flips require full affine rank on a ten-site side with at most one pair

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not a Lean proof. The [short-side replay](RANK-EIGHT-D160-NINE-FLIP-NINE-SITE-EXCLUDED.md) leaves sides of size 10–12 with at most one pair. All such size-ten sides have affine rank seven and need at least six corrections. At size eleven the result rules out ranks four and six, but does not rule out rank five.

Distinct ten and eleven sites have affine rank at least four. At rank four, enumerate unsigned point sets in F₂⁴ modulo translations and elementary transvections. Those generate the affine group. Normalize an affine basis to the standard basis with positive signs, then exhaust all signs on the other points, without needing any further stabilizer reduction. This yields three unsigned orbits at either size, or 96 signed rows at size ten and 192 at size eleven. The deficient-rank palette rules leave only even local counts 6 and 8. At rank four the local phase correction is zero: a quadratic supported on a subspace of codimension three vanishes identically. The exact scalar and moment screen eliminates every rank-four signed row. The direct rank-five bank of 61 signed size-ten shapes also gives zero survivors.

At rank six, the direct signed banks and local scalar screen leave the following groups, split by whether zero or one local correction lies on a collapsed pair. The opposite side has 21 spectral sites at size ten, and 20 at size eleven. Every opposite test rejects. These checks do not use the former erroneous opposite energy filter.

| Sites | Local count | Groups | Projected | Scalar | Rank six | Pins | Opposite checks |
|---:|---:|---:|---:|---:|---:|---:|---:|
|10|6|2|0|0|0|0|0|
|10|8|32|93,690|147,455|104,439|0|0|
|11|6|2|912|912|0|0|0|
|11|8|68|99,515|143,551|111,891|2,640|2,640|

The full-rank result for ten sites then follows by combining this with the [full-rank count-through-five replays](RANK-EIGHT-D160-NINE-FLIP-NINE-SITE-EXCLUDED.md). No exclusion of all ten-, eleven-, or twelve-site sides is claimed.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w9-short-r6-means.cpp -o /tmp/rm9-w9r6

for s in 10 11; do
  python3 rank-eight-d160-r4-signed-hull-bank.py "$s" |
  python3 rank-eight-d160-w9-short-hull-screen.py "$s" 4
done
python3 rank-eight-d160-signed-relation-direct.py 10 5 |
python3 rank-eight-d160-w9-short-hull-screen.py 10 5

for s in 10 11; do
  python3 rank-eight-d160-signed-relation-direct.py "$s" 6 |
  python3 rank-eight-d160-w9-short-hull-screen.py "$s" 6 |
  while read -r sz r w k mode rest; do
    read -r -a v <<< "$rest"
    n=$((sz-7)); args=()
    for ((i=0;i<n;i++)); do args+=("${v[i]}" "${v[n+i]}"); done
    b=-1; f=0
    if [ "$mode" = flag ]; then b="${v[2*n]}"; f="${v[2*n+1]}"; fi
    for j in 0 1; do
      R6_TOTAL=9 R6_MAXP=1 /tmp/rm9-w9r6 "$sz" "$k" "$j" "$w" "$b" "$f" "${args[@]}"
    done
  done
done
```
