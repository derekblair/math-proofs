# Eleven flips: deficient ten- and eleven-site directions excluded

This is an exact partial result for the eleven-flip branch at half-distance 160 of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is not a Lean proof. The full eleven-flip branch and the 160 distance cap are unchanged.

The [short-direction reduction](RANK-EIGHT-D160-ELEVEN-FLIP-NINE-SITE-LOW-COUNTS.md) supplies a nine- or ten-site side with at most two pairs, or an eleven-site side with at most one. By the [affine hull ranks](RANK-EIGHT-D160-ELEVEN-FLIP-SHORT-HULLS.md), a ten-site side has rank at least five and an eleven-site side at least six. This replay shows the larger sides in this reduction must have full rank seven. It does not assume that a ten-site side has at most one pair.

## Local tests and coverage

Use the deficient-rank low-count and odd-count tests of the [nine-site reduction](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-LOW-COUNTS.md): they depend on the vanishing centered term off the annihilator of the spatial period, not on the number of spectral sites. This leaves even local correction counts 6, 8, and 10. For the two deficient ranks enumerate the direct signed relation banks, using all 61 rank-five ten-site, 58 rank-six ten-site, and 195 rank-six eleven-site classes. Apply the scalar and necessary moment tests to each projected palette. For rank five the phase difference on the hull is a constant flag; for rank six the solver also permits the half-XOR mode or a flag affine on the hull.

For each remaining shape enumerate projected occupied ordinary and paired correction counts, recording signs for the latter. Lift each occupied coset to its four or two distinct sites and check the palette and the rank-six quadratic phase; then check signed pins, an opposite-side correlation upper bound, and exact opposite means as needed. The rank-six projection also tests the quadratic polar form restricted to the six-coordinate hull. Indeed a rank-six alternating form restricts to rank at least four on a codimension-one subspace. On the hull the signed palette forces the candidate phase, so this is a necessary check. Neither driver uses the former opposite energy filter. The mean tests here use the actual opposite site counts 19 and 18 respectively.

At rank five only two count-ten weight-44 templates survive the shape screen. A local count of ten leaves at most one pair out of eleven total corrections. In order (extras 15/23/27/28; extras 3/5/9/17), the zero-pair and one-pair scalar lift counts are (2,305, 47,937) and (12,524, 82,489). All have zero signed pins.

At rank six the full allowed pair caps are tested. The last column counts correlation survivors submitted to the opposite mean test, not distinct complete truth tables.

| Sites | Local count | Groups | Projected | Scalar | Rank six | Pins | Opposite checks |
|---:|---:|---:|---:|---:|---:|---:|---:|
|10|6|3|0|0|0|0|0|
|10|8|48|216,643|369,878|261,562|0|0|
|10|10|74|1,495,866|4,659,877|3,843,953|21,276|28,272|
|11|6|2|912|912|0|0|0|
|11|8|68|99,515|143,551|111,891|2,640|5,280|
|11|10|222|2,247,483|7,079,215|5,999,710|60,910|39,366|

No opposite check survived.

## Replay

From the exploratory directory, with assertions enabled:

```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w11-size10-r5-projection.cpp -o /tmp/rm9-w11-r5-project
g++ -O3 -std=c++20 rank-eight-d160-w11-size10-r5-means.cpp -o /tmp/rm9-w11-r5-lift
g++ -O3 -std=c++20 rank-eight-d160-w11-short-r6-means.cpp -o /tmp/rm9-short-r6

for j in 0 1; do
  /tmp/rm9-w11-r5-project 5 10 "$j" 1 15 23 27 28 -1 -1 -1 1 |
  /tmp/rm9-w11-r5-lift 10 44 1 "$((71+1399*j))" 15 23 27 28 -1 -1 -1 1
  /tmp/rm9-w11-r5-project 5 10 "$j" 1 3 5 9 17 1 1 1 1 |
  /tmp/rm9-w11-r5-lift 10 44 1 "$((493+1987*j))" 3 5 9 17 1 1 1 1
done

for s in 10 11; do
  python3 rank-eight-d160-signed-relation-direct.py "$s" 6 |
  python3 rank-eight-d160-w11-short-hull-screen.py "$s" 6 |
  while read -r sz r w k mode rest; do
    read -r -a v <<< "$rest"
    n=$((sz-7))
    args=()
    for ((i=0;i<n;i++)); do args+=("${v[i]}" "${v[n+i]}"); done
    b=-1; f=0
    if [ "$mode" = flag ]; then b="${v[2*n]}"; f="${v[2*n+1]}"; fi
    cap=$((12-s))
    if [ "$cap" -gt "$((11-k))" ]; then cap=$((11-k)); fi
    for ((j=0;j<=cap;j++)); do
      R6_TOTAL=11 R6_MAXP="$cap" /tmp/rm9-short-r6 "$sz" "$k" "$j" "$w" "$b" "$f" "${args[@]}"
    done
  done
done
```
