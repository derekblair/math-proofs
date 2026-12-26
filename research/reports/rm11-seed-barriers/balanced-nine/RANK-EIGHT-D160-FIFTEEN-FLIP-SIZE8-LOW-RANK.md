# Fifteen-flip eight-site sides have affine rank at least six

This is an exact partial result at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It follows the [low-count replay](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE8-LOW-COUNTS.md). It neither excludes eight-site sides of rank six or seven nor closes the 15-flip branch. No Lean verification is claimed.

A deficient eight-site side has even correction count. After excluding counts through ten, it must have (k=12) or (14); the total budget is 15.

At affine rank at most four the [local shape census](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-RANK.md) leaves only the rank-three weight-16 case and the rank-four weight-40 case, both at (k=14). Weight 40 has no signed pins in the old local replay at (j=0,1), the entire current range. If the weight is 16, the opposite centered weight is (127-3p) and the opposite count is (1-p). By the reflected correlation identity it requires (U_o\ge28), independent of (p). But the opposite row has at most (1+3p\le4) centered zeros.

For affine rank five use the [signed shape and projection census](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-RANK5.md). The (k=12) shapes have no signed pins for any (j\le3), and at (k=14) the weight-52, 88 and 100 shapes also have no pins for either admissible (j). Weight 112 already violates correlation at the weaker 17-flip bound. The local scalar, phase and signed pin tests are unchanged. Only weight 64 or 76 at (k=14) needs new opposite mean checks.

The opposite side now has 17 spectral sites, centered weight (143-3p-w), and count (1-p). The six exact four-slot lifted replays use the old quotient multiplicities and signed affine representatives. They apply the two-fiber affine difference cuts and the opposite mean test with the new support size and parameters.

| Centered weight | Groups | Quotient orbits | Scalar | Rank six | Pins | Opposite mean checks |
|---:|---:|---:|---:|---:|---:|---:|
|64|2|429|71145|55940|308|356|
|76|4|427|163455|117485|1936|2096|

There are no opposite mean passes.

## Replay

From `exploratory/`, with assertions enabled:
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-lowrank-projection.cpp -o /tmp/rm9-five-proj
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-r5-means.cpp -o /tmp/rm9-five-lift
while read -r w b x y s t; do
  for j in 0 1; do
    /tmp/rm9-five-proj 5 14 "$j" "$b" "$x" "$y" "$s" "$t" |
      python3 rank-eight-d160-w17-size8-lowrank-projection-orbits.py 5 "$x" "$y" "$s" "$t" > /tmp/rm9-five-rows
    /tmp/rm9-five-lift 14 "$w" "$b" "$(wc -l < /tmp/rm9-five-rows)" "$x" "$y" "$s" "$t" < /tmp/rm9-five-rows
  done
done <<'ROWS'
64 0 3 29 1 -1
76 1 3 12 -1 1
76 1 3 5 1 1
ROWS
```
