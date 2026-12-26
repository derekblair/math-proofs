# Rank-five eight-site directions are excluded

This closes the two remaining rank-five cases in the [17-flip, half-distance-160 reduction](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-RANK5.md). It does not exclude rank six, reduce the distance cap, or settle [the full problem](https://arxiv.org/html/2610.17897v2#S4). No Lean verification is claimed.

Both remaining cases had 16 local corrections and no occupied paired corrections on the small side. The prior quotient census yields 18 signed orbits at centered weight 52, and 112 at weight 64. Keep those orbits and the prior affine-shear anchors.

For this lift, choose a representative for one designated coset under the six linear maps of the two-dimensional period. This fixes period coordinate zero and thus preserves every anchor. Retain all lifts in the other cosets. For each nonzero period-frequency shift (v), the difference (q(x,v)+q(x,0)) of a quadratic phase on the two frequency fibers must be affine in the five quotient coordinates. Test all 64 affine possibilities as each cut forces a phase bit. The search still rechecks all palette values, the period XOR, rank and signed pins at leaves.

For each opposite radical-mean cut, track all signed means that are still possible with the remaining ordinary loss count. Summing their minimal and maximal contributions to the number of opposite spectral sites can only relax the true joint constraint. Reject when that interval excludes 15, and run the previous exact leaf checks on surviving assignments.

| Centered weight | Quotient orbits | Scalar lifts | Rank six | Pins | Opposite means checks | Surviving |
|---:|---:|---:|---:|---:|---:|---:|
|52|18|7526|4062|192|384|0|
|64|112|40101|31748|1048|2096|0|

The replay shards are consecutive blocks of at most eight quotient representatives; their input ranges cover all indices without gaps or overlaps.

## Replay

Run from `exploratory/` with assertions enabled. Sharding the canonical output into consecutive eight-row blocks gives the same totals and makes interruption and resumption easy.
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-lowrank-projection.cpp -o /tmp/rm9-r5-proj
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r5-means-affine.cpp -o /tmp/rm9-r5-affine
while read -r w b expected x y s t; do
  /tmp/rm9-r5-proj 5 16 0 "$b" "$x" "$y" "$s" "$t" |
    python3 rank-eight-d160-w17-size8-lowrank-projection-orbits.py 5 "$x" "$y" "$s" "$t" |
    /tmp/rm9-r5-affine 16 "$w" "$b" "$expected" "$x" "$y" "$s" "$t"
done <<'ROWS'
52 1 18 3 28 1 1
64 0 112 3 29 1 -1
ROWS
```
