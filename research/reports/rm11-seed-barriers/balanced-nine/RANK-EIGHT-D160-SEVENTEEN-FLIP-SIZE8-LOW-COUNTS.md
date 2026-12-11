# Eight-site sides at 17 flips: local counts 7 through 9 excluded

This advances the remaining size-eight branch of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4) at half-distance 160 and 17 flips. It does not close the 17-flip case or improve the distance cap. The calculations are exact and not Lean-verified.

## Full affine rank: seven and nine corrections

The signed eight-site basis normalizes to eight positive coefficients. Its centered spatial row has weight 85. The eight peak frequencies give the exact degree cuts used in the earlier [size-eight replay](RANK-EIGHT-D162-TWELVE-FLIP-EIGHT-SITE-EXCLUSION.md). Normalize negative positions using axis permutations and enumerate the positive positions by the degree cuts and the forced XOR. Reconstruct the quadratic phase and test the signed pins. Let (j) count occupied paired positions on this side and (p) count all collapsed pairs. The opposite side now has 15 spectral sites, centered spatial weight (60-3p), and (17-p-k) corrections. The opposite correlation requirement becomes
[
 U ge 2k-12+4p.
]
The signed opposite mean test from the earlier proof applies with the new count, weight and threshold. The simple replay explicitly places the missing paired sites and ordinary losses. The bitset replay imposes the same ordinary loss constraints by exact cardinality cuts, after placing the special sites.

At seven corrections all eight possible occupied counts were tested. In aggregate there are 34,292 scalar placements, 32,308 rank-six phases and 1,044 signed pins; only (j=3) passes the pins. Its (U=14) requires (p=3) exactly, and no opposite mean assignment exists.

At nine corrections, (j=8) is impossible: direct character sums on the 43 centered zeros give a largest nonconstant absolute coefficient of 27, so (Ule(43+27)/2=35), whereas (pge8) requires (Uge38). For (0le jle7), the exact replay gives 1,613,065 scalar placements, 1,397,121 rank-six phases, 34,236 pin passes, and 18,660 placements reaching the minimum correlation at (p=j). Across actual (p) the latter yield 30,543 opposite mean checks, none successful.

## Deficient affine rank: eight corrections

A deficient side needs an even count. The [local shape and phase enumeration](RANK-EIGHT-D160-SEVENTEEN-FLIP-SHORT-DIRECTIONS.md) leaves only rank six with centered weight 82 (nonzero XOR) or 112 (changed phase) at (k=8). In general for a small centered weight (a), the necessary correlation is (Uge 2k+2(a-103)/3+4p). Weight 112 asks for at least 22, while there are only 16 centered zeros.

For weight 82 the only two normalized shapes have positive extra coefficient at 3 or 7. The period is one-dimensional. The projection chooses signed multiplicities in its two-site cosets, uses the forced count parity on the spectral hull, and then lifts against the other 64 frequencies. A shear fixes an occupied slot at period coordinate zero in every successively independent occupied coset. All occupied paired counts from zero through eight are included. There are 27,336 projected rows and 48,672 scalar lifts across the two shapes; 37,872 phases have rank six. None passes the signed pins.

## Replay

From `exploratory/`, compile with assertions enabled:
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-full-peak-means.cpp -o /tmp/rm9-w17-full
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-full-peak-means-bitset.cpp -o /tmp/rm9-w17-full-bit
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r6-half-projected.cpp -o /tmp/rm9-w17-half
for j in {0..7}; do /tmp/rm9-w17-full 7 "$j"; done
/tmp/rm9-w17-full-bit 9 0
for j in {1..7}; do /tmp/rm9-w17-full 9 "$j"; done
for e in 2 3; do
  for j in {0..8}; do /tmp/rm9-w17-half 8 "$j" "$e" 82 1; done
done
```

## Full affine rank: 13, 15 and 17 corrections

For these three high local counts it is cheaper to enumerate the opposite fifteen-site side. For each (0le ple17-k), use opposite weight (60-3p) and count (k'=17-p-k). In all cases (k'le4), so the opposite side must have full affine rank by the [low-correction lemma](RANK-EIGHT-D162-FOUR-FLIPS-EXCLUDED.md).

The affine-basis exchange method visits 1,788,661 unsigned representatives and 228,948,608 signed rows. There are exactly three surviving scalar-prefiltered parameter pairs. All 6,980 exact replay keys match the generator output, and none passes the signed pins.

| Opposite (k') | Opposite weight | Prefiltered | Scalar placements | Rank six | Pins |
|---:|---:|---:|---:|---:|---:|
|2|60|1187|912|912|0|
|3|57|207|5520|5520|0|
|4|60|5586|172796|151448|0|

```bash
g++ -O3 -std=c++20 rank-eight-d160-w17-opp-target-shapes.cpp -o /tmp/rm9-w17-opp-shapes
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-full-high-k-opp-cuts.cpp -o /tmp/rm9-w17-opp-cuts
printf '%s\n' '0 48' '0 54' '0 60' '1 51' '1 57' '2 54' '2 60' '3 57' '4 60' > /tmp/rm9-w17-opp-targets
/tmp/rm9-w17-opp-shapes 7 4 /tmp/rm9-w17-opp-targets | /tmp/rm9-w17-opp-cuts 7
```

Only 11 corrections remain for the full-rank eight-site branch. Deficient branches with 10, 12, 14 or 16 corrections are not excluded here.
