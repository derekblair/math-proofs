# Nine flips force a nine- through twelve-site side with at most one pair

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It does not exclude the nine-flip branch or provide Lean verification.

At T=9 total flips the full support has 31 signed spectral sites. Sizes at most seven still fail the local conditions: sizes at most five give no permissible local shape, and sizes six and seven require at least twelve corrections. For size eight at deficient rank, the relevant counts at most eight were excluded by the local tests used in the [eleven-flip reduction](RANK-EIGHT-D160-ELEVEN-FLIP-SHORT-DIRECTIONS.md); it uses only local tests and necessary correlation for this transfer. The required correlation increases by four when T decreases from eleven to nine. Do not transfer any opposite means between different totals.

At full affine rank, size eight leaves local counts seven and nine. With seven corrections, all six exact peak and occupied-pair cases have zero signed pins. With nine, no pair is possible. In the two respective peak cases the solver gives 48,600 and 13,346 scalar placements, eventually 1,080 and 186 signed pins. The opposite side has 23 spectral sites and centered weight 52−3p. The required correlation is 2k+4+4p, so only 135 of the latter tests reach the opposite mean search. All 135 fail. These are new replays with actual opposite size and correction budget.

The resulting binary affine evaluation code has length 31, dimension nine, distinct columns, and contains the all-ones word. It has minimum nonzero weight at least nine. Exact paired weight-enumerator replay using the second moment and all even MacWilliams coefficients leaves 301,027 nonnegative integer enumerators at minimum weight nine or more. Every such enumerator has at least 25 complementary pairs of weights with smaller weight from nine through twelve. The total budget of collapsed pairs is only `binom(9,2)=36`, so at most eighteen of these directions can have two or more. At least seven of the 25 directions have at most one pair.

The same table strengthens if more small sides are excluded: minimum weight at least eleven gives 66 short directions, and minimum weight at least twelve gives at least 68 size-twelve directions. These are necessary enumerator bounds, not code construction results. The seven- and five-flip branches also exclude sides at most eight: for size eight only count seven can enter at seven flips, and its local controls had zero pins without opposite tests. No global distance improvement follows yet.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w9-size8-r7-phase.cpp -o /tmp/rm9-nine-size8
for j in 0 1 2; do for n in 0 2; do /tmp/rm9-nine-size8 7 "$j" "$n"; done; done
for n in 1 3; do /tmp/rm9-nine-size8 9 0 "$n"; done
g++ -O3 -std=c++20 rank-eight-d160-short-shelf-counts.cpp -o /tmp/rm9-shelf
for lo in 9 10 11 12; do /tmp/rm9-shelf 31 "$lo" 12; done
```
