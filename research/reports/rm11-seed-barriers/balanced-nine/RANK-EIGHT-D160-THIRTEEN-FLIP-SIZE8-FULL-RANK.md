# Thirteen flips exclude full-rank eight-site sides

This partial result concerns half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). The [short-direction reduction](RANK-EIGHT-D160-THIRTEEN-FLIP-SHORT-DIRECTIONS.md) still allows an eight-site side of deficient rank, or a nine- or ten-site side. This is exact replay, not Lean verification.

A full affine-rank eight-site side has centered weight 85. The [local palette](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE8-LOW-COUNTS.md) leaves odd local correction counts 7, 9, 11, or 13. At count seven the local sign-pin replay gives at most 14 for the opposite correlation upper bound and requires at least three occupied pairs. The old 15-flip threshold is already at least 18 in that case, so the stronger 13-flip threshold rules it out.

For the other counts the opposite side has 19 sites, centered weight 60−3p and 13−p−k corrections. The required correlation is 2k−4+4p. The exact cardinality solver generates the local rows. Only the quadratic phase and signed pins enter the upper bound. To reconstruct the phase, the sign in the scalar palette is determined modulo 16: an accepted scalar has negative phase exactly when it is 4 modulo 16. Within a fixed negative-count parity, changing the second binary digit of that count toggles the sign. At support XOR zero, the second-bit polynomial contributes the alternating matrix obtained by summing xxᵀ without its diagonal. The signed first coordinate sums, reduced modulo four, give its linear coefficients. The code reconstructs and checks the older scalar-by-scalar formula on regular sampled leaves as a control.

At count 13, p=0. The all-high peak case (five negatives at every peak) has zero local pins from the earlier all-high search. In the case with minimum peak count three, three of the four original local shards give upper bound at most 20, strictly below 22; the fourth is replayed at the new opposite size. It is split into residues 0, 4, 8, 12 modulo 16. The new solver can count symmetric rows more than once; the entries below are check counts, not inequivalent cases.

| Count | New replay groups | Scalar placements | Rank-six phases | Signed pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|9|10|331,643|279,106|3,776|1,647|
|11|6|3,536,621|2,952,136|96,645|2,616|
|13|4|1,550,248|1,314,354|153,652|3,840|

For counts nine and eleven the groups exhaust all admissible occupied-pair counts and both possible minimum peak counts. All opposite mean checks for all three displayed counts fail.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w13-size8-r7-phase.cpp -o /tmp/rm9-13-full
for j in {0..4}; do for n in 1 3; do /tmp/rm9-13-full 9 "$j" "$n"; done; done
for j in {0..2}; do for n in 2 4; do /tmp/rm9-13-full 11 "$j" "$n"; done; done
for i in 0 4 8 12; do R7_COUNT=16 R7_INDEX="$i" /tmp/rm9-13-full 13 0 3; done
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-peak-packed-shards.cpp -o /tmp/rm9-13-compare
for i in {0..3}; do R7_COUNT=4 R7_INDEX="$i" /tmp/rm9-13-compare 13 0 3; done
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-peak-equal.cpp -o /tmp/rm9-13-high
/tmp/rm9-13-high 13 0 5
```
