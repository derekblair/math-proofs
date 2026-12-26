# Seven flips are impossible at half-distance 164

This excludes seven flips in both remaining rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
At d=164 the remaining flip counts are 1, 3, and 5. This is an
exact computer-assisted argument, not Lean verification or a
solution to the whole problem.

By the [ten-site reduction](RANK-EIGHT-D164-SEVEN-FLIP-TEN-SIDE-REDUCTION.md)
there must be at least 27 directions with a ten-site small side
and no collapsed flip pairs. Fix one such direction. Its
opposite side has 17 spectral sites. We rule out both affine
rank types of the small side.

## Full affine rank

Normalize a signed affine basis to positive. There are two
extra distinct points; the generator lists their coordinate
columns up to permutation of the seven axis rows, with both
signs. It discards only rows for which neither possible
constant term of the negative-count parity can satisfy all
pointwise palettes. This parity is affine with slope the XOR
of the spatial support, by A−3T≡2 modulo four. There are 433
remaining signed shape/correction-count entries, counting
redundancy.

The cut search chooses a subset of eligible sites of the stated
size k≤7. Each site must be unpaired and take the sign of the
centered spatial row there. For every frequency the palette
gives the allowed negative counts in the corresponding cut.
The exact search propagates those counts and the global quota,
branches on both values when not forced, and rechecks every
cut before reconstructing the quadratic phase and testing
its rank and sign pins. For the opposite side put k'=7−k
and w'=135−w, where w is the small centered spatial weight.
The opposite effective row a'−3f' has squared norm w'+3k'.
The [corrected correlation identity](RANK-EIGHT-D164-NINE-FLIPS-EXCLUDED.md)
requires correlation R=72−(2/3)(17+w'+3k') on its Walsh
support.

In the complement of the small Walsh support, start with +1
alignment on the small centered zeros Z and −1 on small
correction sites C. The latter signs are forced for unpaired
flips. This gives baseline upper bound U. Each opposite
correction in that half is at a nonzero small site not in C,
and contributes −2 alignment. Each sign reversal on Z also
subtracts two. Thus U−R must be a nonnegative even integer.
The number of sign reversals plus the number of opposite
corrections in this half is exactly (U−R)/2. Corrections in
the other half do not contribute to its radical means.
The second pass enumerates those sign changes and correction
sites, relaxing the placement of any corrections in the
other half.

One complementary quadratic phase suffices. For a fixed
Walsh support the affine changes of that phase translate the
mean list: a character preserving the support has slope
orthogonal to the radical and is the polar derivative in
some direction. Multiplying by it thus translates the phase
up to sign; the inverse sign row is modulated accordingly,
and the two sign factors cancel in the signed mean. This is
also the phase covariance used in the nine-flip proof.

For each remaining placement the means on radical pairs
must belong to {6,2,−2,−6,−10,−14,−18}. The code also
counts, for each possible mean, the minimum and maximum
number of entries in the pair that are nonzero modulo three,
and checks that a total of 17 is possible. These are necessary
conditions on the full corrected spectrum; its unknown half
is never required.

The first pass gives these bounds. Counts include basis
normalization and shape redundancy.

| k | Palette passes | Rank-six passes | Sign-pin passes | Correlation passes |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 248 | 120 | 0 | 0 |
| 3 | 0 | 0 | 0 | 0 |
| 4 | 13,260 | 8,652 | 0 | 0 |
| 5 | 68,208 | 59,568 | 14,256 | 1,512 |
| 6 | 1,198,602 | 896,946 | 184,248 | 153,840 |
| 7 | 5,411,292 | 4,586,244 | 615,798 | 7,524 |

The second pass reaches all 58 shape/count entries with
positive correlation passes and finds no radical-mean
survivor.

## Deficient affine rank

Only six corrections can occur, as the correction count
must be even and at most four terms force full rank.
With nonzero correction XOR, the absent half forces even
negative-term parity, and the active hull is its
six-dimensional complement. As in the
[nine-site deficient replay](RANK-EIGHT-D164-NINE-FLIP-DEFICIENT-NONZERO-XOR.md),
normalize a signed affine basis in that hull and enumerate
the extra points. For size ten there are three extra sites;
after the scalar screen the forced phase difference from
bit1(n) on the active half is still affine in every row.
The existing six-term free-phase replay has no rank-six
phase passing the local signs. That check does not assume
the spectral size.

With zero correction XOR the six correction sites form
a circuit. Use the
[six-circuit argument](RANK-EIGHT-D166-SIX-FLIP-CIRCUIT-EXCLUSION.md)
for the active-hull cases, now at size ten. Its normalized
base phase has rank four. The difference is supported in
the hull, so the hull has rank at least five. In rank five
the difference is the hull indicator, and the four circuit
characters restricted to the hull are independent. In rank
six the circuit characters are again independent on the
hull and the linear part of the affine phase difference
must be outside their span. Otherwise the full phase
cannot have rank six. These are the same restrictions as
in the size-nine proof.

The new replay enumerates the projected rank-four circuit
direction space, affine peak placement, and translated
six-circuit shape. From the palette it solves the linear
constraints on the relative affine sign λ of the integer
spectrum. Multiplying the spectrum by λ translates the
centered inverse and may reverse its sign. This gives a
direct sign check at each projected correction location,
since all corrections are unpaired. The projected circuit
is injective on its affine span; its lifts in the ambient
spatial space are a graph of an affine function. A shear
and a translation in the hull normal put all six lifts in
the reference half without changing the periodic centered
row. The final replay builds the seven-dimensional phase
with these lifts and tests the necessary W pins.

At rank five no peak line fits. At rank six the exact counts
are 3,950,587 peak-flat placements, 2,397,856 passing the
phase-rank necessity, 161,680 passing the relative affine
palette equations, 40,352 inverse-sign matches, and zero
Walsh sign-pin matches. This excludes the last deficient
case, so no required unpaired ten-site direction exists.

Reproduce:
```sh
python3 rank-eight-d164-seven-s10-repro-shapes.py
python3 rank-eight-d164-seven-s10-repro-shapes.py --full-rows > /tmp/seven-full.in
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-seven-s10-cuts.cpp -o /tmp/seven-cuts
/tmp/seven-cuts < /tmp/seven-full.in > /tmp/seven-full.out
grep -v 'budget=0$' /tmp/seven-full.out | sed -E 's/ k=/ /;s/ w=.*$//' > /tmp/seven-positive.in
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-seven-s10-cuts-means.cpp -o /tmp/seven-means
/tmp/seven-means < /tmp/seven-positive.in
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-seven-s10-six-circuit-means.cpp -o /tmp/seven-circuit
/tmp/seven-circuit
```
