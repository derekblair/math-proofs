# Eleven flips are impossible at half-distance 164

This excludes the eleven-flip branch in both remaining rank-eight
profiles of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
At d=164 only flip counts 1, 3, 5, 7, and 9 remain. This is a
written proof with exact computer checks, not Lean verification
or a solution to the whole problem.

## The mandatory low-pair direction

The [low-pair direction lemma](RANK-EIGHT-D164-ELEVEN-FLIP-LOW-PAIR-DIRECTIONS.md)
gives at least seven directions with an eight-site spectral side
and at most one collapsed flip pair. Fix any one. The opposite
side has 15 spectral sites of full rank seven. Let k' be its
number of corrections and w' its centered ternary spatial weight.

For the full-rank eight-site side, the possible (k',w') are
(2,54), (1,51), and (0,54). For a deficient eight-site side
with nonzero correction XOR, the
[ten-correction shape lemma](RANK-EIGHT-D164-ELEVEN-FLIP-TEN-CORRECTION-SHAPES.md)
adds (1,45), (1,57), (0,42), and (0,54).
For zero correction XOR, that lemma adds
(1,27), (1,39), (1,51), (1,63), (1,87),
(0,24), (0,36), (0,48), (0,60), and (0,84).

## Exact 15-site screening

Normalize the affine basis of the opposite side to 0 and the
seven unit vectors, with all eight signs positive. Frequency
affine changes and character sign changes preserve the palette
condition: in spatial coordinates they give a signed permutation
of the centered row and of the correction row. For example,
a frequency translation multiplies both spatial rows by the
same character; multiplying by an affine sign translates both
spatial rows, with a common global sign if needed. The phase
stays quadratic of the same polar rank. Thus it suffices to
test these normalized settings.

The seven additional points are the distinct non-basis columns
of a binary 7-by-7 matrix. For a fixed normalized basis, put the
columns in descending lexicographic order read from the first
row. Compare matrices as a lexicographic sequence of row
integers, giving column zero the units bit. The column sorting
minimizes that sequence over column permutations. Now choose a
minimum over all affine bases and orderings of a given support.
Its row integers must be nondecreasing: if not, swapping an
inverted pair of rows reduces the sequence, and sorting the
columns again cannot increase it. The code traverses all
matrices sorted in both senses. It rejects only if an explicit
affine basis exchange gives a lower score, which cannot happen
to the chosen minimum. In particular it tests exchanges of an
axis for a point with that bit set, and of the origin for a
point of even coordinate weight, including an axis as new origin
using the separate affine basis change. Each accepted unsigned
row is tested with all 128 sign assignments on the extra points.

Compute the centered spatial row by exact ternary bitsets.
Using the palette modulo four, the XOR of its spatial support
fixes the singleton correction or the difference of two
distinct corrections. Test exact signed palette feasibility,
quadratic polar rank six, and necessary sign agreement at both
unpaired correction sites; at a zero spatial coordinate the
code allows a paired lift and relaxes the nonzero W test,
which is safe for an exclusion. The weight-51 singleton screen
allows either paired or unpaired; all other included singleton
weights permit only an unpaired correction. The two-site
weight-54 case has no paired site.

The replay checks 1,788,661 unsigned matrices and 228,948,608
signed rows. The nonempty target weight buckets are:

| w' | Signed rows | k'=0 passes | k'=1 passes | k'=2 passes |
| ---: | ---: | ---: | ---: | ---: |
| 45 | 14 | 0 | 0 | 0 |
| 48 | 23 | 0 | 0 | 0 |
| 51 | 92 | 0 | 0 | 0 |
| 54 | 491 | 0 | 0 | 0 |
| 57 | 2,502 | 0 | 0 | 0 |
| 60 | 10,693 | 0 | 0 | 0 |
| 63 | 44,857 | 0 | 0 | 0 |
| 84 | 49,259,019 | 211 | 0 | 0 |
| 87 | 48,074,513 | 0 | 19,888 | 0 |

All targets except (0,84) and (1,87) are excluded.

## The last rank-five shape

Both survivors require small spatial weight 52, zero XOR of
the ten corrections, and a rank-five spectral hull. The phase
differs from q0 exactly on this hull. Write A=4B on the hull.
The exact signed-basis replay finds ten normalizations
(counting repetitions), each with B=−5 at eight sites and
B=3 at the other 24. The eight sites affinely span the hull
in each normalization. The opposite phase with n even
requires T∈{−6,−10} at the B=−5 sites. Also all |T|=10
sites must be in the hull, by the palette at A=0.

The [prior all-ranks ten-correction screen](RANK-EIGHT-D166-TEN-FLIP-COMPLETE-EXCLUSION.md)
already eliminates exactly these necessary conditions: the
|T|≥6 sites in the hull must number at least six and affinely
span a rank-five flat, the |T|=10 sites must lie in it, and
the rank-six phase obtained by flipping that flat must pass
the necessary W pin. That screen allows either outer lift
independently whenever W=0, so also applies if one of the
corrections is on a paired site; imposing its actual paired
constraints could only remove candidates. The replay again
returned zero sign passes in each spatial rank four through
seven. Thus the two remaining opposite-side weight pairs
are also impossible.

Reproduce:
```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-eleven-opposite-replay.cpp -o /tmp/eleven-opp
/tmp/eleven-opp
python3 rank-eight-d164-eleven-final-peaks.py
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d166-ten-zero-xor-all-ranks.cpp -o /tmp/ten-rank
/tmp/ten-rank
```
