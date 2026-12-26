# Thirteen and fifteen flips are impossible at d=164

This closes both branches in the two remaining rank-eight
profiles of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The remaining flip counts at this distance are the odd
values 1 through 11. This is an exact computer-assisted
proof, not Lean verification.

## The two spatial rows are coupled by their support sizes

For a fixed pairing direction let a+ and a− be the centered
spatial rows for its two frequency sides (so g±=2a±+3g±,odd
for g±=h0±h1). If neither original site is flipped, exactly
one centered row is nonzero there. If there is one flip,
both are nonzero. If both sites are flipped, both are zero.
Consequently, with w flips and p collapsed pairs, the two
spatial weights add to 128+w−3p. Each occupied projected
flip contributes one correction to exactly one side:
at an unpaired flip its two correction choices partition
the site, and at a pair its signed sum and difference
give just one nonzero correction. Thus the two correction
counts add to w−p.

This turns the spectral side reductions into exact
conditions on the *opposite* row.

## Thirteen flips

The 21-point affine code has a side of size at most seven.
As in the [21-point small-side reduction](RANK-EIGHT-D166-TEN-FLIP-NONZERO-XOR-EXCLUSION.md),
at most ten corrections are impossible at this size,
odd counts cannot give a proper spectral hull, and the
only new count is twelve. If the projected XOR is zero,
the phase is unchanged or changes on a rank-five hull.
The [twelve-term replay](RANK-EIGHT-D166-TWELVE-FLIP-EXCLUSION.md)
excludes an unchanged phase by the Walsh support signs,
and it excludes sizes at most six even with up to three
paired sites by the later replay. A rank-five seven-point
side fails the normalized scalar union {1,3,5,7,9}, as
already checked for ten terms; it is the same union for
twelve when the phase changes sign on the hull. A rank-six
seven-point side would need |A|=54, requiring |T|=12;
with constant odd negative-count parity for twelve
zero-XOR terms, |T|≤10. Thus this case is also impossible.

The remaining hypothetical side has twelve terms of
nonzero XOR, a rank-six hull, and exactly seven spectral
sites forming a signed affine basis. The centered spatial
row of such a basis is nonzero at 43 of 64 sites (the only
zero weights are 2 and 5), hence its lifted weight is 86.
There can be at most one collapsed pair, since 13−p≥12.
The opposite side then has exactly fourteen spectral sites,
and it has either no correction and spatial weight 52
(p=1), or one correction and spatial weight 55 (p=0).
Neither combination is feasible by the exact replay below.

## Fifteen flips

The [XOR-direction reduction](RANK-EIGHT-D164-FIFTEEN-FLIP-XOR-DIRECTIONS.md)
already shows that any side of size at most six has
size exactly six, with fourteen occupied corrections
and their projected XOR zero. Its phase is unchanged
or changes on a rank-five hull. If unchanged, the
[fourteen-term signed moment](RANK-EIGHT-D166-FINAL-EXCLUSION.md)
and the bound |A|≤24 still follow (they only require
q=q0). This is impossible: ranks at most three are
excluded by lift divisibility and Parseval, a rank-four
side with six sites is an affine basis plus one point
and has normalized integer peak at least four (lifted
at least 32), and the six-point rank-five basis has
normalized peak nine (lifted 36).

It follows that the hull has rank five and the six
spectral sites are a signed affine basis. Its centered
spatial row is nonzero at 21 of 32 sites (only weights
0 and 3 are zero), so its lifted weight is 84. The
opposite side has exactly thirteen spectral sites, and
has either no correction and spatial weight 56 (p=1),
or one correction and spatial weight 59 (p=0).
Neither combination is feasible by the exact replay.

## Exact check of the opposite side

With zero or one correction the half-row rank lemma
forces full affine rank seven. Normalize the spectral
affine basis and its signs. The additional five or six
spectral points form the columns of a binary matrix with
seven rows. A row-major lexicographic minimum over row
and column permutations must have both sorted rows and
sorted columns. Enumeration of all such matrices covers
every case (duplicates may remain); for each use all
possible extra-point signs.

Compute the centered ternary spatial row using bitsets of
positions of each sign and test its required weight before
computing the integer Walsh values. With T=0, test the
palette 2A=σb directly. With T a single signed character,
at each frequency either no sign works, one sign works
and gives an affine bit constraint, or both signs work.
Check the affine constraints by exact binary elimination.
The test is only a necessary scalar condition on σ, so it
does not assume a particular bent extension. The 13-point
run tests 23,222,656 signed affine rows and the 14-point
run 1,170,864,448; among rows at the four required
weights there are zero compatible palettes and affine
correction characters.

Replays:
```sh
python3 rank-eight-d164-opposite-side-weights.py
g++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-opposite-side-weight.cpp -o /tmp/opposite
/tmp/opposite 5
/tmp/opposite 6
```
