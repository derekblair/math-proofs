# Pair directions for an affine basis of eight flips

At half-distance 166 in either unresolved rank-eight
profile, suppose the eight flip locations form an affine
basis of their 7-dimensional span. For each of their 28
pair differences used as a pairing direction, both
spectral sides must have size at least nine. This is an
exact partial exclusion, not an exclusion of the affine
basis or a Lean proof.

Such a direction collapses just one pair; the seven
projected locations are affinely independent. Each
correction occurs at a subset of these seven positions
and uses at most one paired slot. For an unpaired slot
the correction equals the centered spatial row a at
that position; at the paired slot a=0. An affine
complement may be chosen through one representative
of each projected location by affine independence.
Thus all unpaired signs are computed in the same
spatial slice. On the paired slot the even half-row
uses the mean of the two bent-dual signs, so to be
nonzero those two signs must be the same. The odd
half-row is reduced to the even convention by frequency
translation, with the corresponding changes of signs.

## Full rank

With eight spectral points the normalization gives
A=27 at a frequency affine basis, and at those peaks
T must be 3 or 7. Three terms cannot reach 3 on the
whole basis. Five with one paired slot are ruled out
by the [disjoint-coordinate argument](RANK-EIGHT-D166-SIX-FLIP-RANK-FIVE-EXCLUSION.md).
The seven-term case with no paired slot is ruled out
by [the independent lift relaxation](RANK-EIGHT-D166-EIGHT-FLIP-FLAT-EXCLUSION.md).
For seven terms with one paired slot the new exact
join puts that one slot at a zero of a and allows
both of its signs. At the base frequency and its
seven neighbors there must be zero or two negative
terms. The search enumerates the resulting binary
coordinate-incidence constraints and requires the
seven points to be affinely independent. It then
checks the XOR invariant and the magnitude palette at
all 128 frequencies. There are 5,040 pointwise joins
with zero initial negatives and 65,520 with two, all
yielding rank-six side phases. A bent extension must
also satisfy W(x)≠0 at the paired slot while giving
the required sign W(x)+zW(x+l)=16T_inverse(x)
at every occupied correction site. None does.

## Deficient rank

For at most four corrections the low-rank lemma
forces full rank; for odd counts the equation forbids
zeros of A. The remaining count is six. These six
projected corrections are affinely independent, so
their XOR t is nonzero. Zeros of A lie in one affine
half normal to t. A deficient spectral hull must
therefore be the other affine half, of dimension six.
The size-seven spectral basis has a centered peak
27, which lifts to 54 and exceeds the six-correction
cap 36. At size eight reuse the
[rank-six six-correction join](RANK-EIGHT-D166-SIX-FLIP-RANK-FIVE-EXCLUSION.md),
where the size-eight count is separate. If all slots
are unpaired the original join excludes them. If one
is paired, exactly one of the six inverse correction
sites instead must be a zero of the centered row,
and the five others must have their original signs.
The modified replay finds zero such joins among 216
pointwise affine-phase joins, before bent extension.

These arguments exclude all sizes at most eight for
both sides in every pair-difference direction. They
leave directions corresponding to four-, six- or
eight-point XORs, and directions transverse to the
flip span, to be handled separately.
