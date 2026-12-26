# Six flips at d=166: two affine shapes are impossible

At half-distance 166 and six flips, m=25 in either rank-eight
profile of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
This rules out affine rank three and the rank-four shape whose
unique affine dependency has length four. The other rank-four
shape (a six-point affine circuit) and affine rank five remain.
No full rank-eight or Lean claim.

## General restrictions on a transverse side

On a cut transverse to the affine direction span of F, all
flips are unpaired and the correction signs must match
both the centered half-row a and the bent-dual sign epsilon
at the correction positions. Put A=H(a), T equal to the
transform of the signed correction, and recall
2A−6T=σb, b in {12,−4,−20,−36}.

A full-rank eight-point side has A=27 on an affine basis
of frequencies 127 and 127 XOR e_i after signed-affine
normalization. There the magnitude identity forces T=3
with at most six correction terms. This means either three
or five terms. A magnitude-three peak of only three terms
requires all characters to align, impossible on an affine
basis. In the five-term case there is exactly one negative
term at each of the eight positions. Hence flipping one
frequency coordinate from 127 must toggle either zero terms
or exactly the negative term and one of the four positive
terms (the terms with a one in that spatial coordinate).
The four initially positive correction points thus have
pairwise disjoint coordinate supports. The normalized
centered spatial value at Hamming weight j is the centered
residue of 8−2j; its product with the character at 127 is
positive only at j=2 or 3. All four positive terms would
therefore need at least eight distinct coordinates, but
there are seven.

A full-rank nine-point side has integer peak at least 36,
so needs six correction terms (the cap is 18+3k).
Exactly two signed normal forms pass the scalar six-term
magnitude relaxation. Each has a peak of magnitude 36,
at which all six proposed correction signs must align
with its sign. The checker enumerates the six unpaired
correction locations with the mandated centered signs,
using the XOR invariant and the peak mask as exact filters.
It replays 23,040 signed magnitude joins and their 2,949,120
bent extensions. None matches the prescribed bent-dual
signs at the locations. Thus there is no full-rank
nine-point side on a transverse cut.

## Full rank in the two claimed flip shapes

If F has affine rank three, all projections of F have
affine rank at most three. The
[half-row rank lemma](RANK-EIGHT-D170-FLAT-FLIP-EXCLUSION.md)
makes every side full rank, and its nine-point replay
rules out nine even for internal cuts.

If F has affine rank four, the six points have exactly
one nonzero affine dependence, of size four or six.
Consider the four-point case: an affine plane and
two further points, say x,y. On internal cuts the
projection again has rank at most three and the same
rank and nine-point results apply. On a transverse cut,
corrections of at most four terms give full side rank.
Five terms give odd T, so A has no zero and the side
again has full rank. If all six terms are used, their
support XOR is t=x+y, outside the plane directions.
At a zero of A we need |T|=2 or 6, which requires an
even number of negative terms in the six-term sum.
This restricts the zeros to one affine hyperplane with
normal t. If the ternary side has deficient rank,
integer A vanishes off its proper hull; hence that
hull is precisely the opposite affine half. Normalize
it to the zero level of t. The centered spatial a
is then invariant under t, so the equal correction
signs at x and y cancel on the A-zero half. There T
is just the transform of the four plane points.
The only possible magnitude is two, everywhere on
that half. Up to an affine factor this is a two-variable
bent sign of polar rank at most two. But there σ equals
minus its sign (since b=12), whereas the restriction
of a rank-eight polar form to a six-dimensional affine
flat has rank at least four. This contradiction gives
full rank on the transverse cuts too.

Thus in either claimed shape, every side has at least
eight points, none has nine, and eight occurs only on
nonzero directions in the affine span, at most fifteen.
The binary affine code on the 25 distinct low frequencies
has smaller-side weights 8,10,11,12 with at most fifteen
of size eight. The exact code replay uses Parseval and
the [dual weight-moment identities](RANK-EIGHT-D168-ONE-THREE-FLIP-EXCLUSION.md).
None of the possible count vectors has valid dual moments.

```sh
python3 rank-eight-d166-six-flip-code.py
c++ -std=c++20 -O3 -Wall -Wextra rank-eight-d166-six-flip-nine-unpaired.cpp -o /tmp/d166-six-nine
/tmp/d166-six-nine
```
