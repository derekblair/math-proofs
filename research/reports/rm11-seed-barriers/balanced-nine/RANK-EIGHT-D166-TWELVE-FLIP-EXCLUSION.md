# Twelve flips are impossible at d=166

This completes the twelve-flip branch for both remaining
rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
Only flip counts 14 and 16 remain at half-distance 166.
This is an exact computer-assisted proof, not Lean verification.

## Why only a six-point spectral side matters

For the 19 distinct ternary spectral sites, an affine
evaluation code of dimension nine cannot have every
smaller-side weight at least seven except possibly one
(weight one through six). There are 293 second-moment
candidates, all excluded by the dual MacWilliams moments.
We therefore look for sides of size at most six; these
have affine hull dimension at most five.

In the equation 2A−6T=σb, an odd correction count forbids
zeros of A. At most four terms force full rank. For even
correction counts six, eight and ten, reuse the corresponding
small-side results. All these use only the projected
correction configuration and either the phase palette or the
necessary Walsh sign on its support, valid for paired sites
as well (for the two-exterior-point six-term case, on the
zero half the two exterior characters project to the same
point, so their union with the plane has rank at most three
whether or not the terms cancel). A nonzero correction XOR
at any even count puts all zeros of A on a single affine
half, which is impossible for a hull of dimension at most
five. Thus the only missing case has all twelve corrections
unpaired, and their projected XOR equal to zero. If the
original XOR is nonzero, at most one projection direction
can make it zero; the code allows that exception. The
remaining argument in fact excludes every zero-XOR
twelve-term projection.

## Phases and the full inverse join

Write T=12−2n, where n is the negative-term count.
Since the projected XOR is zero, the parity is constant.
It must be odd because A vanishes somewhere and T then
has magnitude 2 or 6. Over F2, q0=1+bit1(n) is quadratic,
and the signed palette gives q=q0 wherever A=0, where q
is the phase of σ. The difference has degree at most
two and is supported in the spectral hull. Hence q=q0
or q differs by the indicator of its rank-five hull.
The q=q0 case fails the necessary signed Walsh support
test: if W(x) is nonzero at a correction site in the
seven-dimensional spatial projection, its sign must
equal the correction sign regardless of outer lift.

In the changed phase case A=4B on the rank-five hull,
and the side must be a six-point affine basis. Its
normalized six peaks of magnitude nine form an affine
basis in the hull; to occur they need |T|=6 or 10.
Every |T|=10 site must itself lie in the hull, since it
cannot occur at a zero of A. At a B peak the sign must be
the sign of q0 when |T|=6 and its opposite when |T|=10.
Once the six peaks are chosen, their prescribed signs
fix the affine sign character on the hull. There is no
need to order the peak basis: after translating the
standard peaks to 0 and the five axes and normalizing
their signs to positive, the B row is invariant under
every permutation of those six points. The scalar
replay verifies this on the five transpositions
generating the permutation group.

The exhaustive correction normalization takes an
affine basis, normalizes its signs to positive, then
enumerates the remaining distinct points and all sign
assignments of odd total product. The final extra point
is determined by the XOR relation. To remove redundant
coordinate permutations, view the extra points as
columns of a binary matrix. A row-major lexicographic
minimum over simultaneous row and column permutations
has both rows and columns sorted: an out-of-order pair
of rows or columns could be swapped to make the
row-major word smaller. So requiring these two
orderings still covers every case. For each correction
row enumerate the 10,668 codimension-two hulls, then
peak geometry, phase rank, and the necessary W sign
test. Only at rank seven is the final peak join needed.
All 21,504 candidate basis placements there satisfy the
pointwise signed magnitude equation. But none has the
required correction signs at its spatial positions:
the inverse transform at a position x is
(1/32) times the sum of B(y) times its character over
the affine hull, since A=4B and the full side has size
128. Each occupied unpaired correction must equal this
centered sign. The exact replay tests all 12 equalities
and finds no candidate.

Thus neither the zero-XOR nor nonzero-XOR twelve-flip
branch survives.

```sh
python3 rank-eight-d166-twelve-code-and-palette.py
g++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d166-twelve-zero-xor.cpp -o /tmp/twelve-zero-xor
/tmp/twelve-zero-xor
```
