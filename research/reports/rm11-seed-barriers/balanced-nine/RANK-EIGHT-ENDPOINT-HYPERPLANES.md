# The d=174 rank-eight endpoint is impossible

At half-distance 174, the two surviving residue profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4)
require a signed ternary spectrum theta of weight 19 and full affine rank
eight, whose inverse is nonzero everywhere. These necessities come from
[the small-low exclusion](RANK-EIGHT-SMALL-LOW-EXCLUSION.md), with m=19
and w=0. First, under just these necessities, each affine hyperplane cuts the
19 points into two parts of size at least seven. Equivalently the
binary evaluation code of affine forms on these points is a [19,9]
code of minimum distance at least seven. Such a binary linear code
containing the all-ones word cannot exist, as shown below. Combining
this with the separate d=172 gap, both rank-eight profiles have d<=170.
Neither profile as a whole is excluded, and this is not a Lean result.

## Block argument

Translate and choose coordinates so the small side has s points in
the zero half of the final coordinate, with affine hull a linear
r-space L there. Modulate the inverse accordingly; it stays nonzero.
Project the other side along L, into an (8-r)-space. There are B
distinct occupied quotient points, all with final coordinate one and
spanning the quotient linearly, since the original support spans
affinely. Thus B >= 8-r. For each value x of the r spatial coordinates
dual to L, the inverse is the sum of a constant a(x) from the small
side and B terms b_j(x) times the quotient characters. Each b_j has
a Fourier spectrum of exactly the signed points in that block. By
pairing the two signs of the final-coordinate character, for every
choice of the remaining quotient signs exactly one of a and the
other-side sum is nonzero: in F3, if both are nonzero then either
their sum or their difference is zero; if both vanish both are zero.
Consequently each b_j is supported on Z={x:a(x)=0}, by orthogonality
of the distinct quotient characters. At each x in Z the sum of
active block characters must be nowhere zero.

Any nonzero block of Fourier weight one is nowhere zero and cannot
lie in Z. Fourier weight two has inverse support an affine
hyperplane, and weight three has inverse support of density 3/4.
For weight four an independent affine support gives density 5/8,
and an affine plane gives density 1/4 or 1; in the first plane
case the inverse support is an affine flat of codimension two.
These assertions follow by normalizing the affine basis signs
and taking the 2-, 4-, or 8-point signed transforms.
If Z contains a hyperplane then a is supported on the complementary
hyperplane, so the small-side Fourier support is invariant under
translation by a nonzero frequency. It must be even; for s=6 it
has affine rank at most three (three pairs project onto at most
three points).

## Subsets with at most six points

- **s=0** violates full affine rank. **s=1** has empty Z. **s=2**
  has r=1 and would require B>=7, with each block supported on the
  single zero and using both Fourier terms. A second argument rules
  it out even though that lower bound is only 14: all blocks then
  have exactly two terms so their total cannot be the odd number 17.
- **s=3:** r=2 and Z is a singleton. Each block has weight 4;
  B>=6 and 16 terms are insufficient.
- **s=4, r=3:** Z has 3 of 8 points, allowing neither weight two
  nor three. B>=5 requires at least 20 terms, more than 15.
- **s=4, r=2:** If Z is empty this is impossible; otherwise it has
  three of four points. Since every block has weight >=2, B=6 or 7.
  If B=6, the quotient vectors are independent. At each x in Z
  exactly one block can be active: two or more independent signed
  characters can sum to zero in F3. This cannot use all six
  blocks across three points. If B=7, there is exactly one circuit
  of dependencies; it is even by the final-coordinate condition.
  An active set must be a singleton or exactly this circuit.
  Indeed an independent set of size >=2 allows zero. For a larger
  set containing the circuit and at least two independent extra
  signs, the extras can cancel any F3 value. With exactly one extra
  sign, some circuit sum is nonzero by character independence as
  functions, and the independent extra sign can cancel it.
  An even circuit of size at least six also allows zero for both
  admissible sign-product parities: for even size k>=6, among
  0..k there are representatives of both parities satisfying
  k−2j=0 modulo 3. Thus the only nonsingleton possibility is
  the unique circuit of size four. The three x's can activate at
  most 4+1+1=6 distinct blocks (or at most three without a circuit),
  contradicting B=7.
- **s=5, r=3:** Weight two is impossible by odd s; B>=5 gives
  >=15 terms versus 14. **r=4:** Z has 5/16 of the points, which
  also excludes weight three, giving at least 4*4=16 terms.
- **s=6, r=5:** Normalize the six affinely independent points
  to 0 and the five basis vectors, all signs positive. Z consists
  of 0 and the ten vectors of Hamming weight three. There is no
  affine three-flat in Z. A flat through 0 cannot contain even
  the sum of two distinct weight-three vectors; one not through
  0 would have constant weight three. A constant-weight binary
  affine flat in five coordinates has dimension at most two:
  in a parametrization, constant weight means every nonconstant
  coordinate-character appears with multiplicity at least two,
  by linear independence over the reals; the distinct characters
  must span the parameter dual. Hence even Fourier weight four
  is impossible: the only weight-four support small enough in
  the inverse would be a codimension-two affine flat. B>=3 forces
  >=15 terms versus 13.
- **s=6, r=4:** A five-point affine basis with positive signs
  and one extra coefficient of either sign has inverse weight
  in {6,9,12,15} by the tiny exact enumeration. Thus Z has size
  at most ten of sixteen. Weight two is impossible by the rank
  observation, and weight three needs twelve points. B>=4 gives
  >=16 terms versus 13.
- **s=6, r=3:** The same census gives inverse weight 3 or 6,
  so |Z|<=5. B>=5 and B<=6. If B=5, the blocks are independent,
  and at each x in Z there is exactly one active block, so each
  block must be supported on a single distinct point, costing
  eight terms. If B=6, each block has weight two or three since
  the total is 13. Weight three would use six spatial points,
  too many; six blocks of weight two would total 12, not 13.

## The binary residual obstruction

The nine-dimensional code consists of evaluations of affine forms on
the 19 points; injectivity follows from full affine rank. It contains
the all-ones word, hence its minimum distance delta is at most nine:
any nonconstant evaluation word and its complement have weights
adding to 19. The hyperplane argument gives delta>=7.

Choose a codeword of weight delta and project the code onto its
complementary coordinates. The kernel has dimension one, since
every nonzero word supported there on the deleted delta coordinates
must have all delta entries nonzero. The residual is therefore a
binary linear code of length 19-delta and dimension eight. Each
nonzero residual word has a lift with at most floor(delta/2) ones
in the deleted coordinates, by adding the chosen codeword if needed.
Every nonzero residual word thus has weight at least ceil(delta/2)>=4.

A parity-check matrix for this residual has at most four rows.
Its 10 to 12 columns are distinct, nonzero, and no two distinct
columns sum to a third, since the minimum distance is at least four.
Fix a column u. Translating the column set by u gives a disjoint
set of equal size: an intersection would give either the zero column
or a forbidden triple. But the ambient space has at most 16 points,
so the column set has at most eight. This contradiction excludes
d=174. In particular, the argument rules out *any* everywhere nonzero
ternary inverse of a signed 19-point spectrum of affine rank eight,
without using the phase or the other Walsh row.


Run `python3 rank-eight-endpoint-hyperplanes.py` for the tiny
normal-form census and finite arithmetic used above.
