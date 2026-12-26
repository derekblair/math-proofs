# At least eleven singletons for the seven-dimensional cross-one digit

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction for [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
suppose the span U of minimum directions has dimension seven,
the digit vanishes on U, and the exterior cross character is
nonzero. The projected 7- and 9-singleton cases are impossible.
The argument uses exact external replays and does not rule out
larger singleton counts or solve the conjecture.

As in the [linear-digit case](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-LINEAR-AMBIENT-DIGIT.md),
project along the annihilator of U. Write A for singleton sites,
D for doubletons, and X for the signed singleton vector. The
exterior digit is linear with nonzero normal b. Replacing the
exterior frequency representative by a translate in U removes
its constant. The Boolean exterior sign now has Fourier
coefficients (X+delta_0+2delta_b)/4. It has Boolean degree at most
three by affine four-cube parity.

The exact intake transforms the 179
[published affine coset representatives](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat),
checks every shift of the two distinguished frequencies and both
relative phases, then applies the singleton XOR, Gram and
projected moment tests. The two phases can be normalized because,
among characters, evaluation at the nonzero b is onto the two
signs. All smaller counts disappear except seven and nine.
Seven has rank-three singleton span, contains no projected zero,
and hence consists of the seven nonzero sites of a three-flat.
The same two scalar profiles and the same cubic digit weight
obstructions apply as in the
[zero ambient digit argument](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-ZERO-AMBIENT-DIGIT.md).

## Nine singletons

The two nine-singleton profiles both have a projected zero
singleton, 46 minima, 31 values W=1 in U, and singleton rank
four. The other eight singleton sites form an affine three-flat
in their four-dimensional span: their indicator is orthogonal
to degree-at-most-two Boolean polynomials by the singleton
XOR and Gram conditions. The orthogonal complement of that
11-dimensional polynomial space in 16 coordinates is exactly
the five-dimensional affine function space. The eight sites
exclude the origin.

Let L be the direction three-space of this flat. On U let
K be the cut count divided by four modulo two. Its degree-three
part is a single monomial on coordinates dual to L, and its
weight is 127−31=96. The same conditional Gauss-sum argument
used for seven singletons with weight 96 forces K to be
nonzero linear on L's annihilator. Write ell for the linear
form there measuring the offset of the eight-singleton flat.
On ell=0 the singleton Walsh value is 9. If K=ell there,
summing W_D on the ell=0 subspace gives 12−7*4<0, impossible.
Otherwise K is nonzero on ell=0. At its three nonzero zeros,
W_D=-4; at the other four positions W_D≤0. Its sum is at most
12−3*4=0 and must be nonnegative. Thus all four values are
zero. Inverting on this three-dimensional annihilator of the
singleton span leaves six nonzero doubleton bins of mass two,
and exactly two empty bins forming a line, including zero.

In adapted coordinates the singleton sites are zero and all
eight points of the high affine three-flat in F2^4. For the
high-bit frequency the singleton Walsh value is -7. The
required projected Walsh spectrum forces the doubleton
spectrum to be nonnegative throughout that frequency's
eight quotient lifts. The average is zero because the zero
quotient bin is empty. Hence each of the six doubleton pairs
has one point on each side of the high bit.

At other nonzero base frequencies outside that high-bit
direction, the singleton Walsh value is 1. The doubleton
Walsh spectrum has magnitude at most four. Parseval across
the eight quotient frequencies implies at most four of the
pair differences are annihilated at each such base frequency.
The six difference columns therefore span dimension four,
and their evaluation code has distance at least two. It is
even because the singleton cuts are multiples of four and the
projected digit is zero; it contains all ones by the high bit.
Its two-dimensional relation space contains all ones, and its
remaining two relations have weights two and four. Thus
exactly two difference columns coincide and the other four
form an affine plane outside that duplicate. Any assignment
to four distinct bins can be normalized using the affine
automorphisms of the high-bit three-flat. The repeated column
can likewise be sent to one fixed point outside that plane.

Choose the two repeat bins in 15 ways and the first point
of each pair, on the low side, in eight ways. The exact
[terminal](w136-m33-min12-rank7-crossone-small-0959-terminal.log)
covers all 3,932,160 possibilities and finds none in the
projected Walsh box. A fresh source replay matched the intake
and terminal.

Decode and extract the [replay](w136-m33-min12-rank7-crossone-small-0959.tar.gz.b64),
then run `bash replay.sh` with a C++20 compiler. To regenerate
the cubic intake as well, pass a local copy of the linked
representative data and use Python 3.
