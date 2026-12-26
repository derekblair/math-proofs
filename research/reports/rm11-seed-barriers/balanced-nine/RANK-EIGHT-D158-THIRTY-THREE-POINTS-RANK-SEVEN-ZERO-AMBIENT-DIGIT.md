# At dimension seven the ambient quadratic digit cannot vanish

In the signed 33-point, minimum-cut-twelve branch of the weight-136,
rank-eight, half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the span U of minimum directions has
[dimension at least seven](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-MINIMUM-DIRECTIONS.md).
At dimension seven, the quadratic digit cannot be zero on the entire
ambient cube. The proof below is unsigned and also excludes one scalar
profile with a nonzero ambient digit. It is not a resolution of
dimension seven, or an end-to-end Lean proof.

## The four homogeneous cases

The eight-dimensional support has 33 distinct points and is translated
to XOR zero. Project along the annihilator line of U. Let A be the
locations of singletons and D the locations of doubletons; the sets
are disjoint. Write n0 for the occupancy at projected zero and z for
inclusion of the ambient origin. The exterior Walsh row transforms
a signed singleton vector X, whose entries are ±1 on A and zero
elsewhere, with X(0)=2z−n0.

At zero ambient digit the entire exterior spectrum is in {-7,1}.
If s=|A|, exact Parseval for the two-level row gives
s=7−6X(0). Let a and v be the counts of W=9 and W=1 in U.
The nonzero directions in U have values -7,1,9. The first and
second moments are
`16a+8v−856=128 n0` and `7312+32a−48v=128(66−s)`.
The only resulting cases are

| z | n0 | s | a | v |
| -: | -: | -: | -: | -: |
| 0 | 0 | 7 | 42 | 23 |
| 0 | 1 | 13 | 42 | 39 |
| 1 | 1 | 1 | 54 | 15 |
| 1 | 2 | 7 | 54 | 31 |

On U write B(y) for the integer number of sites cut by the linear
form y. Then K(y)=(B(y)/4) mod 2 has degree at most three. Indeed
each binary character bit has a multilinear expansion over the
integers with coefficients of degree j divisible by 2^(j−1).
The projected sum B is everywhere divisible by four, so all its
multilinear coefficients are divisible by four (by Boolean
inversion), and degrees above three vanish after division and
reduction modulo two. Doubleton terms contribute only up to degree two.
The weight of K is 127−v, since B is 12,16,20 at the nonzero
directions.

For s=1 the only singleton is the projected zero. K is quadratic.
Its required weight 112 is impossible: a genuine nonzero polar rank
is at least two, so the sign Walsh magnitude at zero is at most
64, giving weight at most 96; a linear function has weight at most 64.

For s=7, the Boolean sign (W_ext+3)/4 has one coefficient 3/4 at
zero, with seven other nonzero coefficients of magnitude 1/4.
The indicator of its negative set therefore has mean 1/8 and
seven further coefficients of magnitude 1/8. Equality with the mean
requires each of these seven characters to be constant on the
negative set. The annihilator of the difference span has at least
eight directions, so the negative set, of size 16, is an affine
four-flat. A consists of the seven nonzero points of a
three-dimensional subspace. In adapted coordinates (x,y) of dimensions
3 and 4, the cubic part of K is x1 x2 x3.

Condition on x and sum the sign of K over y. The quadratic polar
rank of its y-part is 0, 2 or 4. At rank 4 the total absolute sum
is at most 32; at rank 2 it is at most 64. At rank zero only the
solutions to an affine linear condition on x contribute, each ±16.
Unless that condition holds at all eight x, the magnitude is at most
64. When it holds at all eight, the sum is a multiple of 32.
Thus a weight of 104, whose sign sum is -80, is impossible.

The other s=7 case requires weight 96 (sign sum -64).
At rank two equality would require all eight conditional signs
negative; the conditional Gauss sign is the sign of a quadratic
in x times the sign of x1 x2 x3, which cannot be constant.
At rank zero if all eight x contribute, the remaining
three-variable polynomial of exact degree three has odd weight,
so its sign sum is not -4. The only possibility is an active
affine plane of four x, each contributing -16. It cannot contain
x=0 because K(0)=0. Thus the restriction of K to the annihilator
of A is a nonzero linear form. On that four-dimensional
annihilator, W_A=7, |D|=13, and W_D at nonzero directions lies in
{-7,-3,1}. At the seven nonzero positions where K=0 it equals
-3; at the other eight it is at most 1. Summing over the
annihilator gives at most 13−7*3+8=0. Fourier inversion gives no
doubleton in the singleton span, contradicting n0=2.

## The 13-singleton case

Here X(0)=-1. The Boolean sign h=(W_ext+3)/4 has one coefficient
of magnitude 1/2 at zero and twelve of magnitude 1/4. Its degree
as a binary function is at most three: the mean sign on any
four-dimensional affine cube is a multiple of 1/4, so the number
of minus signs on every such cube is even. All fourth Boolean
differences therefore vanish.

Use the published [seven-variable cubic classification](https://eprint.iacr.org/2004/248.pdf#page=20),
with the [independent representative data](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat).
The [intake](polar0-homogeneous-cubic-intake.py) transforms all 179
representatives and finds one with the required magnitude distribution.
An affine change of the variable of h and addition of a binary
affine term only change its Fourier coefficient indices affinely
and possibly negate entries. The unique large coefficient is
anchored at zero. Thus, up to linear coordinates, the singleton
sites are `0,2,3,4,5,6,7,8,9,16,17,24,25` in a five-dimensional span.

The ten doubletons project to four quotient cells. At the three
nonzero annihilator characters, W_A=13, so the possible doubleton
Walsh values are -10,-6,-2. Fourier inversion leaves just the
occupancy vectors (0,2,4,4) up to permuting nonzero cells, or
(1,3,3,3). When the zero-quotient cell has one doubleton, its
position must be outside A. The resulting 20 shadows are covered
by the [local census](polar0-homogeneous-s13-menu.py). For each
ordinary cell enumerate all subsets of the prescribed size 2, 3 or 4,
and keep exactly the allowed individual spectra. The
[bitset join](polar0-homogeneous-s13-bit.cpp) intersects the three
actual spectra with every three-level projected Walsh condition.
There are 19 nonempty local shelves, 11,206,656 pairs and
zero compatible triples in the [terminal](polar0-homogeneous-s13-bit.log).
A fresh source-only replay produced the same terminal.

The same 13-singleton projected count profile is impossible when
the exterior digit is identically one: replace h by
(-(W_ext-1)/4), whose magnitude distribution and anchored
coefficient are unchanged. Other exterior-one profiles and
nonzero polar ranks remain open.

Replay with C++20, Python 3 and NumPy:

```sh
c++ -O3 -std=c++20 polar0-homogeneous-s13-bit.cpp -o check
python3 polar0-homogeneous-s13-menu.py | ./check
```
