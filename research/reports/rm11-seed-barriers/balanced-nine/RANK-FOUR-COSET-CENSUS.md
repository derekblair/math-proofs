# Anisotropic rank four: half-distance at most 148

In the rank-four, weight-160 residue profile of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897),
the only remaining distances between the two eight-variable
halves are **144, 146, and 148**. This is a necessary-condition
result, not an exclusion or a construction. It uses an exact
finite replay, not Lean or independent peer review.

Use the normalization and the previous notation of
[the structural preprint](https://isitsolved.com/journal/0487fae7e0af.md):
the Walsh spectra of the two sectors are separately 2U
and 2V; U and V are the transforms of u and v, respectively.
The spatial supports of u and v are complementary. Put
Y=(-1)^Q V, so Y is in {-14,-6,2,10}. In rank four with
weight 160, the quadratic has a four-dimensional radical on
which it vanishes, and its active elliptic part q has weight 10.
The sign transform is 64 epsilon on the active dual plane L,
now a four-space, zero elsewhere. Let z be the number of
zeros of v there and w the number equal to +epsilon; put
t=z+2w. Let m count Y=-6 or 2. As in the cited structural
preprint, Parseval and the phase identity give
```
d = 156 - t - m/2
d = 142 + h0/4 + h2/2
h0 + 2 h2 + 2 m + 4 t = 56.
```
Here h0 counts U=0 and h2 counts |U|=4. The radical
plus any active singular line is a five-space on which
Q=0. The restricted Boolean indicator of U=0 is a
nonzero word of RM(3,5), as shown in the preprint, so h0>=4.
The same argument gives two zeros on the radical, and four
in the union of the radical coset and each singular
nonzero active coset. Thus t<=13, m<=26-2t, and the
evenness of d forces m=2t mod 4.

## Exact tests

1. Enumerate every allowed table v on L by its signed distance
   from -epsilon. For each active index a the mean of Y
   over its sixteen radical frequencies equals
   (-1)^q(a) H4(v|L)(a). Enumerating all four-bin histograms
   of the sixteen entries yields the exact possible counts
   of low values for that mean. Convolve the count sets,
   enforcing the global bound and parity of m.
2. Over F3 put delta=(-1)^Q(Y-1), with support size m.
   Then H8(delta)=v-H8((-1)^Q) over F3, since 256=1.
   The second term is epsilon on L. Therefore
   the weight of this ternary inverse must be
   d+z-w=156-m/2-3w. For m at most twelve use the exact
   small-support weight census, with output 0 for m=0.
   Odd m cannot occur; the listed small even values use
   the supplied affine-basis census.
3. For m=8,w=0 the inverse weight is 152. The affine
   rank of delta's support is at most six: rank seven
   would give a normalized basis plus zero, for which
   the inverse has weight 2(128-C(7,1)-C(7,4)-C(7,7))
   =170. If rank is at most five, its binary inverse
   support is a union of cosets of a subspace of dimension
   at least three, and its moments through degree two
   vanish. In rank six each two-flat contributes the
   same second moments independent of its translate,
   and there are 152/4=38 such flats, an even number.
   Thus in either case these moments vanish. The binary
   support of v differs from this inverse support only
   by the deletions on L. The Walsh congruence
   U=4Q mod 8 forces first moments of the occupancy of u
   (and hence of v) to vanish and its second mixed moments
   to be the polar entries of Q, by taking first and
   mixed second differences at 0. The deletions themselves
   must therefore have XOR zero and the prescribed polar
   moments. The checker imposes this necessary condition.
4. The support of u on L consists exactly of the z
   deletions. Enumerate its signs. A second histogram
   convolution keeps the attainable values of h0+2h2
   for the means H4(u|L), enforcing the separate singular
   coset zero lower bounds. Join with the surviving m
   values using the exact integer identity above.

## Replay

Compile and run `rank-four-coset-census.cpp` with C++20.
The small-support weight tables can independently be
reconstructed by compiling `radical-weight-census.cpp` and
passing each of 2, 4, 6, 8, 10, 12 in turn. It normalizes an
affine basis and its signs, enumerates the remaining columns
and signs, and uses exact ternary arithmetic.

The combined replay leaves 6,509 distinct v tables on L and
33,921 signed pairs (u|L,v|L). Only t=0 through 6 survive.
Neither the coset histograms nor the small-weight screen
certifies that any survivor extends to both complete sign
tables. No other quadratic profile is ruled out by this note.
