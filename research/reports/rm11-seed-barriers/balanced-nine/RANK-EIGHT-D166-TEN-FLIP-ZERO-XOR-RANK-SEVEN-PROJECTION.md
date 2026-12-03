# No small side from a zero-XOR rank-seven projection of ten flip sites

In both rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
this eliminates the ten-flip affine rank-eight shape at half-distance
166. It also gives a local obstruction for any zero-XOR ten-site
correction set of projected affine rank seven. Lower projected
ranks and the full problem remain open. No Lean verification.

By the [ten-flip small-side reduction](RANK-EIGHT-D166-TEN-FLIP-NONZERO-XOR-EXCLUSION.md),
we need exclude sides of size at most seven, and only the case
of all ten occupied corrections, unpaired, with XOR zero remains.
Ten projected points of affine rank seven have a two-dimensional
affine relation space. One relation is the XOR of all ten points.
The other two are complementary, and their even sizes cannot
be two or eight. Hence they have sizes four and six; their
two direction spans are independent, and the offset between
the two circuits is outside their sum (the combined span
has dimension seven). Normalize them to a plane and a six-circuit in
these coordinates. All basis signs can be normalized to positive.
The remaining signs are either both positive or both negative:
the total sign product is even because A must have a zero and
|T| there is 2 or 6, forcing an even negative count for ten terms.

Write T=10−2n(y). At every zero of A the phase of σ is
q0(y)=1+bit1(n(y)), computed over F2. This is a quadratic
polynomial. Thus the difference q−q0 from the actual side phase
is supported in the affine spectral hull. A rank-six hull would
need a size-seven affine basis, whose doubled peak 54 is
beyond the cap 48. The hull has rank at most five. The only
possibilities for the difference are zero or the indicator of
a codimension-two affine flat, because a nonzero degree-two
Boolean polynomial supported in such a flat is divisible by
both defining affine indicators. The latter possibility is
the rank-five hull itself.

For each reconstructed rank-six side phase, its Walsh row W
must give the correction sign at every correction site in the
support, regardless of which outer spatial lift is used.
In the both-positive case no candidate survives this check.
In the both-negative case no candidate survives unless the
phase was changed on a rank-five hull. The 15 remaining hulls
have no |T|=6 anywhere on them. Nor can |T|=10 occur anywhere
in that signed shape: each of the two circuits has odd sign
product. Thus throughout each surviving hull |T|=2.

On the hull A=4B and σ=−(-1)^q0. The equation then allows
only |B| in {1,3} at |T|=2. More generally the union allowed
when |T|=2,6 or 10 is {1,3,5,7,9}; a direct integer Walsh
check of the signed five-dimensional affine basis plus
one point shows that every size-seven possibility violates
even the union. The size-six basis has peak 9 and violates
the {1,3} requirement in all 15 hulls. Consequently there
is no size at most seven.

Finally, a zero-XOR ten-set of affine rank eight is a circuit.
Any unpaired direction in its eight-dimensional span (the
entire space) corresponds to a complementary four-/six-point
XOR. The projection has rank seven and precisely the shape
above. Pair directions cannot use all ten corrections and
are covered by the earlier reduction. Hence every direction
has smaller side at least eight, contradicting the 21-point
code moments.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d166-ten-zero-xor-rank-seven.cpp -o /tmp/ten-rank-seven
/tmp/ten-rank-seven
python3 rank-eight-d166-ten-zero-xor-rank-seven-scalar.py
```
