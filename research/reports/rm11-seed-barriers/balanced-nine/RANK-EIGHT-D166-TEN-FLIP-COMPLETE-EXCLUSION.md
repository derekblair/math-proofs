# Ten flips are impossible at d=166

This completes the ten-flip exclusion in both remaining
rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
At half-distance 166 the remaining flip counts are
12, 14 and 16. This is a written proof with exact replay,
not an end-to-end proof of the problem or a Lean proof.

By the [21-point moment check and small-side reduction](RANK-EIGHT-D166-TEN-FLIP-NONZERO-XOR-EXCLUSION.md),
it is enough to exclude a side of size at most seven
with all ten correction sites occupied, unpaired,
and with projected XOR zero. Its affine spectral hull
has dimension at most five: dimension six at this size
would require an affine basis and a doubled peak of 54,
above the cap 48. The ten correction sites are distinct
in the seven-dimensional spatial projection.

The number n of negative signed terms in T=10−2n
has constant even parity: A is zero somewhere and
there T must have magnitude 2 or 6. The quadratic phase
q0=1+bit1(n) then gives the sign of σ at every zero of A.
The actual phase q can equal q0, or differ by the indicator
of a codimension-two flat (which must be the rank-five
spectral hull). This is because the phase difference
has degree at most two and vanishes outside the hull.
Factor each of its defining affine coordinate indicators
in the Boolean polynomial ring.

For q=q0, a necessary condition comes from the
seven-dimensional Walsh row W of q: on its nonzero
support a bent extension has the same sign W(x)/16
on both outer lifts at x. Therefore a nonzero W(x) at
a correction site must agree with that correction's
specified sign. No q=q0 candidate passes this necessary
check in the exact enumeration.

When q differs, let A=4B on the rank-five hull.
Here σ is the opposite of the sign of q0. The
[scalar replay](RANK-EIGHT-D166-TEN-FLIP-ZERO-XOR-RANK-SEVEN-PROJECTION.md)
shows that the union of the admissible magnitudes of B
is {1,3,5,7,9}. The size-seven spectra fail even the
union, so only a six-point affine spectral basis is
possible. In its signed-basis normalization the centered
integer peak has magnitude nine precisely at weights four
and five in the five-dimensional cube. These six positions
are affinely independent. At each such peak the palette
requires |T| at least six. Also, every |T|=10 position must
lie in the hull, since it cannot occur at a zero of A.

Normalize the spatial correction set separately by choosing
an affine basis and making its signs positive. The extra
points are distinct and outside the basis, their XOR is
determined by the basis, and their sign product is even.
Enumerate all such normalizations in ranks four through
seven (ten points cannot fit in affine rank three). For
the changed phase enumerate the 10,668 affine codimension-two
flats, testing the two peak geometry requirements above,
then polar rank six, then the same necessary W sign check
with all outer lifts allowed. The counts are:

| Affine rank | Signed rows | Peak-compatible hulls | Rank-six phases | Sign passes |
| --- | ---: | ---: | ---: | ---: |
| 4 | 432 | 405 | 0 | 0 |
| 5 | 3,760 | 7,495,950 | 7,288,320 | 0 |
| 6 | 1,820 | 5,907,825 | 5,441,310 | 0 |
| 7 | 112 | 328,104 | 275,184 | 0 |

There is no small side. The 21-point code contradiction
therefore excludes the remaining zero-XOR ten-flip branch.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d166-ten-zero-xor-all-ranks.cpp -o /tmp/ten-all-ranks
/tmp/ten-all-ranks
```
