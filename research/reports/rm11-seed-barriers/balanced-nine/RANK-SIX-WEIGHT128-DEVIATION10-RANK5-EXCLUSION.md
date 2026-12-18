# Affine rank five is impossible at deviation ten

This closes both remaining affine-rank-five branches for
rank-six weight 128 at deviation ten. It does not settle
the cases of affine rank three or four. The proof uses
written reductions and exact integer replay, not Lean.

The [root frontier](RANK-SIX-WEIGHT128-DEVIATION10-FRONTIER.md)
allows ten deletions (zero flips), with ternary-active
support Ω of size 22, or six deletions and two flips, with
|Ω|=26. The [earlier pair bound](RANK-SIX-WEIGHT128-DEVIATION10-RANK5-TIGHT.md)
excludes the ten-deletion minimum m=22. Both remaining
branches have m=26.

## Exact quadratic representatives

Translate the root support to contain 0 and normalize its
five-dimensional affine span in the six-dimensional
symplectic space. Such a span has polar rank four; a basis
of its nondegenerate part and a generator of its radical
can be extended to an ambient symplectic basis.

The replay enumerates every polar-preserving linear map on
that span and every translation in it. Each linear map
extends to the ambient space: the complementary basis
vector's image is obtained by preserving its five
pairings with the mapped basis. The replay independently
checks that there are two images for each linear map.
The resulting ambient Gram matrix is nonsingular, so both
choices give invertible maps. As in the
[deviation-eight orbit proof](RANK-SIX-WEIGHT128-DEVIATION8-TWO-FLIP-RANK4.md),
these transformations only reindex the normalized mean
profile by an affine frequency map. Ordinary ternary-row
spectra preserve feasibility and support weight under
such a map.

The affine group has 368,640 elements. The enumerated
5,610 real roots with zero flips form three exact orbits;
the 458,240 with two flips form eighteen. The replay
checks exact coverage of both banks.

## Matched signed pairs of slices

For each representative split a required 64-entry V row
into two 32-entry spatial slices. For zero flips there
are four surplus lows and hence at most four exterior
ternary terms summed across three rows. Some row has at
most one exterior term. For two flips the low budget is
tight, so every row has no exterior term. For the former
case enumerate every choice of no exterior term or one
specific position; for the latter use no exterior term.

The support of each slice spectrum modulo three is inside
the quotient of Ω with any selected extra quotient point.
Enumerate every ternary assignment there and rebuild the
centered inverse and signed integer Walsh spectrum of
each slice. For each of the 32 actual spectral pairs
enumerate the allowed full-row magnitudes from the literal
four-entry Y menu (integer Walsh divided by four). Try
each sign of those magnitudes and deduce the two signed
slice coefficients by sum and difference divided by two.
This determines exact ordered signed pair constraints.
A common within-slice translation and global sign permit
choosing one member of the first slice's phase orbit;
these operations do not change the full-row magnitudes.
Bitset intersection checks every allowed companion slice.

Store the resulting full magnitude vector if its support
weight is even and the sum of per-direction minimum extra
lows is within budget. For ten deletions not one of the
three representatives has even one compatible row with
at most one exterior term. For two flips, sixteen
representatives have no compatible row. The other two
admit respectively four and nine magnitude vectors, but
no multiset of three vectors gives the exact local
singleton/no-low triples and total occupied weight 96
(154 occupied sites minus 58 in the distinguished row).
Thus neither rank-five branch is possible.

C++20 replay:
```sh
c++ -O3 -std=c++20 rank-six-t10-r5-orbit.cpp -o /tmp/t10-orbit
c++ -O3 -std=c++20 rank-six-t10-r5-signed-pairs.cpp -o /tmp/t10-pairs
/tmp/t10-orbit 0 5 | /tmp/t10-pairs 4 100
/tmp/t10-orbit 2 5 | /tmp/t10-pairs 0 96
```
