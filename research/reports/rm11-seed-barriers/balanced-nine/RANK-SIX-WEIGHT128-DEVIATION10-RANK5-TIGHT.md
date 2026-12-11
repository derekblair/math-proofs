# Ten deletions at affine rank five need more than 22 lows

This tight-budget result is part of the
[deviation-ten frontier](RANK-SIX-WEIGHT128-DEVIATION10-FRONTIER.md).
It excludes m=22 for ten deletions of affine rank five.
It does not exclude m=26. This is not end-to-end Lean
verification.

The signed basis census gives 22 ternary-active directions
for this branch. Enumerate the actual quadratic signs in a
canonical rank-five symplectic span. Translation puts zero
in the deletion support. An affine basis of that support
defines five frequency coordinates; a frequency translation
normalizes the relative ternary signs on the basis. These
operations reindex the spectrum by an affine map, preserving
Walsh feasibility. The quadratic phase remains in the
computed sector means. The exact root enumeration gives
5,610 viable deletion supports and 243 distinct ordered
two-column mean profiles after normalization.

With m=22 every direction in Ω has exactly one low; all
others have no lows. The ternary spectrum of each non-origin
V row vanishes off Ω. Split a row into two spatial slices
of size 32. In each slice the ternary spectrum is supported
on the same eleven-point quotient of Ω. The 68 distinct
masks and their 125 profiles up to sorting the means in
each pair are all checked.

The ordinary nonconstant four-point projections use the
literal Y values {-14,-6,2,10}, divided by four after
the integer Walsh transform. Every projection in a sector
of mean y is y−2 modulo four: changing two signs from the
mean subtracts half the sum of two Y entries, which is
two modulo four. The two means in each spectral pair
agree modulo four. Indeed the root transform is constant
on the pair up to multiplication by the quadratic sign
and is even. Therefore the two full row coefficients agree
modulo four, regardless of sign. Their half-sum and
half-difference are both even. Every slice magnitude is
also at most twelve, by the triangle inequality.

For each mask enumerate all 3^11 ternary assignments and
compute the centered inverse and ordinary integer Walsh
magnitudes of each slice. At a spectral pair, magnitudes
u,v allowed by the two means give the necessary unordered
slice magnitudes (u+v)/2, |u−v|/2. Demand that the same two
slice magnitude vectors meet these conditions in all 32
pairs. Bitset intersections implement this exact necessary
condition. None of the 125 profiles has a matching pair.
The replay checks 12,045,996 ternary assignments in total.

C++20 replay:
```sh
c++ -O3 -std=c++20 rank-six-t10-rank5-root.cpp -o /tmp/r5-root
c++ -O3 -std=c++20 rank-six-t10-rank5-pairs.cpp -o /tmp/r5-pairs
/tmp/r5-root 0 5 | /tmp/r5-pairs
```
