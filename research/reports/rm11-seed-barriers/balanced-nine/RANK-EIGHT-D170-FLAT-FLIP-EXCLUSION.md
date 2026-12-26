# Flips in a 3-flat cannot give rank-eight half-distance 170

The [flip-shape screen](RANK-EIGHT-D170-FLIP-SHAPES.md) leaves
one six-flip shape (six points in a 3-flat) and two eight-flip
shapes (a 3-flat or a rank-six affine circuit). Here the six-flip
shape and the eight-flip flat are both excluded in both rank-eight
quadratic types. At d=170 only the eight-point circuit remains.
The complete rank-eight profiles are not solved; no Lean claim.

## Proper half-row rank is impossible for a flip set in a 3-flat

Use the half-row setup of
[the zero- and two-flip exclusion](RANK-EIGHT-D170-ZERO-TWO-FLIP-EXCLUSION.md).
On either frequency side write Hh=2A+3G, where A is the integer
Walsh transform of the centered ternary half-row and G the
transform of its odd-entry correction. Write p for the restriction
of H(epsilon 1_F) to the same side and set R=p−G. Then
```
2 A(y) - 3 R(y) = sigma(y) b(y),     b(y) in {12,-4,-20,-36}.
```
The inverse of R is supported in the projection of F into the
7-dimensional spatial slice. Its nonzero values are even and
of magnitude two: at an unpaired flip it is the difference
of two signs, and at a paired flip it is the sum of two signs.
Consequently R/2 is the transform of a ternary word supported
in an affine space of dimension at most three with at most w
nonzero terms.

If the ternary Fourier support on one side has affine rank below
seven, its centered inverse has integer Fourier support in the
same proper affine hull. Thus A=0 on some affine 6-flat inside
the side. On that flat sigma R = −b/3, so R is nowhere zero
and sigma R=-4 when |R|=4, or 12 when |R|=12. On the other hand
R, up to a character from translating its inverse support,
depends only on three linear functionals. The equation now
makes sigma on the 6-flat, up to that character, also depend
only on those three functionals: its sign is determined by the
value of R and the rule for its magnitude. Its quadratic polar
rank is at most three there. But restriction of a nondegenerate
alternating polar form on dimension eight to a codimension-two
subspace has rank at least four. Contradiction.

Thus every side contains at least eight points and affinely
spans seven. When w=8, m=17, so every split is 8+9. When w=6,
m=19, a split is 8+11 or 9+10.

## Nine-point sides fail the exact signed join

A nine-point full-rank side can be affine-normalized to
0, seven basis vectors, and one extra vector of Hamming weight
2..7. The basis signs normalize to positive and the extra sign
is arbitrary. For each of these twelve normal forms the integer
Walsh row A is obtained by centering the inverse in F3 and
then taking the integer transform.

In this normalization R/2 is a sign character times a function
of three binary linear coordinates. Enumerate the 11,811 distinct
3-dimensional spaces of coordinates in seven dimensions by
their greedy ordered basis, and all ternary tables on eight points
of weight at most w. Their 3-bit transforms give the values of
R/2 before multiplication by the affine sign character.
At each y the identity above allows zero, one or two of the
possible character signs. A forced sign is a linear equation
on the character. Inconsistent systems are rejected by exact
binary elimination. Allowing **every** affine sign character
only relaxes the requirement. The replay finds no magnitude join
for any of the twelve normal forms at w=6 or w=8, even before
checking the quadratic sign sigma. (The optional phase check
reconstructs sigma uniquely from the sign and magnitude, but is
not needed for this exclusion.) Thus w=8 in a 3-flat is impossible.

## The two sides together exclude six flips

Choose the spatial pairing direction outside the direction of
the flip 3-flat. Choose a complementary slice whose affine
translate contains the flip flat. There are then no paired flips,
and all projected flips lie on one truth side. On the plus and
minus frequency sides the spatial vectors transformed to R/2
partition the six flip positions, because at each one the
two possible signs in the other truth slice give, up to the
same fixed flip sign, the two choices (0,1) or (1,0).
One may choose coordinates with the flip flat in the zero truth
side: a translation to arrange this multiplies both transforms
by a character, which does not change the argument.

A 9+10 split was excluded, leaving 8+11. In the normalized
eight-point side, A=27 on an affine basis. At those frequencies
the integer identity forces R=6: it must satisfy 54−3R of magnitude
4,12,20 or 36 with |R|≤12, and R is even. The R/2 word must
therefore have odd support size at most six. One term cannot
give transform magnitude three. Three terms can attain
magnitude three only on a proper affine flat (all three signed
characters must agree), which cannot contain that affine basis.
Thus R/2 has exactly five terms on the short side, and exactly
one on the eleven-point side.

For the latter side all eleven full-rank ternary spectra are
normalized by their signed affine basis and three extra columns.
Coordinate permutations of the seven basis vectors permute
the seven binary rows of the extra-column matrix, so it is
enough to enumerate those rows in nondecreasing order.
There are 16,320 normalized signed candidates. An affine
sign character times 1 is the full set of possible transforms
of a signed spike. It imposes |A|≤21 with A odd at all
frequencies, leaving 497 candidates. All 256 affine characters
are then checked against the pointwise magnitude identity.
Not one works. This excludes the six-flip case.

Reproduce the exact integer replay:
```sh
c++ -std=c++20 -O3 -Wall -Wextra rank-eight-d170-flat-flip-join.cpp -o /tmp/d170-flat-flip
/tmp/d170-flat-flip
```
