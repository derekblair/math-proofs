# Quadratic parity excludes the 32-low flat

This closes the last deviation-eight branch in the rank-six,
weight-144 profile of Lou–Xu–Wang Open Problem 1, on balanced
nine-variable nonlinearity 242. The entire weight-144 profile
is not excluded. This is an exact computer-assisted check,
not a Lean certificate.

The branch has eight deletions on an isotropic three-flat.
Let Z be the dual frequency space, and Omega the affine
three-flat where the normalized V mean is zero; off Omega
the mean is -8. The direction space of Omega is Lagrangian
for the dual polar form. To see this, after translating and
normalizing the deleted spatial affine three-flat to a
linear space L, the polar of the signing quadratic vanishes
on L, so its sign restricts to a character. The restricted
Walsh sum is supported on a coset of the annihilator of L.
Under the isomorphism given by the nondegenerate polar form
that annihilator is L itself. Thus the dual polar restricted
to directions in Omega is zero. The elliptic Q that
distinguishes U active and singular sectors has nonsingular
polar, irrespective of the shift of the active mask.

## Signed row atlas and joins

For each non-origin V row let e count its exterior
magnitude-two positions, and let F,T count magnitudes
six and ten on Omega. The exact possible weights are
given by the formula 32 + (3T + F - e)/2. Every exterior
hyperplane disjoint from Omega needs a positive even
number of tags. It needs at least two by the pure -8
argument in the preceding deviation-eight report;
evenness follows because its restricted Walsh spectrum
has squared spectrum norm 32(36 - number of tags) and all
coefficients even. In particular the spatial sum is even,
so the spatial squared norm is even.
Across the seven exterior hyperplanes this implies e >= 4.

In this branch the sum of the three e values is at most 24.
The signed atlas tests every tag set for e from 4 through 9,
up to affine maps preserving Omega. On the seven nonzero
quotient classes, first take the count vectors up to
GL(3,2). The hyperplane lower bound ensures the occupied
classes span the quotient. A shear into Omega can send
one tag in each of three independent occupied classes to
zero, giving the finite anchored atlas. An exact affine
color isomorphism test reduces these to 2, 1, 10, 12, 69,
and 68 tag masks by size. The inverse ternary Fourier
transform then restricts each of the eight partial
spatial columns to a signed word over the supported
quotient classes; the eight-point signed Walsh column
tables check integer compatibility without choosing any
unphysical sign. A common sign and one linear sign
character on the leading partial word are normalized out.
These act by global sign / spatial translation on the
finished row and preserve its quadratic parity.

In particular e >= 7 for every row. If one has e >= 10,
the other two must have e=7 and total exterior spending
is at least 24. Both e=7 rows require a magnitude-six
term in Omega, impossible with zero remaining surplus.
Thus the computed atlas covers all three rows. The complete
local menus on Omega yield only e triples (7,7,7), (7,7,8)
and (7,7,9), with each row of occupied weight 32.

The affine join fixes the first seven-tag row and considers
every affine map of the second and third tag orbits
preserving Omega. Such maps have the form
(i,j) -> (g i, h j + L i + c) in quotient and fiber
coordinates. For each g,h, enumerate the shifts at an
independent quotient basis and at zero; other shifts are
forced. Exterior coordinates must have zero, two or three
tags, never one. The eight interior local magnitude menus
and the total surplus are checked explicitly. There are
no pairs of affine maps for (7,7,7) or (7,7,9).
The two (7,7,8) orbits leave 221,184 and 36,864 affine
map pairs respectively; these are not counts of distinct
spectral triples.

## The parity obstruction

Let u and v denote a corresponding pair of spatial U and
V rows. They are ternary, with complementary support. Write
their integer Walsh transforms as W_u and W_v. The branch's
local U menus have W_u divisible by 4; the V row has W_v
congruent to 2 modulo 4 at every frequency. Therefore
P_u = W_u/4 modulo 2 and P_v = (W_v-2)/4 modulo 2
are Boolean quadratic polynomials. Indeed, expand each
character as the product of (1-2 a_i x_i) and work
modulo 8. The coefficient of a_i a_j in P_u is the
parity of occupied spatial points with x_i=x_j=1. The
corresponding coefficient of P_v is identical because
the supports are complementary and that slice has 16
points, an even number. Thus P_u and P_v have the same
polar form independently of U signs. The replay checks
this identity for every signed V row by comparing its
Walsh parity with the occupied spatial mask's quadratic
moments, at all 64 frequencies.

The scalar check on the root U signs and all 64 relative
active-mask shifts leaves only root U magnitudes 0 and 8.
In particular the origin projection contributes zero
to Walsh divided by 4 modulo 2. Summing all four U
projections at a sector recovers the original U entry
of radical index zero, modulo 8. That entry is 0 modulo 8
in a singular sector and 4 modulo 8 in an active sector.
Consequently the sum of the three P_u is Q. The sum of
the three signed V polar forms must therefore be
nonsingular and isotropic on the directions of Omega.
None of the surviving affine map pairs admits signed
rows with such a sum. This excludes the case.

## Replay

Run **python3 rank-six-144-t8-flat32.py** with a C++20
compiler. It compiles the existing exact affine color
compressor, **rank-six-144-t8-flat-v-profiles.cpp** and
**rank-six-144-t8-flat-join.cpp**, regenerates the
signed row atlas and repeats the full affine join.
