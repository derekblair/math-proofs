# Nineteen flips at distance 160 require every side to have at least six sites

This narrows the nineteen-flip branch of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4)
at half-distance 160. It is an exact computer-assisted reduction,
not a proof of that branch or Lean verification.

There are 21 ternary spectral sites. The earlier palette and
high signed-moment restrictions exclude sizes at most three and
show that a side of size four or five would carry all but one of
the nineteen flips as its eighteen correction sites. Only the
rank-two weight-32 flat and the rank-three weight-80 affine basis
are possible at size four; the only size-five shape is the
rank-four weight-88 affine basis. The weight-32 flat needs at
least two occupied pairs to span affine rank seven, so cannot
occur with nineteen flips and eighteen small correction sites.

For either surviving basis the phase equals the reference
quadratic phase given by the signed palette at A=0: the hull
has codimension at least three, so a nonzero phase difference
of degree at most two cannot be supported there. At most one
pair collapses. If one collapses it is occupied on the small
side; otherwise two flips would not contribute to its eighteen
distinct correction sites.

## Exact coset replay

Normalize the basis and its signs. On each spatial coset of the
hull period, the unpaired correction signs are the centered
inverse sign, so only the subset of period coordinates remains
to choose. A paired correction has either sign and must be at
a centered zero. In the quotient the integer Walsh equation
uses only the count per coset. It gives 11 profiles at size
four (five unpaired and six with one pair), and 150 at size
five (100 and 50 respectively).

For size five, permutations of the five spectral affine basis
points give signed-affine symmetries of the quotient. They
reduce the projected profiles to five explicit orbits, with
sizes 10,30,60,30,20. If the affine spectral map has linear part
L and translates by t, the spatial map is L transpose and its
sign multiplier is the character of t. The paired sign, not
just its location, is included in the orbit key.

For each profile an affine spatial shear fixing the quotient
can translate the period subset independently on an affine
basis of occupied quotient cosets. Put one point at zero in
each anchored fiber. At size four with no pair also normalize
the two-point fiber to {0,1} and use the period linear
stabilizer of that direction. With one pair put its point at
zero. The remaining period linear symmetries or their stabilizer
are used only to choose a first-fiber representative. The
checker still enumerates all other subsets in the finite domains.

For each nonzero period frequency the Walsh transform of the
correction row must have absolute value 2 or 6 at every
quotient frequency, since the small integer Walsh row is zero
off its spectral hull. Enforce these as finite tuple
constraints on the individual fiber transforms. Domain
propagation deletes a value only when it has no supporting
tuple at a frequency; branching still exhausts all remaining
subsets. Check the palette, reconstruct the phase, and impose
the inverse signs at a complete leaf. Of the 506,880 size-four
pin passes and 184,320 size-five pin passes (counting only these
normalized replays), none passes the opposite correlation bound.
No opposite spectral rows of sizes 16 or 17 need enumeration.

## Reproduction

Compile each C++ file with `c++ -O3 -std=c++20`.
The size-four checker takes a half-open interval of projected
case indices, so `rank-eight-d160-w19-small4-coset-csp.cpp`
can be replayed in eleven independent runs, `i i+1` for
i=0,...,10.

For size five, pipe the output of the compiled
`rank-eight-d160-w19-small5-projections.cpp` into
`python3 rank-eight-d160-w19-small5-orbits.py`. Feed each of
the five output rows to the compiled
`rank-eight-d160-w19-small5-coset-csp.cpp` with an index
argument 0 through 4. The final field is the orbit size,
not an input to the subset search.
