# Exact uniform prefix fibers can require nearly twice as many fractional coordinates as retained rows

This is an obstruction to a rounding strategy, not a negative result
about Tokushige's Problem 12.

Use the representation of a fractional ternary color by
z ∈ T = conv{1,ω,ω²}, where ω is a primitive cube root of unity.
An exactly uniform row is a single complex equation: its shifted
z-values sum to zero. Fix g disjoint pairs of singleton coordinates
and leave q≥1 unused coordinates, with n=2g+q=3k+1. Use an all-ones
reference row and one additional row per pair, changing the coefficients
of that pair alone from 1 to ω. The r=g+1 complex rows are independent:
the differences from the reference have disjoint supports, and only
the reference is nonzero on the unused coordinates.

Subtracting the reference equation forces the two values in each
pair to be opposites. Both are fractional, because no negative of
a vertex of T lies in T. The sum of the q unused values must be zero.
If they were all integral, three equal hue counts would be necessary,
so q would be divisible by three. If there is exactly one unused
fractional coordinate, its value is in the Eisenstein lattice (it
is the negative sum of the other vertices). The only nonvertex
lattice point of T is zero: every nonzero lattice point has modulus
at least one, whereas any point in T other than its vertices has
modulus less than one. The remaining integral counts therefore
require q-1 divisible by three. Conversely choose zeros on the
pairs and on q mod 3 unused coordinates, with balanced triples
on the other unused coordinates. Thus the minimum possible
number of fractional coordinates is exactly
`2g + (q mod 3)`, arbitrarily close to twice r.

These constructed centers have easy integral witnesses for the actual
inequalities. Choose the reference word with counts k,k,k+1, and give
distinct letters to the two positions changed by the rank-2 center
when that row is present. Shifting those two distinct letters changes
a count by at most one, so rank 2 holds. Every subsequent row changes
only two positions and has tolerance at least three. The example
therefore separates exact-centering before rounding from the desired
inequalities; it does not disprove them.
