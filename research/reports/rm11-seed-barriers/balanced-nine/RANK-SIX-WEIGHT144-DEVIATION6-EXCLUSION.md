# Rank-six weight 144 cannot have deviation six

This excludes the next deviation in the
[elliptic rank-six residue](RANK-SIX-WEIGHT144-DEVIATION4-EXCLUSION.md)
of the balanced nine-variable nonlinearity 242
question. It is not Lean verification and does
not close the residue.

## Scalar screen

At deviation six, m+6≤48 and m+6 is divisible
by four. The half-sum cost is h0+2h2=88−2m.
Zero, one, and two flips give six, five, and
four root positions, respectively. Three flips
would need at least 48 lows by the three-term
ternary support bound and is impossible.

Build normalized polar frames by extension:
an isometry of two spans with the same alternating
Gram matrix extends to the ambient symplectic
space. Thus at each dimension retain one frame
for each Gram matrix before adding an independent
point. This gives 1, 1, 2, 8, 63, and 868 frames
of dimensions zero through five. The rank-three
or higher cases may be degenerate; the enumeration
does not assume those spans are nonsingular.

In each frame choose all remaining support
points and which ones were flipped. Recompute
the signed real root transform, reject means
below −14 and enumerate all signs on the
half-sum root. Try every relative translation
of the active elliptic quadratic. Then check
the scalar reachability of m, h0+2h2 and
h0≥2 using the literal local menus. The resulting
mean profiles are:

| Flips | Affine rank | m | Ordered means | Ternary support |
|---:|---:|---:|---:|---:|
|0|3|26|6|24|
|0|4|26|24|24|
|0|4|30|24|24|
|1|3|34|11|32|
|2|2|18|6|16|

The weight of all three non-origin V rows
must be 111−m/2−2w.

## Exact exclusions

For two flips the six surviving profiles each
have a pure exterior −8 hyperplane. Every row
needs at least two exterior terms there, but
the surplus is only two.

At m=26, the zero-flip profiles compress to
one affine orbit at rank three and two at
rank four. The two-surplus signed joins exclude
them all, even allowing every eligible exterior
tag in any row.

At m=30, the two affine rank-four profiles each
have 40 pure −8 exterior directions and only
six surplus lows. Each modified exterior sector
costs at least two, so an individual row can
have at most three tags. Mark every candidate
tag set with a distinct color, then collapse
by exact affine maps preserving that color
and the original means. The 10,701 tag sets
per profile reduce to 37 and 31 exact marked
orbits. No orbit admits even one row with
the required literal magnitude menus.

At one flip with m=34, all 32 exterior directions
have mean −8. The surplus is two, hence either
no exterior change occurs or there is a single
changed sector shared by two rows. Its marked
affine orbit is one of three. In each case
generate the rows with no tag or that tag and
join them at occupied weight 92 and surplus
two. None passes.

Replay: `CXXFLAGS=-march=native python3 rank-six-144-t6-closure.py`
with Python 3, NumPy and C++20. The compiler flag
is optional.
