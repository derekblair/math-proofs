# Triangular faces: a limit of the local certificate and an exact contraction

The bounded skew price technique with |T|<=1 does not extend from minimum
face length 5 to 3 merely by enlarging the radius-one clean wheel catalogue.
It can fail even if all clean charges are merely required nonpositive.
Let the charge be 6-d plus the skew prices along all incident dual edges.
The allowed center-3 neighbor word (6,6,6) requires T(3,6)<=-1, so equality.
The allowed center-5 word (6,6,6,6,6) requires T(5,6)<=-1/5.
The allowed center-6 word (3,6,5,6,63,6) has charge
    -T(3,6)-T(5,6)+T(6,63) >= 1+1/5-1 = 1/5.
The listed words avoid 4/8/16/32 under all proper rim runs and central
subsets; an independent integer script verifies them. Matching actual
neighborhoods or contracting triangles are strictly richer modeling routes;
this is not an obstruction to mathematical existence of a stronger proof.

There is a direct contraction reduction. In a simple cubic polyhedral
embedded graph with no C4, distinct facial triangles are vertex disjoint:
if they meet at a vertex they share an edge by cubicity, and that shared
edge can be deleted from their union to exhibit C4. Contract every facial
triangle to a vertex, marking its image. The result is still simple and
cubic. Two edges between a triangle and a single outside vertex would
make C4 via the two-edge path within the triangle. Two edges between two
triangles would make C4 via the one-edge connector in each triangle. These
are the only possible new parallel edges, and no loops arise. At each
triangle its three external half-edges become the three at the contracted
vertex. The surface embedding is obtained by shrinking each closed triangular
face disk. Every remaining face touches a triangular face, if at all, in
exactly one edge, since cubic face-sector intersection at a vertex entails
a shared edge and polyhedrality forbids a second intersection. Thus each
remaining facial boundary shortens at each such triangle by one edge,
retains simple cyclic order, and cannot collapse to fewer than three edges:
the triangles are disjoint and any remaining face originally has length
at least five, so at most half its edges disappear. A new shared vertex
between two remaining faces only occurs when both touched the same
triangle; their adjacent edges on that triangle meet at a corner, where
cubicity says the two other faces already shared the external edge. This
external edge survives and contains the new vertex. Even if they both touch
two contracted triangles, that creates no second edge because their
original intersection was already exactly the single external edge. Thus
all intersections stay polyhedral, and the quotient remains cellular.

If a simple cycle in the contracted graph has length l and visits k marked
vertices, then it gives a simple original cycle of each integer length in
[l+k,l+2k]. Route through each corresponding triangle between the two
distinct incident half-edge attachments, taking either one or two internal
edges independently. The internal triangles are vertex disjoint, and the
core cycle visits each marked and unmarked vertex at most once. This proves
the lifting interval. It reduces finding a power-of-two cycle to the
(nontrivial) weighted interval problem; a power-of-two core cycle alone
does not suffice.
