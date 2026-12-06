# Discharging A quadrilaterals and excluding pentagon-free third cores

Use the third contraction, its six port types, and the checked independent
A/B quadrilateral families. Assume the original cubic polyhedral graph
has no cycles of lengths 4,8,16,32,64. The third core has no facial
triangles. The target here is to rule out a third core with no pentagonal
faces; the argument is not a solution for all contracted cores.

## Three-small-neighbor exclusion at a clean A

Let A be an O,O,O,M quad. Test a run F,G,H of three consecutive
neighboring faces, each of degree 5,6 or 7. Since all quads are
independent, these lengths cover every possible neighbor below 8.
A clean A lies on no nonfacial dual triangle, so the first and third
faces of the run are disjoint. For each neighbor, enumerate its
face-boundary tag multiset subject to the two prescribed A-edge
endpoint tags. Enforce absence of the forbidden powers for the
neighbor and its two-face union with A. Between each consecutive
pair, there is a shared outer shoulder vertex, distinct from the
four center vertices and the other shoulder (a repeated outer
shoulder would force the middle face to be triangular). At that
shoulder, the two face-route tags must compose. Equal O or M
stays unchanged. At S or E, two short routes compose to a long
route (shared port is ordinary), a short and a long compose to a
short, and two long routes cannot share the edge. Use integer tag
counts to ensure each shoulder occurrence uses a distinct vertex.

Test the simple pair, rim-run, and center-plus-run boundary cycles.
All these boundaries are simple because the selected faces attach
along arcs in a disk and the only intersections are the listed
ones. For three consecutive rim neighbors, their union retains all
four original center vertices on its boundary. Adding A deletes
only the two inner center vertices. The verifier tries all four
start positions, every degree 5..7 choice and tag multiset, and
every compatible shoulder route. It leaves no state. Consequently
each clean A has at least two neighbors of degree at least eight.

## Capacity to pay A and B together

Give each B one half unit from all its neighbors. Give each clean
A one unit from any two of its degree-at-least-eight neighbors.
For a donor face F and distinct attached quads, their attachment
edges are pairwise vertex-disjoint because the quads are mutually
vertex-disjoint. Hence the disk formed by F and any subset of its
attached quads has a simple boundary. For each attachment add two
boundary vertices and the two off-interface quadrilateral tags.
If it is a B, a shared supermark sees the S_short type at F
and retains it after the union. Check all small donor tag multisets
and multisets of attachment edge types using the available
pairwise disjoint endpoint tags. Test every subset's interval.
The exact combined maximum possible hypothetical outflows
(one unit per A and half per B) for degrees 8,9,10 are 2,3,3,
respectively, at most the available negative charge d-6.
For degree >=11, floor(d/2)<=d-6 since quadrilateral neighbors are
never consecutive, and no individual transfer exceeds one.
Degree 7 pays only B (at most one, so half at most). Degree 6
pays neither. With Euler starting charge 6-d, all vertices of
degree >=6 have final charge <=0, clean A and every B have zero,
and the only positive faces can be dirty A and pentagons.

## No pentagon implies essentiality of nonfacial triangles

Assume additionally no pentagon in the third core. If a
contractible nonfacial dual triangle exists, take an innermost
triangular disk. Every interior vertex is clean: a triangle
through one of them is contained in the disk, since two
boundary vertices have a unique connecting edge, and a
nonfacial one would bound a smaller disk. There is at least
one interior vertex, else the triangle would be facial.
If B0 counts the boundary-to-interior edges, triangular disk
Euler gives the sum of the interior original charges 6-d as B0.
All three boundary vertices are dirty (on the specified
nonfacial triangle), so none can receive a unit clean-A
transfer. At worst half a unit per boundary edge leaves the
interior. Thus its final sum is at least B0/2>0, contrary to
each interior charge being nonpositive. This proves all
nonfacial dual triangles are essential in this subclass.

## The dirty-A extra chord

For the three consecutive faces F,G,H from the first step a
dirty A may have an additional chord, i.e. F and H may share
an edge. If they instead are disjoint, the clean calculation
still applies to the run (irrespective of any chord involving
the fourth, unselected neighbor). In the extra-edge case, the
dual triangle A,F,H is nonfacial and hence essential. The rim
triangle F,G,H has the same mod-two homology class, since their
symmetric difference is the sum of the two facial triangles
A,F,G and A,G,H. Thus both triples of primal faces form regular
neighborhoods of essential triangles, i.e. Möbius bands with
simple boundary; their internal shared edges have disjoint
endpoints within each such triple. The four-face union A,F,G,H
has Euler characteristic 4-6+2=0: four faces, six common
edges, two fully selected cubic vertices at the center. No
extra fully selected vertex exists, because a common vertex
of F,G,H would require the two rim edges on G and its
A-shared edge to form a triangular facial boundary on G,
contrary to degree(G)>=5. Any chosen-face union in this cubic
embedding is locally a surface with boundary (one or two
selected face sectors at a boundary vertex). This connected
four-face union contains the essential triangle and is
nonorientable, so it is also a Möbius band, with one simple
boundary. In particular the two extra chord endpoints are
distinct from all checked center and shoulder vertices.

The exact chord verifier enumerates the extra shared edge's
two independent endpoint route compositions, consuming the
private tag occurrences of F and H. It tests the two-face
F,H union, the A,F,H and F,G,H Möbius boundaries, and the
four-face Möbius boundary. The new union counts are obtained
by replacing the two duplicated edge endpoint tags by their
composed tag and subtracting two from the corresponding
base boundary length. There are zero survivors, both on the
d6/7 no-pentagon palette and on the relaxed d5/6/7 palette.
Thus in the no-pentagon subclass even a dirty A has at least
two degree-at-least-eight neighbors.

Now pay ALL A by the identical two-neighbor rule. The same
capacity argument applies and every final charge is nonpositive,
contradicting projective Euler total +6. Hence under the no-power
hypothesis the third core must contain a pentagon. This is the
claimed scoped result.

## Pentagon controls (not a charge solution)

The exact standalone pentagon catalogue has ten types. Exhausting
common-edge endpoint tags and the simple union boundary, the only
relaxed neighboring pentagon pairs are index pairs (0,1),(1,1),
(2,4),(3,4),(4,4), with indices and exact tags in EXACT.log.
Surviving local states are not asserted realizable. The remaining
pentagon charge is not yet eliminated.

Replay with the five Python scripts listed in SOURCE.sha256,
in the order explore, clean_three, chord, capacities, pentagons,
and compare their concatenated stdout to EXACT.log.
