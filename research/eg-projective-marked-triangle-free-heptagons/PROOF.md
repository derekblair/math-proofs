# Triangle-free heptagon adjacency with length 32 available

Let the core be a finite simple connected cubic graph
polyhedrally and cellularly embedded in the projective plane,
with all face sizes 5, 6 or 7. Mark an arbitrary subset of
its vertices and replace each mark by a triangle using three
distinct attachment vertices.

**Theorem.** Suppose the heptagon adjacency graph (adjacency
means a shared core edge) contains no triangle, and no marked
core vertex lies on two pentagons. Then the truncated graph
has a simple cycle of length 8, 16, or 32. In particular:
* there is no restriction on marks if pentagons are pairwise
  nonadjacent;
* the class includes every such core whose heptagon adjacency
  graph is bipartite, not just those whose adjacency graph is a forest;
* no core order, heptagon count, mark count, or edge-width
  bound is assumed.

In contrast to the 8/16-only theorem in PALETTE.md, here the
heptagon graph may have simple 5- and 6-cycles and other
longer cycles. This is a restricted-family result, not the
unrestricted Erdős–Gyárfás conjecture. The unmarked case
uses the pinned unmarked theorem cited in PALETTE.md.
The result for a nonempty mark set is self-contained.

## Lift, local table, and disk arithmetic

A core cycle of length d containing m marks has simple
lifts of every length d+m through d+2m by independent
one- or two-edge paths through the replacement triangles.
Assume no lifted 8, 16 or 32. The one- and two-face
necessary conditions of PALETTE.md still apply (they
only require absence of 8 and 16). We use its 11 face
types and exact contact table. A face and all its
neighbors are distinct because the geometric dual is
simple; neighbors along consecutive edges of the same
face are adjacent by the three distinct facial sectors
at their primal common endpoint.

For a union of selected faces forming a disk, with e
internal shared edges, the boundary length is the sum
of selected face sizes minus 2e. Its mark count equals
the sum of selected face mark counts minus the number
of marked endpoints over the internal edges, counting
with multiplicity. Indeed a core vertex incident to one
selected face is counted once; one incident to two
faces is counted twice and subtracted once for their
shared edge; one incident to three selected faces is
counted three times and subtracted three times.
The latter vertices are exactly the interior vertices.
These identities use cubicity.

If consecutive neighbors of a center face have no
mutual chords other than the edges of their own chain,
their union with the center forms a disk. Glue the
first neighbor to the center along their edge.
Subsequent neighbors meet what is built along two
consecutive boundary edges, one belonging to the
center, the other to the preceding neighbor, sharing
the primal corner of the center. No other common vertex
can occur without a further shared edge by cubicity
and polyhedrality. The overlap is thus a simple
boundary path and disk gluing is legitimate.

## No marks on pentagons

A face of type P4 is already impossible by the single-
and two-face table: four marks on a pentagon force two
marks on some edge, but there is no such P4 contact.
If P5 occurs, every edge meets a B4. Its five distinct
B4 neighbors are cyclically adjacent. Since the heptagon
adjacency graph is triangle-free, this five-cycle has
no chords: any chord of five cyclic vertices creates
a triangle. Choose four consecutive B4 plus P5.
The resulting chain disk has seven internal edges
(four to the center and three between neighbors), and
length (5+4\cdot7-2\cdot7=19). Its total selected-face
mark incidence is (5+4\cdot4=21); the four center
edges contribute eight marked endpoints, while the three
chain edges contribute three through six endpoints in
total, since the common P5 corner on each is marked.
Thus the boundary mark count is between seven and ten,
and the lift interval contains 32. This contradicts
avoidance, eliminating P5.

At the marked corner of a P1 the two adjacent faces
must be among P1,H3,B2 by the mixed contact row. If
neither were P1, they could not meet each other:
H3–H3, H3–B2 and B2–B2 have no permissible contact.
Therefore a P1 mark belongs to at least two pentagons.
Under the hypothesis this is impossible. All pentagons
are consequently P0.

## The H3 face forces 32 even without the triangle restriction

Assume H3 occurs. Its marks alternate and all six
boundary edges have one marked endpoint. Since P1 is
absent, all six neighboring faces are B4. They are
distinct and cyclically adjacent. In any three consecutive
neighbors, if the two endpoints are nonadjacent, their
union with H3 is a chain disk of length
(6+3\cdot7-2\cdot5=17). Its total selected-face mark
incidence is (3+3\cdot4=15); three mixed center edges
contribute three marked endpoints and the two chain
edges at most four. Thus the boundary has between
eight and twelve marks. Its lift interval contains 32.
It follows that absence of 32 forces all six chords of
cyclic distance two between the B4 neighbors.

In the particular theorem being proved, these chords
already contradict heptagon triangle-freeness. There is
also an unconditional contradiction, which is useful
even when the heptagon graph contains triangles:
the center and its six neighbors now give an embedded
simple graph with seven vertices and eighteen edges,
saturating the projective-plane bound 3V−3, so there
are no additional diameters between opposite neighbors.
The given embedding must have only triangular disk
faces: its double cover is connected (otherwise each
copy violates the planar bound) and has the saturated
planar edge count, so triangulates the sphere. The
free deck involution exchanges triangular faces and
each projects injectively, since identifying any two
vertices of a triangle would create a loop. This is
the same saturated-lift argument developed in the
unmarked companion proof.

The H3 center keeps all six original incident edges in
this skeleton. Its rotation link is the original cyclic
ring, so six faces of the skeleton meet the center.
Euler gives twelve faces in the skeleton, and hence
six others would have to be triangles in the ring graph. A single
unoriented triangular cycle cannot bound two of these faces:
then its incident edges would have to be consecutive on both
sides of the rotation at each corner, impossible since every
ring vertex has degree five in this skeleton.
That ring graph is (C_6^2), the six-cycle plus just
its six distance-two chords. Its only triangles are the
six cyclic consecutive triples and the two alternating
triples. Let (x_i) indicate whether the consecutive
triple ({i,i+1,i+2}) is one of the other faces.
The cyclic edge ({i,i+1}) has exactly one face
outside the center star. It belongs to only two eligible
triangles, forcing (x_{i-1}+x_i=1) at all six edges.
Hence exactly three consecutive triples are used.
Even with both alternating triples that would give at
most five outside faces, not six, a contradiction.

Thus H3 cannot occur in any avoidance configuration
with no marked pentagons.

## Close the marked component

At a marked corner of B2, both its incident boundary
edges have one marked endpoint (B2 has no allowed
double-marked contact). Each must meet B4 since P1 is
absent. The two distinct B4 are adjacent at that core
corner, so with B2 they make a heptagon triangle.
This contradicts the hypothesis. Now all remaining
marked types H4,B3,B4 have no allowable contact to an
unmarked face P0,H0,B0. Since the dual is connected
and has a pentagon, any nonempty set of marked faces
is impossible. Every mark meets a face, so we conclude
the claimed cycle exists.

The finite contacts, patch intervals and saturated
ring contradiction are checked by `check.py` with
exact Python. Geometry is a written proof, not Lean-verified.
