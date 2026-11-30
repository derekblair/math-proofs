# Five marked blocks suffice in the global P1 envelope

Assume the preceding P1-cograph and six-block envelope theorems
for a simple cubic polyhedral projective-plane third core, with
original cycles of lengths 4, 8, 16, 32, 64 absent. A P1 is a
pentagonal core face carrying one first-round triangle mark; its
block consists of the P1 faces at that mark, of size at most 3.
Let Q be the simple adjacency quotient of these blocks. Then
every component of Q has at most five blocks and at most 15 P1
faces. No cleanliness assumption and no exclusion of P0 is needed.
This is not a discharging theorem or a solution of the conjecture.

## Actual contacts, before quotienting

Let R have a vertex for each actual P1 face and only the edges
joining faces of different blocks (colors). A two-edge path in
R on three distinct colors must close as an actual face triangle:
otherwise the distinct-mark induced P3 lemma applies. No four
distinct colors give a clique. Since every interblock contact
uses an ordinary/ordinary edge, a face has R-degree at most 3.

Every component of R on at least three colors is complete
tripartite, either K3 or K_{2,1,1}. To see it contains a triangle,
start with any edge and explore its two-color component. A first
edge to a third color, at a vertex with a second-color neighbor,
closes a triangle. Starting from a complete tripartite subgraph
with all parts nonempty, let a new vertex be adjacent to some
vertex of it. If the new color is a fourth color, closure forces
adjacency to representatives of all three parts, impossible.
Otherwise its color is one of the three, and closure forces all
edges from the new vertex to the other two parts: start with its
in-subgraph neighbor, then use any representative of the third
part to reach all vertices of the neighbor's part. Grow across
the connected component. Each part has size at most 2 and at
most one part can have size 2, since the two other sizes sum
to at most the R-degree bound 3. Components on two colors
are not asserted to be complete.

## Four actual representatives force the four-single block

Use the boundary slot description of the preceding envelope.
A size-one block has three eligible slots. Size two has a
line of five eligible slots, in order two singles on the
first face, one ordinary double, two singles on the second
face. Its marked double cannot serve a foreign P1. Size three
has six eligible cyclic slots, alternating three singles with
three doubles. A slot is occupied if its exterior face is a
foreign P1. Consecutive occupied slots belong to the same
R-component: the two outer P1s have a common constituent P1
at their transition. At a double, the same outer face belongs
to the R-component of both incident constituents. Thus all
the occupied slots in a maximal run belong to a single
R-component, which has at most two foreign colors.

Suppose a block has two distinct R-components each with two
foreign colors. Each requires at least two occupied slots.
For size two the two runs must both have length two, separated
by the middle blank (the ordinary double), so all four singles
are occupied and each run meets only one central constituent.
Size three would require two runs, each of length two, and
two separating blanks. (There is no room for any further
occupied slot.) Each run uses a double, hence two central
constituents; two distinct R-components cannot share a central
constituent. This is impossible with only three constituents.

In particular a degree-four Q block satisfies that hypothesis.
For size two, four colors need at least two occupied runs;
only a 2+1 blank+2 pattern can cover four colors, as each
run uses at most two and any three runs in a line of length
five can only be singleton runs. For size three, three runs
would require three intervening blanks and again have only
three singleton occupied slots. Thus the four colors require
two runs, each using two different foreign colors, in two
different R-components (one component never has four foreign
colors). The analysis above applies. It follows that a
degree-four Q block has exactly two P1 faces and four occupied
single slots, one contact to each of its neighbors. Its
neighborhood splits into two paired triangle pieces of R,
with exactly one actual contact on each Q edge incident to it.

## Two quotients eliminated outright

For 2K1 join (K3 + K1), every edge meets a degree-four vertex
and therefore is in exactly one R triangle piece at the level
of Q triangles (even if that piece had two faces of the
degree-two color). The eleven quotient edges cannot be
partitioned into triples. Equivalently, one degree-four
join pole sees the isolated neighbor and cannot pair it.

For (K2 + K1) join (K2 + K1), write A,B,C on one side with
edge AB, and D,E,F on the other side with edge DE. At A,
pair F with B (the only option), forcing ADE as the second
triangle. At D, pair C with E (the only option), forcing DAB
as its second triangle. The unique actual contact AD cannot
lie in both pieces ADE and ADB, because an R-component
cannot have four colors.

## Exact topology of the other two quotients

For 2K1 join 2K2, let U,V be the two degree-four poles
and let AB,CD be the two edges. The poles force four distinct
R-components with color triples UAB, UCD, VAB, VCD. Each of
the other four blocks is therefore incident to two
R-components with two foreign colors each. The four-single
lemma applies to all six blocks. For K_{2,2,2}, all six blocks
already satisfy it, and the twelve quotient edges are
partitioned into four triples by the R-components. In both
cases each block contributes one constituent P1 to each of
two different R-components. Thus every R-component is exactly
three faces.

Each three-face piece is a disk. Two actual contacts at a
constituent are consecutive single edges of that pentagon,
so all three faces meet at the shared ordinary tip of those
two edges; their pairwise shared edges are precisely three
spokes from that tip. Cubicity and polyhedrality rule out
any other intersections of these three faces. The disk has
a 9-edge rim with three 3-edge segments separated by spoke
feet. In each segment the middle edge is the marked edge
shared with the other P1 of the same block; indeed the
other two edges are one free marked edge and the ordinary
edge at the blank double. Either endpoint of the middle
edge can carry the mark.

The union of twelve P1 faces glues four such disks in six
contact edges, preserving the marked endpoint on every
contact. Contact edges are pairwise vertex-disjoint within
each disk. There are no other identifications: if faces in
different disks meet even at a vertex, they share an edge
by cubicity. A foreign edge would put them in the same
R-component; a same-block edge is one of the six marked
contacts by polyhedrality. The ribbon graph H of disks and
contacts for 2K1 join 2K2 is a four-cycle with two opposite
edges doubled (U,V are the single edges, AB and CD give the
doubles). For K_{2,2,2}, two R-triples cannot share two colors
because each Q edge is exactly one contact. Thus H is
simple and cubic on four vertices, hence K4.

The glued union is a connected subsurface of the projective
plane with Euler characteristic 4-6=-2. Consequently it
has at least three boundary components: capping boundaries
would give either a sphere or a projective plane, since a
connected subsurface has orientable genus zero or at most
one crosscap. The exterior of the union need not be assumed
to be disks in the cycle test.

## Exact certificate

For each H, enumerate all 2^12 choices of the marked
endpoints at the twelve disk contact incidences. At a
trivalent disk an arbitrary incident edge order suffices:
all other orders differ by rotation or reflection, and
the marked endpoints are enumerated independently. Edge
gluing is fixed by the marked endpoints. Every resulting
graph has 28 vertices, 42 edges, six marks, and 24 boundary
edges. Explicitly trace the simple boundary components;
reject topologies with fewer than three, and test the
remaining boundaries. Then exhaust simple cycles of the
resulting patch (including spokes), using the least
vertex and one direction to avoid repetition.

A core cycle of length n through k of these first marks
lifts every original length n+k through n+2k, independently
choosing either route inside the corresponding disjoint
triangles. For the doubled ribbon there are 3328 genus
rejects, 708 boundary-cycle rejects, and 60 interior-cycle
rejects. For K4 there are 3584, 466, and 46 respectively.
Every interior reject has an explicit C32 lift from the
enumerated core cycle. Thus no six-block quotient survives.

Replay: python3 check.py.
