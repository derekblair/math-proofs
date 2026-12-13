# Companion: wide hexagonal torus caps have a 16-cycle off the hub

Let H be a connected, finite, simple cubic bipartite graph with a
cellular embedding on the orientable torus, girth at least six, and
edgewidth greater than eight (every noncontractible simple cycle in
this embedding has length at least nine). Then for every vertex z,
H-z contains a simple 16-cycle. In particular the result applies to
arms whose cap has these properties. No priority claim is made.

A facial boundary walk takes the next edge in the rotation at every
vertex, so in this cubic graph it is cyclically nonbacktracking.
It therefore contains a simple cycle, and has length at least six.
Euler gives f=m-n=n/2, so the sum 2m=3n of the boundary lengths is
exactly 6f. Every face therefore has length six and its boundary is
a simple cycle (a proper repeated-vertex subwalk would contain a
shorter simple cycle).

Glue unit regular Euclidean hexagons along these faces. At a vertex
there are three angles of 120 degrees, so this is a compact locally
Euclidean surface with no cone singularities. Its complete simply
connected flat universal cover is the Euclidean plane. The lifted
faces form the regular honeycomb: a regular hexagon across any edge
of an already placed face has a uniquely determined position.
Every deck isometry preserves orientation, and a nonidentity deck
isometry has no fixed point. An orientation-preserving plane
isometry that is not a translation has a fixed point. Hence the
deck transformations are translations.

Use honeycomb labels A(i,j), B(i,j) for integer i,j, with A(i,j)
adjacent to B(i,j), B(i-1,j), B(i,j-1). A base hexagon in cyclic
order is
A(0,0), B(0,0), A(1,0), B(1,-1), A(1,-1), B(0,-1).
Take its four translates by (0,0), (-1,0), (-1,1), (-2,0).
Each of the first three shares one edge with each of the other
two; the fourth shares exactly one edge with the union of the
first three. Removing the four shared edges yields a single
simple boundary cycle of length 4*6-2*4=16. The accompanying
coordinate checker also verifies directly that its boundary graph
is connected and has sixteen degree-two vertices.

If two distinct lifted vertices on this 16-cycle projected to the
same vertex, the shorter boundary arc (at most eight edges) between
them would project to a closed walk whose lift does not close. It
would be noncontractible. Any noncontractible closed walk contains
a noncontractible simple cycle of no greater length: split at
repeated vertices, discard immediate reversals, and note that
concatenating contractible loops cannot produce a noncontractible
one. This contradicts the edgewidth assumption. Thus the boundary
projects to a simple C16. The honeycomb ball of radius 3 has
1+3+6+9=19 vertices; two lifts in it project to the same vertex
only if some noncontractible closed walk has length at most six,
by traversing the lifted path through the ball center. Hence the
cap has at least 19 vertices; since it is cubic bipartite, each
color has at least ten.

The lattice shifts (i,j) -> (i+r,j+s) commute with the deck
translations, so descend to automorphisms transitive on each
color in the quotient graph. The projected cycle uses exactly
eight vertices of the color of z. Move a vertex of z's color
outside that cycle to z by such an automorphism. Its translate
of the cycle is another simple C16 and avoids z.

This is a geometric statement about an unbounded restricted family.
It does not cover torus caps with short noncontractible cycles or a
hub-containing square, or general nonplanar arms.
