# A finite reduction for toroidal three-port arms

A three-port arm is finite, simple, bipartite, with exactly three
degree-two vertices on the same bipartition side and all other
vertices cubic. Its cap adds a new vertex z adjacent to the ports.
An embedding of a cap is on the orientable torus unless stated
otherwise. The result below reduces the toroidal arm obstruction
to a finite residual family; it does not finish the residual.

**Theorem.** If there exists an arm with a torus-embeddable cap and
no C4, C8 or C16, there exists one of cap order at most 1,794.
More precisely, take any minimum such arm, with cap H and hub z.
Either H-z contains C4, C8 or C16, or in every cellular torus
embedding of H with a facial square, every vertex is within
graph distance seven of a vertex incident to a nonhexagonal face.
The minimum cap is cyclically 4-edge-connected in the strong sense
that every cut of at most three edges has a singleton shore.
No edgewidth assumption is used.

## 1. The minimum reduction preserves embeddability

Use the separate induced small-cut reduction: on taking any
nontrivial shore S of a small cut away from z, either its two
opposite deficits form a two-pole or its three same-side deficits
give an arm directly or after peeling a leaf; neighboring opposite
two-pole terminals are deleted in pairs until deleting one
nonadjacent terminal produces an arm. A degree balance argument
gives no bridge in a connected cubic bipartite cap. Hence for a
cut of at most three edges both shores are connected.

The *complement* of the retained shore stays connected during
these deletions. When deleting a deficient vertex, it has an edge
in the initial cap to the current complement because its degree
in the original cap is three. This also applies to each of two
adjacent terminals deleted together. A discarded component of the
current induced graph attaches to the complement because the
original cap is connected and there are no edges between distinct
components of the current graph. Thus for the final extracted arm
F, contracting its connected complement in the original cap to one
new hub, and deleting complement loops, gives exactly the cap of
F. The three crossing edges have distinct endpoints in F. It is
a minor of H, hence torus-embeddable. F is induced in the original
arm, so the forbidden cycles are not introduced. This proves the
small-cut property for a minimum torus-embeddable counterexample.
Disconnected original arms can be reduced to the component with
all three ports by the balance identity; its cap is a component of
the original cap.

A planar arm contains C4: after keeping its connected arm
component, its edge count is 3(n-1)/2, exceeding the planar
girth-six upper bound 3(n-2)/2 for minimum degree at least two.
Thus the minimum cap is not planar. A connected embedded graph
has a cellular embedding on the surface made by filling the
boundary circles of a small regular neighborhood of the graph.
That orientable surface has genus at most that of the embedding.
For the nonplanar torus-embeddable cap its genus is one, yielding
a cellular torus embedding.

## 2. Restricting face defects

Every C4 in a minimum avoiding cap must use z. There are at most
two such squares by the localized-square calculation in the
induced small-cut packet: if all three pairs of neighbors of z
share an additional neighbor (one per pair), they either all share
one or form the three distinct second neighbors of a C6. Adding z
gives a nontrivial three-edge-cut shore in either case, because a
single-vertex complement would make C4 in H-z. In particular there
are at most two facial squares. A square cannot bound two faces:
at a degree-three vertex the two square edges have only one empty
wedge between them, with the third edge in the other wedge.

In an orientable cellular cubic embedding, facial boundary walks
are cyclically nonbacktracking because they follow the vertex
rotations. Bipartiteness and simplicity give all face lengths
at least four, and a facial walk of length four is a simple C4.
Euler gives f=m-n=n/2, so the average face length is six.
If there are no facial squares, all faces are hexagons. Gluing
unit regular hexagons gives a flat torus. Its deck maps are
translations of the honeycomb and shifts act transitively on
each bipartition color, as in the separate hexagonal-torus packet.
A C4 in this graph would translate off z since each color has
more than two vertices. Hence that branch has girth at least six
and the separate hexagonal-torus theorem supplies C8 or C16 off z.

Assume therefore one or two facial squares. The nonhexagonal
lists are exactly (4,8), (4,4,8,8), or (4,4,10). Indeed all
lengths are even, and the total excess of the long faces
over six equals twice the number of squares. Let S be the set of
vertices incident to any nonhexagonal face. There are at most
24 such vertices, counting facial vertex occurrences. It
contains z because there is a facial square and it contains z.

The (4,4,8,8) pattern already forces an off-hub C8. A facial
occurrence at z uses one of the three root corners, and each
corner is assigned to one face traversal in the cellular
rotation system. The two distinct facial squares use two
different root corners, leaving only one for the two distinct
octagonal faces. At least one octagonal boundary walk avoids
z. It is simple: a repeated vertex would split it into two
positive closed subwalks nonbacktracking in their interiors,
each of which contains a simple cycle. To see the latter,
choose its shortest positive repeated-vertex interval; length
two would be an immediate reversal at its middle vertex.
The cycles all avoid z, hence neither can have length below
six. Their two lengths cannot sum to at most eight. Thus the
off-hub octagonal boundary is a C8.

## 3. Bounding a short contractible disk

Give every face its unit-side regular Euclidean polygon metric,
glued isometrically along edges. This yields a torus with a
piecewise Euclidean metric. At a vertex each square corner can
contribute at most pi/6 to the positive cone defect relative to
the hexagonal 120-degree baseline; octagonal and decagonal corner
increments are nonpositive for the defect. Since there are at
most eight square corners, total positive curvature is at most
4*pi/3. All cone points are in S.

Let a contractible simple graph cycle of length b<=8 bound its
disk D on the torus. This disk is a union of face cells, even
when some face attaching maps elsewhere repeat vertices or edges:
each open face is disjoint from the cycle and lies on one side.
Counting face side incidences with multiplicity, if D has f faces
and Delta=sum_D(length-6), its number I of interior vertices
satisfies

    I = 2*f + 1 + Delta/2 - b/2.

Indeed 2E=b+6f+Delta and Euler gives V=E-f+1. The global sum of
positive face excess is at most four, so Delta <= 4 - 2*q, with
q the number of square faces in D.

Use the Alexandrov cone-disk inequality L^2 >= 2(2*pi-kappa+) A
in the Euclidean case, as stated in [Izmestiev, arXiv:1409.7681,
Section 1.3, equation (3)](https://arxiv.org/pdf/1409.7681).
Here L=b and kappa+<=4*pi/3; the disk with its induced face
metric has a piecewise geodesic boundary and interior cone points
only at graph vertices. Consequently A <= 3b^2/(4*pi).
For b=4 this is less than 4 and for b=6 it is less than 9.
For b=8 it is less than 15.3.

Only at most two squares have area one. A unit regular hexagon
has area 3*sqrt(3)/2>2.55; a unit regular octagon area
2+2*sqrt(2)>4.8; a unit regular decagon area
(5/2)*sqrt(5+2*sqrt(5))>7.5.
For b=4 there are at most two faces; for b=6 at most four.
The Euler formula with Delta<=4 gives I<=5 and I<=8,
respectively. For b=8 there are at most seven faces.
If f=7, the area bound forces two squares and five hexagons,
giving Delta=-4 and I=9. If f=6, at least one square is
necessary; with one square no long face fits, and with two
squares at most one octagon and no decagon fits. So Delta<=-2
and I<=8. If f<=5, Delta<=4 gives I<=9 again.
Thus every such disk has at most 9 interior vertices.

Every interior vertex of this disk has graph distance at most
three from its boundary. If a vertex had distance at least
four, its graph ball of radius three would be contained entirely
in the disk interior: a graph path cannot cross the embedded
boundary cycle without meeting one of its vertices. Each ball
of radius i=1,2,3 then has an edge cut of at least four edges
because both shores have at least two vertices (the complement
contains the boundary cycle). In a bipartite graph edges of the
BFS layering join only adjacent levels. For i=2,3 the degree sum
of the i-th level is the sum of the two successive ball-cut sizes,
hence at least eight, requiring at least three vertices at that
level. The first level has exactly three distinct neighbors.
Thus the radius-three ball has at least 1+3+3+3=10 interior
vertices, a contradiction.

## 4. Four hexagons away from the defects

Suppose a vertex x has distance greater than seven from S.
Use honeycomb coordinates A(i,j) adjacent to B(i,j), B(i-1,j),
B(i,j-1). A base hexagon, in cyclic order, is

    A(0,0), B(0,0), A(1,0), B(1,-1), A(1,-1), B(0,-1).

Take the four translates (0,0), (-2,0), (-2,1), (-1,0).
The last three occupy the three wedges at A(-1,0);
the first shares exactly one outside edge and otherwise no
vertices with their union beyond the endpoints of that edge.
This is a polygonal disk with four shared edges and
simple boundary length sixteen. The patch contains the
distinguished vertex B(-1,0), adjacent to A(-1,0). Every
vertex of the patch is at graph distance at most four within
the patch from B(-1,0), verified by the finite coordinate check.

Map this patch to H's embedding, sending B(-1,0) to x.
Choose any neighbor as the image of A(-1,0), match orientation,
place the three incident hexagons around it using the cubic
rotation, and use the face across the prescribed outside edge
for the fourth. The center is outside S, so each of its
three faces really is a hexagon. The three root faces align on
their shared edges because the edge rotations fix the position
of each common corner. The endpoints of the chosen outside
edge are already within distance four of x, so its fourth
face is also a hexagon. Its gluing imposes only its edge and
two endpoints. Repetitions of faces or vertices in the image
are not yet ruled out. Every mapped vertex is within distance
four of x, so none is in S. Such a face is simple in this neighborhood:
a cyclically nonbacktracking length-six walk with repetitions
in a simple bipartite graph must include a shorter simple
cycle, which would be a square away from z. Equivalently split
at a repeated vertex; a closed walk of length two would force
an immediate reversal at its middle vertex, so both proper
portions need length at least four. Face metrics and the cyclic
rotation make the patch map locally isometric wherever a
sector of the patch is defined. Along its boundary one can
use ordinary flat charts of H across those sectors, since
no image vertex is a cone point.

If the boundary map identifies distinct patch vertices, the
shorter boundary arc between them projects to a closed walk of
length at most eight. Split the walk at repeated vertices into
conjugates of simple cycles, discarding immediate reversals.
If all those simple cycles are contractible on the torus, their
bounding disks are disjoint from S: every cycle vertex has
distance greater than three from S, and each disk interior
vertex has distance at most three from the cycle by Section 3.
Therefore the walk is nullhomotopic already in the torus with
S removed, whose Euclidean charts form a flat structure.
Flat Euclidean development along a nullhomotopic loop has
trivial holonomy, by continuation through the flat charts.
But development along the image of the chosen boundary arc is
its literal planar patch arc, since successive oriented face
sectors align under the map. Its endpoints are distinct planar
points. This contradicts trivial holonomy of the projected loop.

Therefore any identification supplies a simple essential cycle
of length at most eight in the image (essential means
noncontractible on the torus). It lies within four of x, so
avoids z. If length four or eight we already have a wanted
cycle. Otherwise it is an essential C6, to which Section 5
applies. If there is no boundary identification, the image is
already a simple C16 avoiding z.

## 5. Turn parity reroutes an essential C6 to C8

Let C be the essential C6 obtained above. All vertices of every
incident wedge hexagon are within three of C, hence within
seven of x, and are outside S. There is no C4 in this region
because every square in H uses z. Each wedge face is a simple
hexagon as in Section 4. Fix an orientation of C. At each of
its vertices, the two cycle edges enclose one empty wedge
without the vertex's third edge, on either the left or the
right of the oriented cycle.

At a wedge u-v-w let its other face arc be u-a-b-c-w and the
other arc of C be u-r-s-t-w. The only possible additional
intersections are a=r or c=t. In fact parity forces a,c to
match r,t and b to match s. The equalities a=t or c=r create
a square using a chord and three consecutive cycle edges.
If b=s, absence of squares forces a=r and c=t by comparing
the two length-two paths at each end, and then C is the
boundary of its face, contrary to essentialness. Finally,
if both a=r and c=t but b differs from s, then r-b-t-s is a
square. Thus the wedge face either has no additional
intersection, or it extends the wedge by exactly one edge
of C at exactly one end.

An extension at an end is equivalent to the adjacent cycle
vertex having its wedge on the same side: at the common
directed edge, the face on that side is unique, and a
wedge continuing along the next cycle edge is exactly the
empty wedge there. Therefore if every wedge extends, every
vertex has exactly one neighboring wedge of the same side.
Every constant-sign run on the cyclic sequence must then
have exactly two vertices, giving three runs. But the number
of cyclic runs of two alternating signs is even when both
signs occur. The constant sequence also fails the condition.
This contradiction provides a wedge with no extension.
Replace its two edges in C by the four-edge other face arc.
No vertices are repeated, so this is a C8 outside z.

## 6. The finite residual

If no desired cycle exists, Sections 4 and 5 force every
vertex within seven of S. A set U with t crossing edges in a cubic
graph has at most |U|+127*t vertices within distance seven:
the first exterior layer has at most t vertices, and each later
layer at most twice as many. A single facial vertex set is
connected and contains a cycle, because its closed boundary walk
is cyclically nonbacktracking. Its induced edges therefore number
at least its vertices, so its cut size is at most its vertex
count. Its radius-seven enlargement has size at most 128 times
its face length.

If there are two facial squares, they share z and one neighbor of z
and the edge between them: distinct pairs among the three ports
must share one port. Their opposite vertices must be distinct,
since a common opposite vertex would give a third square. Thus
their union has six vertices and at least seven edges. Its cut
has size at most 4 and its radius-seven enlargement has at most
6+127*4=514 vertices. Bound the contribution of each remaining
nonhexagonal face by 128 times its length. The (4,4,8,8) family was already excluded by the corner count
in Section 2. The two residual nonhexagonal families give
respective upper bounds

    (4,8):       128*(4+8) = 1536;
    (4,4,10):    514 + 128*10 = 1794.

This proves the cap-order bound of 1,794 (arm order at most
1,793). The proof is only a finite reduction, not an exhaustive
check of any order up to that bound and not a Lean formalization.
It uses the previously filed hexagonal-torus result for the
zero-facial-square branch and the elementary induced small-cut
reduction. No historical priority claim is made.
