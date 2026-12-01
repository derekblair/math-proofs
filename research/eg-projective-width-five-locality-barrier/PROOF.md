# A power-free neighborhood of arbitrary radius at edge-width five

**Barrier.** For every fixed nonnegative integer r there is a
finite simple cubic graph, polyhedrally and cellularly embedded
in the real projective plane with face-width at least three and
edge-width exactly five, and a unique shortest essential C5 in it,
such that its induced graph-distance-r neighborhood contains
**no** power-of-two cycle. The completed graph does contain a
4-cycle deeper in its planar fill. This is not a counterexample
to Erdős–Gyárfás. It shows that fixed-radius inspection around
the unique shortest essential cycle, even at width five, cannot
by itself force a power cycle. It does not contradict Culus:
his witness localization is under overall target avoidance;
the completions here explicitly have a distant target.

The case of two collars yields arbitrarily large second-collar
face lengths and **realizable** local motifs with no power in
the full two-collar subgraph, extending the arithmetic barrier
from the width-five packets
`d54a365d28a7b90c5483902a8c6a1f328a5329ec257f09b7f28e5e65e0329651`
and `4a2d70e3d163a9ffe9978c3790a504d8cc1e21442b10c958a1ef311c3e6b6a84`.
No Lean claim or resolution of arbitrary width five.

## Base cap and induction of large inner rings

Start with the explicit Petersen embedding in RP2: write its
five outer seam vertices as p_i, its inner cycle vertices u_i
(indices mod 5), give the p cycle star-order edges i↔i+2,
and use the five rungs p_i–u_i. Its five seam faces have
cycles (p_i,p_(i+3),p_(i+1),u_(i+1),u_i) and its remaining
face is the inner u cycle. Subdivide every inner ring
edge u_i–u_(i+1) once at w_i. The five seam faces now have
length six, and the inner decagon bounds a disc. The
selected cap K_1 consists of this 15-vertex graph. Each
w_i has degree2 and is an open inward port, and all other
vertices are cubic. The exact weighted Petersen check
excludes power cycles in K_1 (inner edge lengths all2).

Inside the remaining disc, suppose the cap K_j has a simple
boundary ring R_j and m_j open inward ports, in their cyclic
order. Start with m_1=5. Put an additional inner ring R_(j+1)
with one outward corner per old port and match these cyclically
by unit spokes, drawn without intersections. Uniformly subdivide
every arc between consecutive new corners to a length L_j
which is a power of two at least32 and strictly larger than
|E(K_j)|+m_j. The new arc-intermediate vertices are exactly
the next open inward ports. Their total is
m_(j+1)=m_j(L_j−1), always an odd multiple of five.

Every new simple cycle of the selected subgraph either uses
a new arc or is contained in the old cap: without the arcs,
the added corners are only leaves. A cycle using any new arc
must traverse it whole because the open intermediate
vertices have degree2 in the selected cap. Its length is
j'·L_j+k with j'≥1 and 0≤k<L_j. If k>0 this is strictly
between consecutive multiples of L_j and cannot be a power
of two. If k=0 it is the whole new ring of length m_j L_j,
also nonpower since m_j is an odd multiple of five. Thus every
selected cap remains power-free at every depth.

For two collars taking L_1=32 or64 suffices, and the second
collar consists of five faces of size L_1+4. In this specific
case the 20-vertex weighted model has 294 linear forms:
all old-cap-only cycles are nonpowers, the sole pure weighted
cycle uses all five arcs, and every other positive constant
term associated with a weighted cycle is <32.

## Cubic completion and polyhedrality

Choose a number s≥max(2,r) of rings and fill the final disc
by a plane cubic comb tree whose leaves are exactly the
m_s open ports, in their current cyclic order. Each internal
tree vertex has degree3. The tree can be embedded by placing
all successive teeth on one side of its internal path, with
two leaves at each path endpoint. No extra edge between
two cap vertices is introduced. This completes a simple
cubic map. Its inner end is the Halin graph of that tree and
its leaf cycle, with an outward corner inserted in each
leaf-cycle edge that crosses from one weighted segment to
the next. Its exterior end is the Petersen graph with five
subdivided inner edges. All ring-to-ring spokes are matched
with distinct endpoints.

For completeness the underlying Halin graph is 3-connected:
after deleting at most one leaf and at most two vertices
total, the remaining leaf cycle is connected. Any component
of the remaining tree with no surviving leaf consists of
degree-three old internal vertices and would need at least
three distinct removed tree neighbors (the tree degree sum
gives |component|+2 outgoing edges, and no removed vertex
can meet a tree component twice). This is impossible. If
two leaves are deleted, the remaining tree is connected.
The Petersen end is also 3-connected. In either 3-connected
end graph, deleting up to two vertices or edges in total
leaves the surviving old vertices connected (delete zero,
one or two old vertices; use 3-edge connectivity or the
2-connected remaining graph for the mixed case). A deletion
of a subdivision vertex acts as deleting its old edge.
Any isolated surviving subdivision vertex would have both
old endpoints removed and is still matched to the next
unaffected ring. There can be at most one such vertex at
an end, because the old graph was simple and the total
deletion budget is two.

For a middle ring, at most one deletion leaves its surviving
vertices connected. At each interface there were at least
five disjoint spokes, so the intact ring/end components
remain linked. The only remaining case places both deletions
in the same middle ring. Its components each have a surviving
spoke to an adjacent intact layer. The ring originally has at
least ten edges between an outward corner and an inward
intermediate vertex (two per outward corner), and the two
deletions remove at most four such edges. A surviving such
edge lies in a component linked to both sides, so all ring
components and both sides rejoin. This proves full
3-connectivity, including two-layer examples with no
intermediate ring.

The map is cellular in RP2: insert the annuli and terminal
planar tree-filled disc in the old boundary disc of K_1.
All faces have simple boundaries. The original five
Petersen seam faces have precise single-edge contacts: when
their indices are consecutive they share the common p_i–u_i
rung, when nonconsecutive they share one seam edge, as read
directly from their displayed boundaries.
Successive faces in an annulus share their single spoke;
other faces of that annulus are disjoint. A face of the
next annulus meets the shared ring in the short arc between
consecutive intermediate ports. Such an arc is either one
edge wholly in one old segment, or two edges across its sole
corner, one from each of two old segments. So its contact
with any face of the preceding annulus is at most one edge
or vertex. Nonneighboring annuli are disjoint. The same
argument applies at the first hex collar. Each terminal
Halin face meeting its outer ring uses only one leaf-ring
edge and the tree path between its endpoints (which contains
no other leaves). If the ring edge was subdivided at an
outward corner its halves meet two different exterior
annulus faces; otherwise it meets just one. Internal Halin
face intersections are polyhedral by its plane
3-connectivity and cubicity and are not altered except
at the former exterior face. Thus the entire map is
polyhedral and has face-width at least three (cubic
criterion cited in the width-five packet).

The original C5 is essential. Its complement is connected:
G−C is connected by the rings and inward completion,
and the closure of each face minus C meets this connected
side in a nonempty connected region. (For the seam faces
one deletes just the seam boundary arc.) A simple
contractible cycle would separate the projective plane.
The collar noose bound fw≤ceil(ew/2) then rules out essential
cycles of length3 or4, so this C5 is indeed shortest.
In fact it is the unique shortest essential cycle. In the
lifted disc the signed active ports occur in the inner
ring order; this follows from the five displayed seam
faces (or from the width-five signed classification).
An off-seam path in one lift disc between distinct active
ports has its end stubs at distinct u corners. At signed
separation one it has length at least 4, as there is no
u–u edge. At signed separation two it has length at least6:
there is no common w neighbor, no w–w edge, and no outside
neighbor of a w adjacent to any u. Both lower bounds are
strictly bigger than the respective seam distances 2 and4.
Any essential length-five cycle meets C, since the
complement of C is a disc. Lift it from a meeting point
to its antipode. Each excursion into a disc joins two
distinct active ports and can be shortcut by a strictly
shorter seam arc (one port per antipodal pair in each
disc as before). Then an excursion would yield an
antipodal path of length <5, a contradiction. Thus a
shortest essential cycle uses only C and equals it.

## The graph-distance obstruction and exact control

From the original seam to the final ring requires at least
one edge to the first ring and one spoke between every
successive pair. An internal tree vertex is therefore at
distance at least s+1 from C. Because the selected cap is
induced on its own vertices, the entire induced radius-r
ball lies in the power-free cap for r≤s. The whole graph
does contain a 4-cycle: in the comb choose the second
and third consecutive leaves at one end, their two distinct
adjacent parent vertices, and their unsubdivided leaf-ring
edge. This lies in the terminal fill.

The standalone checking script gives an 18-vertex one-collar
control (fill the five w vertices immediately with their
five-leaf comb, keeping every u between midpoints on the ring)
and actual two-collar cellulated graphs at L=32 and64 with
328 and648 vertices. In the one-collar control the first two
leaves share their tree parent, and their ring arc has length
two, again giving a deep 4-cycle. The script checks the radius-one
induced ball on ten vertices and the radius-two balls on fifteen
vertices in the two larger examples directly for power avoidance.
It independently
checks simple cubic incidence, connected vertex links,
pairwise polyhedral face intersections, Euler characteristic
one, and 3-connectivity. It solves the face parity equations
over F2 with C odd, then checks the minimum lifted odd return
length is five and exhausts the odd 5-cycles (only C). It also exhausts the two-collar weighted
linear forms, independently verifying the stated control.
The infinite family and arbitrary graph radius use the
explicit inductive construction above.
