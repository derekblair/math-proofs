# Literal cycle transversals and boundary components

Use the cubic graph terminology of the near-girth and localization
arguments: H is the union of a specified length's cycles, D is its
degree-two vertex set, and U is the set of omitted ambient edges.
Let Z be the ambient vertices outside H. Since the ambient graph
is cubic, |D|+3|Z|=2|U|. A flexible end of an edge is one at which
both possible consecutive turns appear on specified cycles.
At a degree-three vertex of H, either exactly two turns occur,
in which case every selected cycle uses the unique flexible port,
or all three turns occur and every port is flexible.

## A literal cycle transversal

Every specified cycle C either meets D or has a doubly-flexible
edge. Suppose otherwise. It uses at least one flexible end
at each vertex, and at most one per edge. Equality forces each
vertex of C to have just two turns, and orients C as a directed
cycle by pointing away from flexible ends. The incoming C-edge
at each vertex is nonflexible at that vertex. But a second turn
at any C vertex is witnessed by another specified cycle C'.
Traverse C' starting at that vertex in the flexible direction.
At each next vertex the incoming C-edge is nonflexible, so the
only allowed onward turn uses the unique flexible outgoing edge.
Thus C' must follow all of C until returning to the starting
vertex. They have the same edges and hence use the same turn
there, a contradiction. This proof does not assume the absence
of double flexibility on edges outside C.

In a cubic graph of girth g with no (2g−2)-cycle, take the
specified length to be g. Doubly-flexible edges are impossible
by the opposite-turn girth-overlap lemma. Indeed, both turn
choices at each endpoint force an opposite pair in the 2×2
table. Two girth cycles in a subcubic graph have connected
intersection whenever they intersect: all common vertices
have a common edge, and if two shared path components existed,
an adjacent pair in one and a vertex in the other would give
one cross-pair at distance strictly less than g/2. The shorter
arc of a girth cycle is geodesic, and a geodesic shorter than
g/2 is unique, since two alternatives form a cycle shorter
than g. Thus this cross-pair links the components. Opposite
turns at the ends make the common path exactly the shared
edge, giving the (2g−2)-cycle by the remaining arcs. Therefore D meets
every girth cycle. Choosing either incident H edge at each
vertex of D gives an edge set of size at most |D| hitting all
girth cycles: a girth cycle at that vertex uses both edges.

More generally, if the specified length L≥9 is odd, ambient
girth is at least L−3, and the target lengths L−1 and 2L−2 are
absent, each doubly-flexible edge of a selected cycle is met
at an endpoint by some cycle of length ≤L−3 in H. This is the
sharpened overlap/location argument in ALL-GIRTH-LOCALIZATION:
opposite continuation witnesses have a near-girth obstruction
in their union, and at girth≥L−3 the common-path structure
forces that obstruction to meet one endpoint of the shared
edge. Define S to be vertices on cycles of length ≤L−3 within H.
Then D∪S meets every L-cycle. In particular, if a family of
p vertex-disjoint L-cycles is exhibited, then

    p ≤ |D|+|S| ≤ 2|U|+|S|.

If the ambient girth equals L−3, this yields
|U|≥max(0,p−(L−3)c_(L−3)(H))/2 with c_g counting cycles
of length g. It is a conditional estimate: no lower bound on
the packing size p is asserted. At arbitrary smaller girth,
replace S by its radius-r neighborhood inside H, as in the
previous localization proof; r=(L−1)/2.

## At least two boundary vertices per girth-union component

For a finite simple cubic graph of girth g with no (2g−2)-cycle,
every nonempty component J of H contains at least two vertices of D.

To see this, again no edge has two flexible ends. Orient each
edge with exactly one flexible end away from that end, and
leave the other edges neutral. At any degree-three two-turn
vertex precisely one edge is outgoing. Every three-turn vertex
has three outgoing edges and no incoming one, and a degree-two
vertex has no outgoing edge. A directed cycle would use only
two-turn vertices, and every specified cycle through one of
those vertices would be forced to follow it until first return
by precisely the argument above. This is impossible, so the
directed subgraph is acyclic, and every directed chain can
continue to a vertex of D. Here degrees are those of H, not
those in the ambient G: an omitted G edge may join two vertices
of H without belonging to any girth cycle.

Suppose J has only one such vertex v. Then it contains no
three-turn vertex w: its three outgoing arms would follow
unique successors to v. Any two of those arms are realized
simultaneously on a selected cycle through w (the turn using
their first edges). That cycle must follow each arm outward
until it reaches v. If the two arms first merge before v,
there are two distinct incoming edges at the merging vertex.
That cycle would turn between those nonflexible incoming
edges, impossible at a two-turn vertex. Thus the arms are
pairwise disjoint until v, which cannot receive three distinct
incoming edges because its degree in J is two.

All vertices of J other than v therefore have one outgoing
edge and lead by predecessors-of-v chains to v. These directed
edges form a spanning tree T rooted at v. There are n_J−1 such
edges. Each selected cycle in J uses v and has exactly one
neutral edge, since its g−1 unforced-end contributions come
one per vertex other than v, and no edge has two. Thus a neutral
edge's unique cycle in T plus that edge is its selected girth
cycle. If a neutral edge were incident to v, every selected
cycle would contain it (v has only two incident edges). There
could then be only that single cycle, contrary to v being the
only degree-two vertex of the union. Hence v has two tree
branches, and every neutral edge joins different branches,
because its unique selected cycle passes through v.

Write a_i,b_i for the sizes of the two branches at depth i≥1
from v in T. Thus a_1=b_1=1. Each non-root vertex has one
parent and exactly two other incident J edges, each either
a tree child or a neutral edge. If l_i counts neutral edges
whose endpoint in the first branch has depth i, then
l_i=2a_i−a_(i+1). The other endpoint of such an edge has
depth g−1−i, because its unique tree cycle has length g.
Telescoping each branch's stub count gives

    Σ_i l_i 2^(−i) = 1,    Σ_i l_i 2^(−(g−1−i)) = 1.

By Cauchy–Schwarz, l=Σ_i l_i≤2^((g−1)/2). On the other
hand J has degree three except at v, so |E(J)|=(3n_J−1)/2
and l=|E(J)|−(n_J−1)=(n_J+1)/2. Therefore

    n_J ≤ 2·2^((g−1)/2)−1.   (1)

The elementary Moore tree count contradicts (1):
* If g=2r+1, grow a radius-r ball from a neighbor of v.
  With all degrees three it would have 3·2^r−2 vertices.
  The only missing branch is at v, at depth one, costing
  2^(r−1)−1 vertices. No other identifications occur, since
  two distinct root paths to the same vertex, after their
  common initial part, would form a cycle of length at most
  2r<g. Thus n_J≥(5/2)2^r−1>2·2^r−1.
* If g=2r, grow depth-(r−1) disjoint trees from the endpoints
  of the chosen edge incident to v, never traversing that
  edge in either expansion. Internal identifications yield a
  cycle of length at most 2r−2, and a meeting across the two
  sides gives one of length at most 2r−1 by adding the
  central edge. The side of v has 2^(r−1) vertices (only
  one first branch); the other side has 2^r−1. Thus
  n_J≥(3/2)2^r−1>2·2^((g−1)/2)−1.

This contradicts sole v and establishes the assertion. The
absence of D in a nonempty component was already excluded by
the literal cycle transversal. Consequently if H has c
components, then |U|≥c+(3/2)|Z|.

## Erdős–Gyárfás scope

If a globally smallest unrestricted counterexample happens
to be cubic and has girth g=2^j+1, the target 2g−2=2^(j+1)
is absent. Every edge of U is nontriangle and belongs to no
cycle of length 2^j+1. Contracting such an edge in the
unrestricted problem forces a longer elementary witness:
it lies on an original cycle of length 2^h+1 for h≥j+1.
The cycle transversal and component estimate therefore
give additional constraints on these higher-scale edges.
This contraction step does not apply to a counterexample
minimal *only among cubic graphs*, because the contraction
creates a degree-four vertex. No general girth, circumference,
or higher-witness packing bound is assumed.

Potočnik and Vidali's *Girth-regular graphs* (arXiv:1802.01881v2)
and Jajcay et al.'s *Edge-girth-regular graphs* study incidences
of shortest cycles under different regularity assumptions;
neither symmetry nor equal incidence counts is assumed here.
Targeted searches did not find this boundary or cycle-transversal
formulation in that literature. This is not a priority guarantee.

The literal fixture in TRANSVERSAL-REPLAY.py builds a cubic
graph of girth five with precisely two girth cycles sharing
a length-two path and no 8-cycle. It tests nontrivial flexible
arrows, their acyclicity, and the boundary transversal.

### A cycle-covered bridge shore

If an ambient cubic graph of girth g has a bridge and every
internal edge on one connected shore of the bridge is covered
by a girth cycle, that shore is a single H component with just
one omitted-edge endpoint. The theorem forces a cycle of length
2g−2. Consequently at girth g=2^j+1 this shore condition forces
a power-of-two cycle without any counterexample minimality
assumption. It does not cover arbitrary bridge shores.
