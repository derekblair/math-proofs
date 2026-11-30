# Six-block upper bound for remaining P1 components

In the third core, under no original 4-, 8-, 16-, 32- or 64-cycle,
consider P1 pentagons (four ordinary vertices and one first-round
mark) and their marked blocks. Let Q be the simple dual quotient
contracting all P1 faces at the same mark, as in the preceding
P1-cograph theorem. Every connected component of Q is projective
planar and P4-free. This sharpening uses no assumptions about
cleanliness, annular overlap, presence of P0, or essentiality of
nonfacial triangles. It proves at most six blocks and thus at most
18 P1 faces per induced P1 component, not discharging those
components.

## Distinct-mark representatives

Any chosen set of P1 faces with mutually distinct marks induces
a disjoint union of cliques. Indeed, if three form an induced
two-edge path, both shared edges are ordinary (a marked shared
edge would identify two of their marks). The three-face disk
boundary has core length 11 and three marks, hence lifts C16.
A graph with no induced two-edge path has each component complete
(take a shortest path between nonadjacent vertices in a purported
noncomplete component).

No such clique has size five: each P1 face has only three
ordinary/ordinary edges, while every shared edge across distinct
marks must be of that type. In fact the size-four clique is
also impossible. Every face then shares exactly its three
ordinary/ordinary edges, leaving as exposed edges just its
two edges incident to its unique mark. The union of selected
faces is a surface with boundary: in a cubic map any one or
two selected sectors at a vertex form a half-disk and three
fill the full neighborhood. Its boundary is assembled from
the four exposed two-edge pieces centered at the four
distinct marks. Hence either it is one eight-edge boundary
with four marks, giving original C16, or two four-edge
boundaries each with two marks, giving original C8. These
cycles are simple, and no shorter boundary component is
possible since each consists of whole pieces in a simple
graph. Thus a distinct-mark representative set is a union
of cliques of size at most three.

## Degree and contact restrictions

List the exterior faces around one marked block by their
boundary arc positions. At a common P1-edge tip, cubicity
forces its two exterior edges into a single double contact.
For size one the only interblock contacts use its three
ordinary/ordinary edges (a shared marked edge stays in its
block). For size two there are six boundary slots in cyclic
order (two doubles and four singles) but the marked double
cannot be an interblock P1 face: that would be another
constituent at the same mark. For size three there are
six boundary slots, three doubles alternating with three
singles. Distinct adjacent slots with distinct actual
exterior faces give adjacent faces, since they share the
common primal boundary vertex and therefore an edge.

A degree-six quotient vertex would have size-three block and
each slot would be occupied by a different neighboring P1
block. Their representative faces give a connected six-cycle
of consecutively adjacent distinct-mark faces, hence clique
six, impossible. A degree-five vertex of size two would have
the five allowable positions filled with distinct marks,
consecutive after deleting the marked double. A degree-five
vertex of size three lets us choose five different-mark slots
and delete the one extra slot of the cyclic six. In either
case, their five representative faces are connected by
consecutive edges and would form clique five, also impossible.
Thus the maximum quotient degree is at most four.

Two nonadjacent neighbor blocks of a central block cannot
both meet the same constituent P1 of that center: a donor
face from each of them together with that center P1 would
give an induced two-edge path of distinct marks. Hence
independent neighbor blocks consume disjoint nonempty sets
of constituent faces. In particular no vertex has four
independent neighbors. More strongly, a vertex of degree
at least four cannot have three independent neighbors.
Those three would require a size-three center with exactly
one constituent contacted by each. A double arc touches
two constituents, so the three neighbors occupy the three
single arcs with one contact each. A fourth neighbor now
has to occupy a double arc. Its same representative face
is adjacent to the two distinct flanking representatives
from the independent three; these flankers are nonadjacent,
giving a forbidden induced two-edge path of distinct marks.

## Component size and six-vertex envelope

A connected P4-free graph on at least two vertices has a
nontrivial join split, as proved in the preceding cograph
packet. With maximum degree four, both sides have size at
most four. A split of 4+4 contains K4,4, which cannot embed
in the projective plane: a simple bipartite subgraph there
satisfies e<=2v-2 (e.g. lift to the sphere), whereas
16>2*8-2. For a split of 3+4, the 3-side must be independent
by the degree cap. Then each 4-side vertex has those three
independent neighbors, so cannot have degree at least four.
The 4-side would therefore be independent, contrary to the
independent-neighbor restriction on any vertex of the 3-side.
Hence every component has at most six blocks.

If a six-block quotient is K3,3, every vertex sees three
independent neighbors. Each block then has three constituents
and the three interblock contacts are exactly its three
single arcs, one per constituent. No three distinct blocks
share a primal vertex because Q is triangle-free; each
pairwise contact is its unique ordinary edge. Their union
is accordingly a ribbon neighborhood of the embedded K3,3,
gluing six disks in nine disjoint arc contacts, with Euler
characteristic -3. In the projective plane it is either
orientable genus zero or nonorientable genus one, hence
has at least four boundary components. Each boundary
traverses only the two-edge gaps between a block's three
single contacts, and is all ordinary. Its length is twice
the corresponding ribbon face-walk length in K3,3. These
walks are even and nonbacktracking (there is no degree-one
vertex), so they have length at least four. Their total
length is 18 since each ribbon edge has two sides. With
at least four walks one has length four, yielding a core
C8 all ordinary and hence original C8. Thus K3,3 is excluded.

The exact six-vertex combinatorial envelope uses just
connectivity, P4-freeness, maximum degree four, local
degree-four independent-neighbor bound, and the K3,3
exclusion. The exhaustive simple graph check gives four
nonisomorphic possibilities, equivalently:
- the join of two isolated vertices with a triangle plus
  one isolated vertex;
- the join of two isolated vertices with two disjoint edges;
- the join of two copies of an edge plus one isolated vertex;
- the complete tripartite K_{2,2,2}.
This is a necessary envelope, not a claim that any is
realizable by an actual map. The finite envelope check
replays with python3 envelope.py.
