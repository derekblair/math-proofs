# Arbitrary partial triangle truncations of projective 5–8 cubic maps

Let G be a finite simple connected cubic graph, polyhedrally and
cellularly embedded in the real projective plane. Assume every face
of G has length 5, 6, 7, or 8. Mark any subset of the vertices.
At each mark replace its vertex by a triangle and attach its three
original incident edges at the three distinct new vertices.

**Theorem.** The resulting graph contains a simple cycle of length
8, 16, or 32. There is no constraint on which vertices are marked,
on any adjacency between any two facial sizes (including facial
octagon triangles), on width, or on order. This remains a restricted
class; the unrestricted Erdős–Gyárfás conjecture is not asserted.

## Reduction and dependencies

An original simple cycle of length d meeting m marks gives cycles
of every length from d+m to d+2m: choose independently one or two
triangle edges to connect the two used attachment vertices at each
mark. These choices are inside pairwise disjoint replacement
triangles, so the resulting cycles are simple.

Assume no such target length occurs. Write P,H,B,O for face lengths
5,6,7,8 and a subscript for the mark count. The pinned unrestricted
palette reductions leave P0,P1,H0,H4,B0,B3,B4,O1,O2,O3.
For nonoctagonal faces call P0,P1,H0,B0 low and H4,B3,B4 high.
Let J denote the induced geometric dual subgraph on octagons
that have at least one low nonoctagonal neighbor. They are all
O1/O2, since O3 cannot meet low. In the complement of J, all
octagons and high nonoctagons are regarded as high. No low
face can meet a high complement face, by the pair table
or the definition of J.

The following pinned theorem already finishes whenever no
actual primal corner contains three octagons **from J**:
`Peter-EG-RP2-Facial-Octagon-High-Localization.tar.gz`,
SHA256 `a9a069ca0f25a4c5fe126d17a46764d254f2fc8b738e243b53ea97a385dc038e`.
It uses the checked full no-facial-octagon-transition proof
with complement-high octagons treated as high:
`Peter-EG-RP2-No-Facial-Octagon-Transitions-Closed.tar.gz`,
SHA256 `6ef02f475fa0aac70f2e232b999392b63669fa6cc2117bb1b447639851f6e092`.
Those packets pin the pair table, full 5/6/7 marked theorem,
and the separate exact local star, path, and ear checks.
Here we eliminate only actual facial triangles of J. The
old transition proof is used after that elimination, not
as a premise at any earlier step.

## Three local adjacency checks

Among J types, O1–O1 is forbidden, O1–O2 contacts are
ordinary (no marked endpoint), and O2–O2 contacts have
at most one marked endpoint. The geometric dual is a
simple triangulation; any two primal face closures can
meet only along their unique shared edge or not at all:
polyhedrality permits meeting at a vertex alone in
general, but two face sectors at a cubic vertex must
also share one of its three incident edges there.

**Facial triangle plus a leaf.** Three mutually adjacent
octagons from J that share a primal corner form a simple
disk by attaching them along one edge and then along
two consecutive edges at the common actual corner. If
a fourth J octagon meets just one of these, attaching
it along its sole shared edge still gives a simple disk.
Its boundary length is 4·8−2·4=24, including no extra
contacts by cubicity and polyhedrality. Its boundary
has at least four marks. To verify this, if the triple
corner is unmarked, every marked vertex is shared by
at most two of the chosen faces. If their incidence
sum is at least seven then at least four distinct
marks remain on the boundary. If that sum is six, only
two faces are O2 and at most the edge between them
subtracts one mark. If the triple corner is marked,
all three of its faces must be O2 (O1–O2 is ordinary),
every edge of their triple carries this one central
mark as its only marked endpoint, and the interior
mark subtracts its three incidences. The leaf is either
O1, then with no shared mark and 7−3=4 remaining, or
O2, with at most one more lost and at least 8−3−1=4
remaining. All admissible counts are at most eight;
therefore the interval meets 32.

**Four-clique.** No K4 of J can occur, even if some
of its dual triangles are actual facets. Choose an O2
as center (there can be at most one O1 in a clique).
For the case with no selected actual triple corner,
the previously checked four-face patch limit applies:
`Peter-EG-RP2-Octagon-Triangle-Structure.tar.gz`,
SHA256 `35208d9daa1c11ebbe77b75ee6b84b94867c4b092d12d921ca2f4180f4f462b2`.
Its local K4 computation needs absence of an actual
corner only among the **selected four** octagons, and
does not depend on any properties of outside faces.
The new check in `four/` takes the same four-face
regular-necklace incidences but selects at least one
triangular region walk as an actual filled vertex
and allows all other fills. With 6,336 primal patches
and 20,460,096 marks compatible with their pair table,
no survivor. The other four-face data needed below:
on a diamond (K4 minus the edge between its two
degree-two leaves) with at least one selected actual
triple, both degree-two leaves cannot be O1. Its 321
patches and 3,560,511 masks have 3,841 relaxed survivors
but no such label pair, checked from the exact mark
ledger for an O2 degree-three center. Some such center
exists whenever both leaves are O1 (indeed both centers
are then O2). We do not claim that all facial diamonds
are eliminated without additional conditions.

**Two attachments to a facial triangle.** Start with
a facial triangle abc of J. A J vertex outside it
touching the triangle must touch exactly two of its
vertices: touching one gives the facial triangle-plus-
leaf witness, touching three gives K4. If two vertices
outside exist, take just those two. Up to relabeling
they attach either to the same base edge, or to two
distinct base edges. In the former case they cannot
be mutually adjacent because that would give a K4
with the two common base vertices. In the latter case
test both possibilities of their adjacency. These are
exactly the three graphs encoded in `five/regions.py`;
the base triangle is known actual and every other
triangular fill is optional. The complete checks are:

| Attachment type | Primal patch rows | Mark masks | Survivors |
| --- | ---: | ---: | ---: |
| Same edge | 1,980 | 68,324,400 | 0 |
| Two edges, attachments nonadjacent | 5,041 | 199,676,947 | 0 |
| Two edges, attachments adjacent | 19,296 | 284,313,888 | 0 |

Thus a facial J triangle has at most one neighbor
outside its three vertices, in the graph J (not an
assumption on its full dual neighbors).

## Why the finite geometry covers the inputs

All four-/five-/six-face checks in this packet use the
same exact patch-cover construction. Let S be the entire
induced graph of the selected faces in the dual. It
is connected in all cases. After taking a regular
neighborhood of S in RP² and capping its boundary
circles, we obtain a sphere or projective plane: the
capped Euler characteristic is at least that of RP²
by additivity and the bound of number of boundary
circles on the Euler characteristic of each
complementary component. Thus with v selected vertices
and e edges there are e−v+2 or e−v+1 boundary walks.
We enumerate all cyclic non-oriented walks with their
exact doubled edge capacities, and the angle capacities
between consecutive neighbors at each vertex's cyclic
link. Where there are three or fewer neighbors these
are unique (degree two uses its consecutive pair twice,
degree one its reversal once). For degree four we try
every rotation up to reversal. Cap boundary loops may
have repeated vertices/edges and walks are enumerated
as multisets. A known actual triangle abc is one of
these walks: its disk face contains no other selected
edge. Angle and edge capacities reduce the search but
do not remove any actual S. Some retained combinations
of walks might not be geometrically realizable, which
only enlarges the cover.

For every triangle in the boundary walks that is an
actual facet of the full dual, its three shared primal
edges have a common endpoint (fill that walk). Every
other side occurrence of a selected edge has a separate
endpoint, and consecutive occurrences at a selected
face must be connected by positive-length perimeter
paths. A zero-length gap would make the three given
selected faces meet at that vertex, which is exactly
a filled triangle. A primal vertex with two selected
faces belongs to their single shared edge; a vertex
with one selected face is on its own gap; three
selected will be an actual filled corner. There are no
other identifications. Thus all actual patches arise
by choosing which triangular walks fill (any specified
actual facet is required) and distributing the positive
gap lengths at each face, summing to 8 minus its
selected shared-edge degree. Two duplicate fills on the
same three labels cannot be real: all three common
edges would have the same pair of endpoints, forbidden
in the simple primal graph. This optional-fill exclusion
in the cover is therefore necessary.

The exact solvers take all bit sets of vertices with
one or two marks per selected face and with valid
pair boundary intervals. They count a marked corner
with three incident selected faces in every such face's
mark total, and as one marked endpoint on each of
the three incident shared edges. Then they enumerate
actual simple cycles in the entire selected primal
patch and test their intervals. Paths of core length
above 32 cannot shorten to a target; the first/reversal
canonicalization only skips duplicate traversals.
Every certified witness is a genuine simple cycle in
the full core with its specified vertices marked,
regardless of actual edges or faces beyond the patch.

## A component containing a facial J triangle has at most six faces

Suppose abc is facial. If it has no J neighbors
outside, its three J vertices form a whole component.
At each, the other two J neighbors occur consecutively
in the cyclic link because the given center corner is
a real facet. The complement neighbors along the
rest of this link form a consecutive path; neighboring
ones are adjacent at actual primal corners, so their
colors cannot switch from low to high. At least one is
low by membership in J. Thus all complement neighbors
are low. An O2 all of whose outside-J neighbors are
low needs at least three J contacts: its two marks
cannot be consecutive (a double-marked edge is allowed
neither toward a low nonoctagon nor to O1/O2);
hence there are four ordinary edges. Of these at
most one meets a low nonoctagon, necessarily P0.
Indeed two P0 neighbors are nonadjacent (otherwise
give an unmarked 8), and with O2 make a length-14
induced-path disk with two marks, lifting16. There
must be an O2 in abc (O1–O1 is forbidden), but every
vertex has degree two in J. This is impossible.

Otherwise the unique outside neighbor x touches
two vertices of abc, say a,b. The remaining c has
no other J contact. Its two J neighbors consecutive at
abc imply it is uniformly low by the same argument,
so c cannot be O2 (its J degree is two). Thus c is
O1, and a,b are O2. The diamond abcx has the actual
facet abc, and its degree-two leaves in this induced
four-vertex graph are c and x. The exact diamond
ledger rules out both leaves O1, so x is O2.

Any vertex beyond abcx in its connected J component
must be attached through x; a,b,c have no other
outside neighbors by the two-attachment exclusion.
There cannot exist a vertex at J-distance two from x.
Otherwise take such a z and its predecessor y along
a shortest path from x. Then c–a–x–y–z is an induced
five-vertex path: neither y nor z can touch a,b,c;
c does not touch x; and x does not touch z. Any
induced path of length five **in vertices** with
central O2 is already impossible. To check this
last use of the prior path rule, any induced four
octagons in a path give length 26 and at least three
marks; if ≤6 it lifts32. Thus any survivor of a four
window has at most one O1 and if it has one all
shared edges are ordinary. This O1 cannot be at an
endpoint, as the remaining three O2 with their two
ordinary edges give length20 with six marks. In a
five-window, the endpoints of the two four-windows
force all types except the middle to be O2. If that
one also is O2, the consecutive three-bit edge windows
must each be 010: the three-face rule forces a mixed
edge in each pair and the four-face rule allows at
most one per triple. Overlapping triples cannot both
be 010. This proves the needed induced P5 exclusion;
its selected disk uses no triple corner regardless
of other facial triangles in J.

Hence all further faces in the component are neighbors
of x. Any two such y,z must be adjacent: otherwise
they and a are three independent J leaves at an O2
center x. The old induced-star bound (4-face length26
or its 3-face subpath with length20) gives a target.
This local bound uses only these leaves' independence,
not triangle-free adjacency outside them. At most
two further faces may remain, since x and three
such pairwise adjacent leaves would be K4. The K4
cover above treats both filled and unfilled selected
cliques. There is also a direct filled-facet witness
to its applicability here: with three or more further
neighbors, x has at least five J seats around its
eight-cycle, some consecutive. No pair formed by one
of a,b and a further neighbor can be consecutive,
since those two faces are nonadjacent. Seats a,b
cannot be consecutive either: that would make abx
a facial triangle with a further neighbor of x as
an induced leaf. Hence two of the further neighbors
are consecutive, yielding an actual facet in the
K4 on x, this pair and any third further neighbor.
Thus the complete J component is one of the following, with
abc facial and a,b,x O2, c O1 whenever there is a
helper:

* The triangle abc alone (already excluded).
* The diamond abcx.
* The diamond with one additional neighbor y of x.
* The diamond with two additional neighbors y,z of
  x joined by an edge.

In the last two cases the triangle abx cannot be
facial: taking it with a neighbor of x gives a
facial triangle-plus-leaf (no y or z can touch a or
b). The six-face checker uses this to leave that
triangle unfilled. The five-face checker may keep
it optional, a safe relaxation. In the six-face
checker y,z may be either O1 or O2 but not both
O1 since they meet; only (a,b,c,x)=(O2,O2,O1,O2)
is prescribed. These are the only extra filters on
mark types in that stage.

## Complete-component boundary color checks

We now choose all faces in the indicated connected
component of J. The union of its primal disks is a
compact surface with boundary: near a primal vertex,
one selected sector or two consecutive selected sectors
gives a half-disk corner, and three selected sectors
gives an interior point. Every boundary vertex has
exactly two boundary edges; so the boundary consists
of disjoint simple cycles of the primal graph. It is
the edge subgraph of each reconstructed patch where
one selected face is incident to the edge. At such a
boundary edge the other face lies outside J, as this
is the **whole** component.

Each boundary cycle has a constant outside color. At
a primal vertex between two boundary edges with two
selected sectors, the two outside contacts see one
and the same third face. With just one selected
sector, the two outside faces meet each other along
the remaining edge and cannot be of opposite colors.
Cases with three selected sectors are interior and
irrelevant. The check may enumerate all assignments
of low/high to those components, provided every
selected face has at least one low boundary contact,
necessary for membership in J.

The following exact necessary mark tests apply on
the low boundary:

* At an O2, every ordinary low edge must go to P0
  (there is no unselected J contact) and every mixed
  low edge to P1. No doubly marked edge and at most
  one ordinary low edge are allowed. The latter is
  the already proved two-independent-P0 witness.
* At a low boundary corner shared by two selected
  octagons on their internal shared edge, the two
  boundary edges have one common low outside face.
  If both octagons are O2, their opposite endpoints
  on the rim edges must be unmarked. At a marked
  shared-edge endpoint the outside P1 already has its
  unique mark. At an unmarked endpoint, both flank
  edges must be ordinary (P0) or both mixed (P1);
  the latter would require **two distinct marks** on
  that P1, since the opposite vertices of two
  different edges incident at a vertex are distinct
  in a simple graph. If the two internal octagons are
  O1 and O2, the shared endpoint is unmarked. The
  O2 flank may be ordinary (P0, then the O1 flank
  is also ordinary) or mixed (P1 carrying the mark
  on the O2 flank's opposite endpoint). In the
  latter case the O1 flank's distinct opposite
  endpoint must remain unmarked. These are all
  the endpoint restrictions needed. Additional
  constraints on feasibility of complete outside
  faces are not used for exclusion.

The exact colored patch covers give:

| Complete selected component | Primal patch rows | Masks passing low tests | Survivors |
| --- | ---: | ---: | ---: |
| Diamond | 321 | 13,383 | 0 |
| Diamond + single leaf | 388 | 7,104 | 0 |
| Diamond + attached triangle | 5,984 | 220,272 | 0 |

Each selected graph includes the actual abc and
every optional other fill consistent with the
stated required/forbidden triangles. The color
tests are necessary, not sufficient for existence
of an outside map; eliminating every retained
color-compatible mask is sound. This closes all
components with a facial triangle of J.

## Finish and replay

There is no actual triple of adjacent primal
octagons from J. The pinned localization theorem
now applies, and its exact prior transition/low
annulus analysis supplies the required target.
No assumptions about adjacency of octagons or
nonfacial triangles remain in the stated
projective, polyhedral, 5–8 core class.

After fresh extraction run `sha256sum -c
MANIFEST.sha256`, then `bash check.sh` and compare
its output to `REPLAY.log`. The checker recompiles
the exact C++ cycle/mark solvers, regenerates their
geometric input covers, and checks all stage totals.
The compact pin for the dependency checks is the
localization theorem above, whose own proof links
its prerequisite C++/Python stages. The geometry
is written, not Lean-certified. No priority claim
or conclusion beyond the stated class is made.
