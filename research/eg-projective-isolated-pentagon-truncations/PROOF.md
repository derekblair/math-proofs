# Partial truncations of projective 5/6/7 cores with isolated pentagons

**Theorem.** Let G be finite, simple, connected and cubic,
polyhedrally and cellularly embedded in the projective plane,
with core faces of sizes 5, 6 and 7. Mark any set of vertices,
subject only to no marked vertex lying on two pentagons.
Replace each marked vertex by a triangle with three distinct
attachments for its original edges. The resulting graph has
a simple cycle of length 8, 16, or 32.

In particular if the pentagons are pairwise nonadjacent,
the marking is unrestricted. The heptagons may be adjacent
arbitrarily; no numerical bound is imposed on the size,
number of marks, number of heptagons, or edge-width. This is
a restricted family, not the unrestricted Erdős–Gyárfás
conjecture. The local shape enumeration uses exact Python,
the topology is a written proof, and no result is claimed
Lean-verified.

The mathematical reduction and pair palette are in the
[published companion proof](../eg-projective-all-no-pentagon-mark-truncations/PROOF.md)
and archive
`Peter-EG-RP2-Partial-Truncations-No-Pentagon-Marks.tar.gz`,
SHA-256
`266104671906977cb1970a2ef365a1f43b51730791cf546229c370076ef4fb51`.
It proves the full no-pentagon-mark case without any
constraint on the heptagon adjacency graph.

## Reduction to a fully marked pentagon

Suppose no target cycle occurs. A core simple cycle of length
d with m marked vertices has simple lifts of every length
from d+m to d+2m, by independently choosing one or two edges
through each replacement triangle. The companion face
palette writes (P_i,H_i,B_i) for pentagons, hexagons and
heptagons having i marks.

A P4 is impossible by its edge row: each of its permitted
contacts has exactly one marked endpoint, yet some edge of
a four-marked pentagon has two. If P1 occurs, at its marked
vertex the other two incident faces must be among P1,H3,B2
(the allowed mixed contacts). At a cubic corner the other
two faces must share the third edge. H3 and B2 cannot
contact themselves or each other. Hence at least one
other face at this mark is a pentagon. The hypothesis
precludes this. Thus it suffices to show that P5 is
impossible, a local lemma that does not assume any
restriction on incidences of marks and pentagons.

## The P5 cone

Suppose P5 occurs. All five of its core edges are
double-marked and must meet B4 (the only permitted
edge contact). These five B4 are distinct because
the dual is simple; consecutive ones are adjacent
at each P5 corner by cubicity. Label the center 0
and the five B4 vertices 1,...,5 in cyclic order.
The five triangles ((0,i,i+1)), with cyclic
indices on the ring, are known facets of the full
dual: each corresponds to a primal vertex of P5.

Consider four consecutive ring vertices. If they
have no diagonal between them, these four B4 and
P5 form a disk: start with P5 and glue the B4
along consecutive center edges, each after the
first also along the edge shared with its predecessor.
Those two gluing edges meet at the corresponding
P5 corner and are consecutive on the boundary;
there are no extra vertex intersections without
extra shared edges by cubicity. The resulting
simple boundary has length (5+4\cdot7-2(4+3)=19).
Its mark count is 21 incidences minus eight from
the center edges and between three and six from
the B4 chain edges. Each such chain edge has at
least the marked P5 corner as one endpoint.
This gives (7\le m\le10), and 32 is in the
lift interval. Thus every four-consecutive window
must have a diagonal.

The five possible diagonals themselves form a
five-cycle on the ring vertex set. Any family of
diagonals with no disjoint pair would have a
common endpoint: any pairwise-intersecting set of
two-element sets either has a common point or
contains a triangle, and the diagonal graph has
no triangle. A common endpoint is impossible,
because the window omitting it would have no
diagonal. Consequently the actual set of diagonals
has at least two disjoint members. The endpoints
of any two such disjoint diagonals alternate
around the ring (the open shorter arc between
the endpoints of one contains exactly one vertex;
any disjoint diagonal must contain that vertex
and a vertex on the other arc).

Let S be the embedded subgraph consisting of the
center, ring, and all its actual diagonals; write
k for their number, (2\le k\le5). The star of
the center, including its five fixed triangular
facets, is a disk. The submap S with its inherited
rotation cannot be embedded cellularly on the
sphere: the two disjoint-ended alternating
diagonals are in the other side of the center
disk and cannot both be drawn there without
crossing. Therefore the regular-neighborhood
capping argument applies: capping all boundary
components of a regular neighborhood of S has
Euler characteristic at least one, because each
component of the projective-plane complement has
Euler characteristic at most its number of
boundary components. It cannot give a sphere
by the preceding crossing argument. Hence it
has Euler characteristic exactly one, with
equality forcing all complementary regions
to be disks. This proves that the actual
embedding of S is cellular on the projective
plane. Each fixed center triangle is one
of its disk faces (already an original facet).

## Exact outside region walks

The skeleton has 6 vertices and (10+k)
edges. Euler gives (5+k) disk faces; after
the five center triangles there are k regions
with total boundary-walk length (5+2k).
Each walk has length at least three because
S has no loops or parallel edges and its
local rotations cannot immediately reverse
an edge. Thus no outside walk exceeds
(8-k). The outside walks may only use
ring edges and diagonals. A ring edge occurs
once outside and each diagonal occurs twice.
The exhaustive enumeration in `p5-regions.py`
adopts exactly these edge-incidence conditions.
It includes closed nonbacktracking walks
with repeated vertices, not only cycles,
and permits repeated face walks when forming
multisets; then it requires a single cyclic
neighbor link at every vertex. The five
known center triangles are included in
the links. Consequently every actual
embedding of S is covered. The scripts do
not need every retained incidence family
to be realizable.

The selected outside region inventory
contains 5, 15, 5 and 1 families for
k=2,3,4,5 respectively. The saved JSON
is checked by fresh enumeration.

## Exact primal patch and all markings

Each selected face (center P5 or one of its
five B4 neighbors) is a disk in the full
primal surface. Every outside triangular
region of S may be an actual facet of the
full dual, in which case it is filled and
its three selected faces have one common
primal vertex. The five center triangles
are always filled, and no other region
can be filled. Enumerate every subset of
outside triangles to fill.

For each unfilled region walk, there is
one corresponding primal shared-edge
endpoint for each side incidence. The
successive endpoints are connected along
the boundary of their common selected
face by a path of positive length. A zero
gap would be a common primal corner of
three selected faces (by cubicity), and
therefore the region would be a filled
triangle. A repeated occurrence of a
vertex along a region walk is treated
as a distinct corner. Filled triangles
contribute one primal vertex each. For
each dual shared edge, join its two
endpoints, one per side incarnation,
including both if they lie in the same
region.

For a B4 vertex of S with chord-degree j,
the sum of its gap lengths is (7-(3+j)),
since it has one shared center edge, two
shared cyclic edges and j shared
diagonals. Thus enumerate all compositions
of (4-j) into its positive gaps (others
zero). The center has all five corners
filled and no nonshared edge. This
describes the corresponding primal
patch of any actual core exactly:
vertices incident to one selected
face are interior points of nonshared
paths, those incident to two are
shared-edge endpoints, and those
incident to three are filled triangles.
Additional identifications cannot
arise without more shared edges by
polyhedrality and cubicity. Every
computed simple cycle is consequently
a simple cycle in the actual core.

Finally mark all five center vertices,
and enumerate every binary assignment
on other patch vertices with exactly
four marks on each selected B4 face.
The checker prunes only when a
required mark count can no longer be
met, and uses exhaustive simple-cycle
DFS. It checks the lift intervals
without imposing any extra constraints
that could omit a real patch.

| diagonals k | region families | primal patches | compatible assignments | avoids 8/16/32 |
|---:|---:|---:|---:|---:|
| 2 | 5 | 80 | 20,800 | 0 |
| 3 | 15 | 45 | 6,630 | 0 |
| 4 | 5 | 45 | 2,405 | 0 |
| 5 | 1 | 10 | 250 | 0 |
| total | 26 | 180 | 30,085 | 0 |

So P5 is impossible regardless of
heptagon adjacency. All pentagons are
P0 under the theorem's hypothesis.
The companion no-pentagon-mark theorem
now applies and finishes the proof.

## Replay

`python3 p5-regions.py` regenerates and
checks the incidence family inventory.
`python3 p5-patch.py` checks all primal
patches and mark assignments using that
inventory. Both are standalone exact
integers, with no external census.
