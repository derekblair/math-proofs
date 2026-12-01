# Projective 5–8 cores with no corner on three octagons

Let G be a finite simple connected cubic core polyhedrally and cellularly
embedded in the real projective plane, with every face of length 5, 6, 7,
or 8. Assume **no primal vertex lies on three octagons**. Mark any subset
of its vertices and replace each mark by a triangle with three distinct
attachments for the original edges.

**Theorem.** The resulting graph contains a simple cycle of length 8,
16, or 32. There is no condition on nonfacial octagon triangles,
octagon adjacency degrees or components, which vertices are marked,
octagon–heptagon contacts, core order, or edge-width. The excluded
facial all-octagon corner is a genuine remaining scope restriction.
This is not a full theorem for arbitrary projective 5–8 cores or
unrestricted Erdős–Gyárfás.

## Pinned earlier deductions

Assume avoidance of 8,16,32. A simple core cycle of length d meeting m
marks lifts to a simple cycle of any length in [d+m,d+2m]: replacing a
used vertex by a one-edge or two-edge path inside its new triangle
is independent and preserves simplicity.

Use the previous unrestricted reductions and subsequent finite controls.
The earliest ones allow P0,P1,H0,H4,B0,B3,B4,O1,O2,O3, where P,H,B,O
denote degrees 5,6,7,8 and subscripts count marks. Among nonoctagons
call P0,P1,H0,B0 low and H4,B3,B4 high. The exact pair table forbids
every low–high edge and every low contact of O3. It forbids O1–O1,
permits O1–O2 only ordinary (zero marked shared endpoints), and
permits O2–O2 only with zero or one marked shared endpoint.

The extensive local deductions needed here are pinned in
[remaining transition ears](../ears/PROOF.md), `Peter-EG-RP2-No-Facial-Octagon-Transition-Ears.tar.gz`, SHA256
`7ac022545b35c65beabe8caba0d4a279eee952a47ff857ceb2bcbf5b33cb9abc`.
Extract, verify manifest, and run `bash check.sh`. That packet
also pins the unlimited max-8 mark palette, the complete B2/P5/H3
local reductions, exact low O1 immediate rings, and the structural
triangle+leaf lemma and endpoint ledger. Its geometry and exact
checks prove the following on the same no-facial-all-octagon
hypothesis, with no additional assumption for this use:

* J, the induced octagon subgraph on O1/O2, is subcubic, its
  triangles are pairwise vertex-disjoint, and an O2 with three
  J neighbors belongs to exactly one J triangle, contractible
  in the actual dual embedding.
* There are no uniformly low octagons if they have any low
  nonoctagonal contact. The alternate high class exists.
  For an O–O edge, the two third faces at its primal endpoints
  are nonoctagonal by the no-facial hypothesis, distinct by
  polyhedrality. The edge is a **transition** if those faces
  have opposite colors. The transition graph has even degrees,
  is in J, and hence is a union of simple cycles (J subcubic).
  At every octagon with both colors there is a transition.
  The two arcs in its link between transition edges have
  opposite colors; the same triangular dual facets propagate
  the side color along each edge. Thus every such cycle is
  two-sided and contractible in RP².
* The extended low-rim triangle and square checks and induced
  path windows reduce transition cycles precisely to the
  following possibilities: a 5-cycle with one short high chord,
  or a 6-cycle with two vertex-disjoint short high chords and
  possibly one further chord joining the two ear centers.
  Such a short chord joins vertices at cyclic distance two;
  it forms a J triangle with the intervening cycle vertex.
  A high chord has two high third faces. These listed shapes
  describe the full induced graph on the chosen transition
  cycle; the rest of J may be arbitrary. In particular the
  earlier bound has not assumed that the transition cycle is
  induced.

This supplement excludes these remaining shapes.

## Mark-bit constraints on the remaining shapes

Number the vertices of a candidate in transition cyclic order.
Take the pentagonal ear chord 02 or, in the hexagonal case, the
disjoint pair 02 and 35. Relabeling the cycle allows these choices;
the optional longer chord in the hexagonal case is 14, joining
the two ear centers.

For every included octagonal adjacency, specify one bit, its
number of marked endpoints. For each O2 center with degree three
in the selected J shape there are two paired neighbors and one
unpaired. Let x,y be the endpoint counts on the edges to the
paired neighbors, t the count on the edge to the unpaired
neighbor, and s the count on the paired neighbor edge itself.
Reading the pinned `EXPECTED_FOUR.log` of the earlier
[octagon triangle structure](../../eg-projective-octagon-triangle-structure/PROOF.md), `Peter-EG-RP2-Octagon-Triangle-Structure.tar.gz`, SHA256
`35208d9daa1c11ebbe77b75ee6b84b94867c4b092d12d921ca2f4180f4f462b2`,
gives the following necessary constraints (every line of that
exact solver's surviving data is covered):

* If the pair is O1/O2, then x+y=1 and s=0; also t=0 if
  the unpaired neighbor is O1.
* If both paired neighbors are O2 and the unpaired one O1,
  then x=y=t=0 and s=1.
* If all three neighbors are O2, then t=1 and x+y+s=1.
* The pair cannot be O1/O1 because their adjacency is forbidden.

The old cover used precisely this marked O2 center and induced
triangle-plus-leaf graph, with no selected triple corner,
and its conditions remain valid for a selected subpatch of
one of these larger shapes. Every set of included octagons
inducing a tree also gives an exact interval test on its
simple disk boundary: the primal faces can be attached
one at a time along the unique connecting edge. No extra
vertex contacts occur by cubicity and polyhedrality.
The boundary length is 6k+2 for k octagons, and marks are
their incidence total less the endpoint counts of its
internal shared edges. An edge-disjoint list of shared
marked endpoints at a face has size bounded by the face
marks: any two marked shared-edge endpoints counted at
the same core vertex would make a facial octagon triple.
The exact abstract checker enumerates all these pair and
mark-bit constraints, with all induced-tree subsets, and
requires avoidance. Both hexagonal shapes have **zero**
survivors. The pentagonal shape has just one: all O2,
and only edges 02, 04, 23 have one marked endpoint.

## Exact primal cover for the pentagonal ear

The five-cycle C and its triangle 012 are contractible (the
latter by the O2 degree-three triangle lemma at a chord
endpoint). The remaining square 0234 is contractible also:
its edge chain is the mod-two sum of those of C and 012,
so its homology class is [C]+[012]=0, and a simple loop of trivial
class in RP² is contractible. The regular neighborhood of
the selected subgraph, a theta graph on internally disjoint
paths of lengths 1,2,3, is orientable: its fundamental group
is generated by the displayed contractible loops, so no
loop in it reverses orientation inherited from RP².
It caps to a sphere (any connected compact orientable
subsurface of RP² has genus zero, or use Euler additivity
and positive capped Euler characteristic). Its planar
boundary walks are exactly 012, 0234, 01234, one for each
pair of the internally disjoint paths. This describes the
selected graph neighborhood; these triangles/squares do
not need to be disk regions in the full dual.

Since no core vertex meets three octagons, primal contacts
of the five selected faces are just their prescribed shared
edges (no three selected faces meet). Each such edge has
two distinct endpoint occurrences, one for each incidence
in the boundary walks. On each chosen face, join consecutive
occurrences around its boundary by positive-length nonshared
paths, with total equal to eight minus its selected degree.
Every real patch is covered by these compositions, with no
other identification: any common vertex of two selected
faces already lies on their shared edge, by cubicity.
A vertex in only one selected face is on its nonshared
path. This is the exact gap encoding used in the earlier
local packets. It gives 4,500 primal arrangements of the
five octagonal boundaries.

The checker colors the components of the unshared primal
rim edge subgraph low or high. Within any such rim walk
the color is constant: at a vertex of the chosen octagon
graph, angles between successive selected edges contain
no other transitions (each face is already on the
transition cycle and has exactly two transition edges).
The actual full dual triangular facets give coherent
same-color side propagation along the included edges.
The two side occurrences of each transition edge must
be of opposite colors. Both side occurrences of the
sole short chord must be high. These are necessary
tests only; all coherent color choices are retained.

At a shared-edge primal endpoint on a low rim, the two
neighboring low unshared perimeter edges (one from each
chosen octagon) meet the same third nonoctagonal face.
For O2/O2, each of their other endpoints must be unmarked:
if the shared-edge endpoint is marked, their low face
is P1 and cannot accept a second mark; if unmarked,
either both rim edges are ordinary (P0), or both are
mixed with distinct marked other endpoints, impossible
for their common P1. They cannot be one ordinary and
one mixed since O2 requires different face types in these
cases. For O1/O2, their low shared endpoint is unmarked
and the neighbor along the O1 flank is unmarked: if O2
is ordinary the face is P0, and if it is mixed the low
face is P1 whose unique mark is the other endpoint of
the O2 rim edge, distinct from the O1 rim neighbor.
The checker also permits any remaining masks satisfying
these endpoint necessities, which is a safe relaxation.

Across any ordinary low edge at O2 the neighbor must be
P0 unless that edge has an additional outside O1/O2
neighbor not selected in the patch (O3 never contacts low).
An O2 has at most one P0 contact: otherwise two independent
P0 neighbors with it give the length-14 disk with two
marks, lifting to 16 (two P0 cannot meet, else unmarked
8). By J subcubicity, there can be at most one additional
O1/O2 neighbor when the selected degree is two and none
if it is three. This additional neighbor could only occupy
an interior edge of a gap, whose endpoints are both not
on any selected shared edge, since otherwise there would
be an actual three-octagon corner. The simple integer
filter allows one more ordinary low contact only in
that interior-gap circumstance. A low double-marked edge
at O2 is never allowed, even if unselected octagon adjacency
is present. Thus no actual full-map mark assignment is
excluded by the required low-rim checks.

For each of the 2,726,736 marked patches passing the pair,
triangle+leaf and low-rim tests, the exact C++17 search
checks all simple cycles of core length at most 32,
and their full lift intervals. Every row has a target.
Longer simple cycles cannot shorten by expansion. This
excludes the last pentagonal shape.

## Conclusion and replay

So there are no transition edges. Every octagon is
monochromatic. A low octagon was already ruled out,
so all octagons (if present) touch only high faces.
These high components, together with high nonoctagons,
cannot meet low nonoctagons, and pentagons are present
by Euler and are low. The dual is connected, hence no
octagons can occur in avoidance. The prior arbitrary
5/6/7 marked theorem then concludes: 
[arbitrary 5–7 truncations](../../eg-projective-all-567-partial-truncations/PROOF.md), `Peter-EG-RP2-All-Partial-Truncations-567.tar.gz`, SHA256
`02481e0e0e328acf933f54822dc689b5f8a9d97b40e527c5f9d0ff6037f5d7fd`.
Its exact check is `bash check.sh` after extraction.

After fresh extraction run `sha256sum -c MANIFEST.sha256`
and `bash check.sh`, then compare the latter output to
`REPLAY.log`. All discrete steps are exact; the geometric
arguments are written, not Lean-certified. No priority or
unrestricted result is claimed.
