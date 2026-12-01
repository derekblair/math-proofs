# Nonfacial octagon triangles: further closed cases and finite structural control

Let G be a finite simple connected cubic graph with a polyhedral cellular
embedding in the real projective plane and facial sizes 5–8. Mark any
subset of its vertices and replace each by a triangle with distinct
attachments for the original three edges. Assume no primal corner
contains three octagonal faces. In dual language, an all-octagon
triangle is never a triangular facet. Nonfacial all-octagon triangles
are otherwise allowed unless explicitly restricted below.

**Closed family.** The resulting graph has an 8-, 16-, or 32-cycle
if every contractible triangle of octagons carrying one or two
marks has this property: each two-marked octagon in it has no other
one- or two-marked octagon neighbor outside the triangle. In
particular all essential triangles among the marked types are allowed,
and contractible triangles with this local attachment condition
are also allowed. There is no bound on order, edge-width, octagon–
heptagon contacts, numbers of octagons, or total marks.

**Structure without the attachment condition.** Under hypothetical
avoidance, the induced subgraph J on octagons of mark count one or
two has maximum degree three. Every degree-three two-marked octagon
lies in exactly one triangle of J, necessarily contractible, and
all J triangles are vertex-disjoint. Every component of J has
at most 46 vertices. The low/high transition graph is a vertex-
disjoint union of contractible simple cycles, which need not be
induced in J under this weaker premise. This is not a full proof
for all 5–8 maps with arbitrarily attached contractible octagon
triangles, nor for the unrestricted conjecture.

## Foundations

Use P,H,B,O for degrees 5,6,7,8, with subscripts giving mark counts.
A simple core cycle with d edges and m marks lifts to every length
[d+m,d+2m] by independent choices within the replacement triangles.
The exact previous palette leaves P0,P1,H0,H4,B0,B3,B4,O1,O2,O3;
it also gives all pair tables used here. Define low nonoctagonal
faces P0,P1,H0,B0 and high nonoctagonal faces H4,B3,B4. There is no
low–high contact, and O3 does not touch low. O1–O1 is forbidden,
O1–O2 is ordinary, and an O2–O2 edge may have at most one marked
endpoint.

Import the unrestricted max-8 palette reductions and exact primal
ring calculations through the proof in
[triangle-free octagon proof](../eg-projective-triangle-free-octagon-adjacency/PROOF.md), `Peter-EG-RP2-Triangle-Free-Octagon-Adjacency.tar.gz`,
SHA256 `6504b00d56c873d002c8dcc513408cbad7619ab6fb7cfd83f612dbb8d4cb9b03`.
This previous stage's triangle-free assumption is **not** imposed on
the imported local lemmas: the isolated-low-O1 ring, induced path and
star witnesses, and low-sided contractible C4 collar need only their
own local hypotheses, as explained there. The earlier whole
5/6/7 arbitrary-mark theorem finishes the case of no octagons.

## O2 with three neighbors and a nonfacial triangle

Take an O2 center and any three J neighbors. The selected graph is
a star with between zero and three extra edges among the leaves.
Zero is excluded by the old induced-star argument (length 26,
or length 20 for two ordinary O2 leaves). We build all induced
possibilities for the other three cases. We can fix a representative
leaf-labeled graph for each edge count, since the one-edge, two-edge,
and three-edge graphs on three vertices are all unique up to vertex
permutations, while all leaf mark types are checked.

The graph S has four vertices and e edges. Its regular neighborhood
caps to a sphere or projective plane, by Euler additivity and the
fact that the Euler characteristic of each complementary component
is bounded by its number of boundary circles. The capped boundary
walk counts are e−2 or e−3. Each edge has two side incidences.
At a degree-three vertex the local link consists of each unordered
pair of distinct neighbors once; at degree two its sole neighbor
pair occurs twice, and at degree one a reversal occurs once.
The walk enumerator generates all closed walks with these available
edge/angle capacities and assembles multisets matching them exactly.
It includes repeated vertices and the bridge reversals in the
triangle-plus-leaf graph. Every actual neighborhood is covered even
if retained multisets not satisfying other surface constraints
are included as well.

The selected primal faces have no triple intersections: a vertex
where three of them meet would be a facial all-octagon triangle.
Their pairwise intersections are precisely their shared edges
by cubicity and polyhedrality. For each side of each selected
dual edge create one distinct primal endpoint. Between consecutive
endpoint occurrences at a selected face, there is a nonshared
perimeter path of positive length; a zero length would give a
triple intersection. All actual primal patches are recovered
by assigning positive gap lengths whose sum at each face is
8 minus its selected edge degree. Every other primal vertex
appears on exactly one such gap. The C++ checker enumerates
every mark set of size two at the center and one or two at each
leaf, respecting the admissible endpoints for each shared edge.
For every mark set it checks exact simple cycles and the lift
interval. It discards lengths above 32 only (they cannot shorten);
it ignores no relevant selected face cycles.

The cases with two and three leaf edges exclude respectively
18,187,200 and 14,338,944 marked rows (3,600 and 10,368 patches).
With one leaf edge, among 5,130,000 assignments to 300 patches,
there are 3,648 relaxed survivors. Every resulting triangle is
contractible geometrically even without relying on those counts:
if it were essential, its three disks glue in a Möbius band
with one simple boundary (their shared edges disjoint in each
face, since no actual triangle facet exists). The leaf glues
along a single edge, giving the same boundary count
d=4·8−2·4=24. Mark incidences total at least six, and a mark
belongs to at most two selected faces. If six incidences, only
two of the faces are O2 and only their shared edge can subtract
one mark. If at least seven, there are at least four distinct
marked vertices. Every selected vertex is on the boundary of
this four-face patch since no vertex has three selected sectors.
Thus 4≤m≤8, and the interval contains 32. The essential case is
excluded. In the contractible case the collar is an annulus
and some exact survivors remain; they are relaxed local configurations,
not claimed realizable. The printed ledger records their face
labels, four edge endpoint counts and triangle rim lengths.

## Degree four is impossible

If an O2 has four J neighbors, every three of them must span
exactly one edge by the preceding checks. Summing over triples,
the four leaves span two edges; they must be disjoint since two
incident edges would appear in one triple. The induced skeleton
is thus a bowtie of two triangles sharing only the center.
There are no other octagon neighbors at the center: in its
cyclic eight-link consecutive octagonal seats would give a
facial octagon triangle, so there are at most four. Accordingly
the four octagon rungs alternate around the O2 and cover all
eight primal vertices. Each rung carries at most one mark; the
center has exactly two marked rungs.

The exact triangle-plus-leaf records constrain each of the
four choices of a paired triangle and one outside leaf.
The independent short script checks all assignments of O1/O2
types to the four leaves, two marked center rungs, and endpoint
counts on the two paired leaf edges. It compares each induced
subpatch to the full retained tuple set, discarding no real row.
Exactly four assignments remain, equivalent by swaps within
each pair: each triangle has one O1 and one O2 leaf, both
paired leaf edges are ordinary, and the marked center rungs
go to the O2 leaves.

Both triangles are contractible by the previous argument.
Hence their endpoints cannot alternate in the octagon link
at their common vertex: alternating ends would give transversal
mod-two intersection one, impossible for contractible curves.
Their embedded bowtie cap is a sphere, as its two generators
are contractible and the neighborhood is orientable; otherwise
a nonorientable subsurface contains a one-sided loop, whose
ambient mod-two class is nonzero. Equivalently, the two
triangle pairs are noninterleaving and each loop is untwisted
in the ribbon neighborhood. Up to within-pair orientation
choices, the three boundary walks are the two triangular
walks 012,034 and the outside walk 012034 (the center appearing
twice). The four center nonshared gaps all have length one
because its four octagon rungs alternate. The four peripheral
octagons each have two positive gaps totaling six. With marked
types fixed as above, the exact bowtie cover has 625 resulting
primal graph rows and 640,000 pair-compatible marked rows;
all lift to 8, 16 or 32. The solver permits any marking meeting
face totals and pair table, a relaxation of the induced-subpatch
bit restrictions. There is no degree-four O2.

For O1, four J neighbors would all be O2 sharing ordinary
edges, which alternate and exhaust its perimeter vertices.
This cannot accommodate O1's mark. Thus J is subcubic. A
degree-three O2 has exactly one triangle by the same three-
neighbor check. Distinct triangles cannot share an edge:
their common edge has an O2 endpoint and at that endpoint
the three relevant neighbors span at least two edges,
excluded above. Nor can they meet only in one vertex (would
give degree four). So the triangles are vertex-disjoint.
The earlier induced path of six O1/O2 vertices is forbidden
by its overlapping four-window lift logic, regardless of
whether there are triangles elsewhere. Any shortest path is
induced, so J components have diameter at most four. The
subcubic breadth-first bound is 1+3+6+12+24=46 vertices.

## Low-side collar lemma for a nonfacial contractible triangle

Take three octagons of J forming a contractible dual triangle
and suppose that on one side all nonshared rim contacts are
low nonoctagons. Each face's shared edges are disjoint
(no facial triple); this patch is an annulus. Arc lengths
on its two rims are positive and sum to six at each O.
Each rim has length at least six. In the sphere lift a
chosen triangle bounds two triangular disks. If r is the
number of interior vertices and S the number of boundary-
to-interior edges on a side, planar disk Euler gives
E_int+S=3r. The disk is not just a triangle facet (by the
no-facial hypothesis); r=1,2 would force some degree ≤4.
For r≥3, the simple planar bound E_int≤3r−6 yields S≥6.
The arc lengths in the primal collar equal these local
counts in the boundary vertex links, so they carry over
to the original primal annulus (gluing only the three
selected octagons).

The exact Python checker enumerates the 1…5 arc lengths
with low and opposite sums at least 6, every mark placement
on the shared rungs and other rim vertices, and every type
word with at most one O1 (two would be adjacent). Any pair
of octagons must give at least three marks on its length-14
two-face disk after endpoint subtraction, and a rung has at
most one mark. Of 189,840 masks, 1,368 survive in the bare
annulus. Enumerate either side as low with the exact rim
force rules: for O2 a low ordinary edge requires P0 and
there may be at most one such neighbor; two P0 neighbors
otherwise yield a common-center 14-boundary with two marks.
For both O types a low mixed edge requires P1, and two
ordinary low contacts of O1 with adjoining P0 are forbidden.
The two sides of each rim at a rung endpoint share the same
third face. Two mixed low edges at an unmarked rung vertex
cannot both meet that P1, because they would supply two
distinct marks to it. This gives 1,332 accepted rows, with
low arc word always a permutation of (1,4,4).

For each row test a low P1 across a mixed edge of O2 whose
mark lies internally along this O2 rim arc (not a rung).
It can meet no other O2 (would require sharing that mark),
and no extra contact to the first by polyhedrality.
The only possible additional contact in the selected patch
is with the unique O1, if any, on an ordinary rim edge.
If a rung endpoint already meets O1 then its adjoining rim
edge is forced by the shared third face. Otherwise enumerate
any indicated P1 ordinary edge of O1 or no other edge.
As in the C4 lemma, complete the pentagon by a length-four
path, a length-three path if its shared edges touch, or
both positive paths of total length three in every pairing
if disjoint. All interior added vertices are fresh and
unmarked. Cubicity ensures there are no additional shared
vertices outside those edge contacts. An invalid completion
is treated as unsuccessful. For every row some P1 edge
gives a target for every possible completion. This is an
exact local exclusion with no conditions on the opposite rim.

## Transition proof and the closed case

Because no facial corner has three octagons, the octagonal
seats in any octagon link are nonconsecutive, and every O–O
edge has nonoctagonal third faces at its endpoints. Call it
a transition when their colors differ. This counts color
switches in the cyclic link with octagon seats removed, and
is therefore even at every octagon. An O3 cannot participate
as it has no low contact. Because J is subcubic, every
nonempty transition component is a simple cycle. The
same-color sectors along each side persist through both
ends of each edge (by their shared triangular facet).
Thus its tubular neighborhood has distinct low and high
boundary components; the cycle is two-sided and hence
contractible in RP², regardless of potential chords.

For the additional closed-family hypothesis, an O2 with
three J neighbors would belong to a contractible triangle
with an extra neighbor, which is exactly excluded by that
hypothesis. Hence each O2 has at most two J neighbors in
this case. Any chord of a transition cycle would have an
O2 endpoint (O1–O1 is forbidden), a third J neighbor,
so its cycle is induced. Induced cycles of length ≥5
are excluded by the existing four-window logic. Its low
rim cannot have an extra octagon: any such contact is
nontransition with both flanks low, so O3 is excluded and
an O2 on the cycle cannot have an extra J neighbor. At
an O1 on the cycle an extra low O must be O2; if that
O2 is mixed, its own two transition neighbors plus the
extra contact are three J neighbors. If it is uniformly
low, its four ordinary contacts and at most one P0
likewise require three J neighbors. Thus the induced
transition triangle/square has an entirely low rim.
Both the exact C3 exclusion proved here and the pinned C4
exclusion apply, so all transition edges are absent.

All octagonal components are then monochromatic. A low
O3 is forbidden, a low O2 needs at least three J neighbors,
and a low O1 by itself is excluded by the exact local ring
lemma. As O1–O1 edges are impossible, no low octagonal
component remains. High components cannot meet low faces,
and Euler gives pentagons, which are low. Dual connectedness
therefore rules out all octagons in avoidance, and the
pinned arbitrary-mark 5/6/7 theorem finishes.

## Reproducibility

Run `sha256sum -c SOURCE.sha256` and `bash check.sh | diff - REPLAY.log` in a fresh copy.
All enumerations use exact integer combinatorics, including
the geometry-coverage overcounts, with no random sampling.
This stage's source covers the four-face regions, patch
cycles, induced-mark-bit intersection, five-face bowtie,
and three-face annular low detours. Its imported four-oct
collar helpers are also pinned byte-for-byte as check_c4.py.
Topological and gluing proofs are written, not Lean.
No unrestricted statement or priority is claimed.
