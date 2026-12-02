# Arbitrarily marked projective 5–8 cores with triangle-free octagon pseudoforests

Let G be a finite simple connected cubic core, polyhedrally and cellularly
embedded in the real projective plane, with face sizes 5, 6, 7, 8.
Mark any subset of its vertices and replace each by a triangle with
distinct original attachments. Suppose the adjacency graph of octagons
is a triangle-free pseudoforest, meaning every component contains at
most one simple cycle.

**Theorem.** The resulting graph has a simple cycle of length 8, 16,
or 32. No restriction is placed on core order, edge-width, any marking,
octagon–heptagon contacts, or whether the octagon cycles are essential.

The [previous essential-cycle proof](../eg-projective-octagon-pseudoforest-all-marks/PROOF.md) is
`Peter-EG-RP2-Octagon-Pseudoforest-All-Marks.tar.gz`, SHA256
`cd03809fae793b820391c5240f31c2e85d91de0e9dbfe48eb6161ac7249ee4ba`.
It pins the local palette and verifies the complete low O1 ring analysis.
Run `bash check.sh` for its exact C++17 replay. This supplement
removes its essentiality restriction by eliminating transition cycles.

## Colors, attachments, and scope

A simple core cycle of length d meeting m marked vertices gives all
lengths in [d+m,d+2m] after independent choices at its marked triangles.
In avoidance of 8,16,32, the pinned unrestricted reductions allow only
P0,P1,H0,H4,B0,B3,B4,O1,O2,O3; capitals denote degrees 5,6,7,8,
subscripts the mark counts. Write low for P0,P1,H0,B0 and high
for H4,B3,B4. The exact pair table forbids every low–high edge
and any low adjacency to O3.

Because the octagon graph is triangle-free, no two octagonal neighbors
are consecutive in a dual octagon link (they would themselves be
adjacent). Each octagon edge has nonoctagonal third faces at both
endpoints, distinct by polyhedrality. Call an octagon edge a transition
if those third faces have opposite colors. In the cyclic link
after removing octagon seats, a color change occurs precisely over
such a deleted seat, so the transition edges are even at each
octagon. An even edge subgraph of a pseudoforest consists of some
unique cycles. At any vertex of such a transition cycle C, its two
cycle edges separate the cyclic link into two arcs, one with low
nonoctagonal seats and one with high. As in the earlier proof, the
edge strips have a side for each of their incident dual triangular
facets, and each such facet gives the same side's color at both
ends of the strip. The cycle has two sides with globally consistent
colors; hence it is two-sided and contractible in the projective
plane. All vertices of C are O1/O2, since O3 has no low adjacency.

Every off-cycle octagon in a tree attached to C is monochromatic
on its nonoctagonal link, since its incident edges are not
transitions. Along that tree all colors agree, because adjacent
octagons share the triangular third faces. If the attachment edge
lies in the low arc at its vertex of C, the whole tree is low.
It has a leaf off C, with one octagonal neighbor. This neighbor
is O1/O2: it is either a mixed cycle vertex (hence not O3), or
another low octagon (also not O3). A low O2 needs at least three
octagonal neighbors as proved in the prior theorem: its two marks
are nonconsecutive as no allowed low or O1/O2 contact accepts a
double mark, leaving four ordinary edges, at most one to P0
(two P0 neighbors give an induced P0–O2–P0 disk of length 14 with
two marks). This short argument needs only that its octagon
neighbors have types O1/O2; no condition on their own low/high
links is used. Likewise the exact low O1 ring analysis with one
octagon partner uses only the center's nonoctagonal neighbor
types and the partner's O2 mark count. Its coverage expressly
allows any other neighbors at the partner, since they are
unselected. Thus either leaf type contradicts an existing
local lemma even if its partner is mixed. There are no branches
on the low side; every edge along that flank of the chosen
cycle's primal band has a nonoctagonal low neighbor. Branches
on the high side need not be excluded.

## Transition cycles of length at least five

Four consecutive faces on such a cycle induce a path, since
the cycle is the unique cycle in its component (no chord).
For an induced path of ell octagons, face disks glue one at
a time along the sole shared edge, with no extra common
vertices by cubicity and polyhedrality. The boundary is
simple of length 6ell+2, with the sum of marks minus the
number of marked endpoints of its ell−1 shared edges.
O1–O1 cannot occur, O1–O2 is ordinary, and O2–O2 has at
most one marked endpoint, by the pair palette.

For four faces the mark count m is at least 3, since there
are at least six mark incidences and at most three shared
marked endpoints. Its boundary has length 26, so avoiding
32 forces m≥7. Thus no such window has two O1, and with
one O1 all three internal shared edges are ordinary.
If its O1 were at an endpoint, the remaining O2 triple,
whose two internal edges are ordinary, would make a
length-20 disk with six marks, lifting 32. In the cyclic
setting each octagon acts as endpoint of a four-window,
so all are O2. Each adjacent pair of shared edges in the
cycle now includes a marked endpoint (else the corresponding
three-face length-20 disk has six marks), and every block of
three successive shared edges has at most one marked endpoint
(by the four-window mark count). Therefore every consecutive
triple of shared-edge mark indicators must be 0,1,0;
overlapping triples cannot both be 0,1,0. This contradiction
excludes all transition cycles of length at least five.

For reference, the same argument excludes an induced **six**
vertex path all of whose octagons have types O1/O2; each
vertex is a four-window endpoint. It does not assert this
for an induced five-vertex path.

## Contractible four-octagon collar

The remaining cycle consists of four octagons with no chords.
Within each of these four primal disks the two shared edges
are disjoint: otherwise a vertex of three selected faces
would give a diagonal of the induced dual four-cycle.
There are no other intersections by cubicity/polyhedrality.
Their union is a narrow band on the embedded cycle, hence
an annulus because the cycle is contractible. Each face has
one positive-length perimeter arc on each rim; the two arc
lengths add to six because the other two edges are shared.
The shared edges are the four rungs joining the rims.

Both rims have length at least seven. To see this, lift the
contractible induced dual square to one of its two copies on
the sphere. Its two sides are triangulated disks; each boundary
vertex has as many interior neighbors on each side as its arc
length on that rim (look at the sequence of neighbors between
the two cycle edges in its link). If a side has r interior
vertices and S boundary-to-interior edges, disk Euler and no
boundary diagonal give E_int+S=3r+1. An interior degree is
at least five; r=1 is impossible, and r=2 would require
both vertices attached to all four boundary vertices and
each other, contradicting E_int+S=7. The case r=0 requires
a diagonal. Then r≥3 and planar simplicity gives
E_int≤3r−6, so S≥7. These counts apply to the projected
rims via the same local arcs at each O face. Their sum is
24, hence each is at most 17.

The checker builds the exact ladder of each allowable rim
length word (four lengths between 1 and 5, sum 7…17), up to
rotating/reversing the ring and exchanging its two rims.
It enumerates all O1/O2 mark masks on the four faces,
respecting their common vertex statuses on rungs. Each rung
has zero or one mark, and avoidance of the 16 witness in
a two-face disk of length 14 requires at least three boundary
marks in each pair. Both possibilities for the low rim are
retained. The exact cycle check uses no upper cycle-length
assumption, and every success is its own actual simple core
cycle + lift interval. Of 61 parameter words and 1,329,312
mark masks, 1,805 survive this annular-band check.

## Low-flank constraints and two forced shortcut edges

Label each edge of the low rim with the type of its outside
face. Across an O2 edge, zero marked endpoints means P0,
one means P1, and two is impossible by the pair table.
An O2 has at most one P0 neighbor globally, as above.
For O1 an ordinary low edge allows P0/P1/H0/B0, a mixed
edge only P1. Two consecutive low seats within one octagon
are adjacent, so they cannot both be P0 (two meeting P0
give an unmarked 8). At each rim rung endpoint, the two
incident rim edges have the same flank face, as one outside
face joins the two octagons there. If that face is P1
and both rim edges are mixed, their common endpoint must
be the marked one: if unmarked, the two distinct opposite
endpoints would both mark the P1. These necessary checks
are sufficient for an overcount; they yield 876 retained
mark/side/type assignments. Their only possible shapes after
the next two shortcuts are stated by the code, never
presumed in lieu of enumeration.

If the canonical rim word begins with consecutive lengths
1,1 and this rim is low, every surviving row through this
branch has one P0 occupying those two entire arcs and the
two neighboring rim edges on either side, as forced by the
same-flank rule at three consecutive rungs. Explicitly the
rim portion is

    u3 -- v0 -- v1 -- v2 -- u2,

where v0,v1,v2 are the rung endpoints and u3 and u2 are
the last internal vertex of arc 3 and first internal vertex
of arc 2, respectively, indexing O faces 0,1,2,3 cyclically.
These are four edges of that P0. Its fifth edge must be
u3–u2, an edge of the actual core; the endpoints are
unmarked. This supplies a first shortcut. No further
shared edge with the collar is possible since the face
already touches all four O, each once.

After the first shortcut there are 492 rows, of which 384
have low arcs (1,1,3,3). In these rows, let x2 and x3 be the
other internal vertices of arcs 2 and 3, neighboring their
common rung endpoint v3. The flank immediately past u2
and the flank immediately before u3 must be the same actual
face X: at u2 and u3 the third edge is the P0 shortcut, so
the other face on that edge is X at both endpoints. Thus
these two flank types must coincide. Similarly the two
flanks at v3 are a single actual face Y. The faces X and
Y are distinct because on each O they occupy consecutive
but different edges and polyhedrality forbids repeating a
neighbor. They share an edge at both x2 and x3, and
polyhedrality makes it their single common edge, so
x2–x3 is the second shortcut. Adding it gives a lifted
witness in every remaining such row.

## Last cases: detouring through one P1

The only 108 rows after these shortcuts have low arcs of
lengths 4,4,4,3 (canonical high lengths 2,2,2,3), and exactly
one O1. The checker tests each low P1 along an O2 rim edge
whose unique mark is at an internal vertex of this rim arc,
not at a rung. It cannot meet any other O2: O2–P1 adjacency
must be mixed and that unique mark lies on only the first
octagon among the four selected. It cannot meet the first
O2 twice (polyhedrality), so the only possible additional
collar edge is one on the unique O1, necessarily ordinary.

For a candidate P1 edge e, if e terminates at a rung on
O1's end, the appropriate consecutive rim edge of O1
belongs to this same P1 (the only third face there) and
this second edge is mandatory. Otherwise the checker
allows no other edge or any O1 rim edge compatible with
the known low label and being ordinary. All possible
intersections with the annular patch are covered: by
cubicity every common vertex with an octagon is on a
shared edge, and no other selected octagon can meet the
P1. The remaining portion of its pentagon boundary is
one new length-four path when only e is shared; one
length-three path when two shared edges meet at a
corner; or two positive paths of total length three when
the two shared edges are disjoint. In the latter case
both ways of pairing endpoints and assignments of lengths
1 and 2 are included. New internal vertices are distinct
and unmarked, because this P1's unique mark already lies
on e. An extension that violates graph simplicity is
treated as unsuccessful, a conservative choice.
For each of the 108 rows at least one tested P1 gives a
simple lifted target cycle for **every** possible one-
or two-edge attachment. This excludes C4 completely.

## Conclusion and cold replay

There are no transition cycles. Thus every octagon component
is monochromatic on its nonoctagonal links. A low O3 is
impossible, a low O2 has octagon degree at least three,
and the exact previous low O1 ring analysis forces degree
at least two. A nonempty low pseudoforest of minimum degree
two would be a cycle, hence all O1, but O1–O1 is forbidden.
All octagonal components therefore have high contacts only.
High faces cannot touch low faces, and Euler gives pentagons,
which are low. Dual connectedness rules out every octagon
under avoidance. The pinned 5/6/7 arbitrary-mark result
then supplies the cycle.

Fresh extraction command: `sha256sum -c SOURCE.sha256`,
then `python3 check.py`. It deterministically reproduces
`REPLAY.log`. The previous essential-cycle packet supplies
its own exact checks and explicit dependency chain for the
unrestricted maximum-eight local palette. The geometric
arguments are written, not Lean-certified. This is a
restricted family, not the unrestricted projective 5–8 or
unrestricted Erdős–Gyárfás problem. No priority is claimed.
