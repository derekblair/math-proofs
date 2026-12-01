# Nonfacial octagon triangles containing O3 are allowed

Let G be a finite simple connected cubic graph polyhedrally and cellularly
embedded in the real projective plane, with core face sizes 5, 6, 7 or 8.
Mark any subset of core vertices and replace each marked vertex by a triangle,
with the three original incident edges attached at distinct new vertices.

**Theorem.** The resulting graph has a simple 8-, 16- or 32-cycle
under the following two assumptions:

1. No core vertex is incident to three octagonal faces (in the dual,
   no all-octagon triangle is an actual triangular facet).
2. The graph induced by octagons having one or two marked vertices
   contains no triangle.

In particular, arbitrary triangle-free octagon adjacency suffices with
any marks. The theorem also permits nonfacial octagon triangles
involving octagons with other mark counts. (In hypothetical avoidance,
the only such remaining type is O3.) There is no restriction on
octagon–heptagon contacts, core order, edge-width, adjacency degrees
or number of octagon cycles. It does not cover all nonfacial
O1/O2 triangles or any facial all-octagon triangle.

The quantitative finite checks are unchanged from the stronger-shape
hypothesis comparison packet [pinned proof](../eg-projective-triangle-free-octagon-adjacency/PROOF.md), `Peter-EG-RP2-Triangle-Free-Octagon-Adjacency.tar.gz`,
SHA256 `6504b00d56c873d002c8dcc513408cbad7619ab6fb7cfd83f612dbb8d4cb9b03`.
The proof below explicitly indicates the separate uses of the two
assumptions; no step needs a triangle-free full octagon graph.

## Local checks imported from prior stages

An original simple core cycle of length d with m marks expands to a simple
cycle of each length in [d+m,d+2m], since at each triangle the two used
attachments can be joined by either of its paths. Assume subsequently no
8,16,32 after expansion. P,H,B,O denote facial sizes 5,6,7,8, and subscripts
record mark counts. The verified unrestricted local reductions give the
complete necessary palette P0,P1,H0,H4,B0,B3,B4,O1,O2,O3.

* [pinned proof](../eg-projective-max8-local-and-contacts/palette/PROOF.md), `Peter-EG-RP2-Max8-Unrestricted-Palette.tar.gz`, SHA256
  `61b43cebc17ec3aa65024a3ed86fc870eadbb8cd2a38120e70654875742f5112`.
  In fresh extraction run `python3 check.py; python3 regions.py;
  python3 patch.py` in order. The exact face and pair table and local P5
  wheel are checked; H3 has its independent wheel reduction.
* [pinned proof](../eg-projective-max8-local-and-contacts/no-b2/PROOF.md), `Peter-EG-RP2-Max8-No-B2.tar.gz`, SHA256
  `2b686c595cd7912fe70fd79b7a5be207170eba9f89127a6391c66ec9931655bd`.
  Run `bash check.sh` in fresh extraction for the exact 72,226 patches
  and 19,818,920 marked rows eliminating B2.
* [pinned proof](../eg-projective-octagon-pseudoforest-all-marks/PROOF.md), `Peter-EG-RP2-Octagon-Pseudoforest-All-Marks.tar.gz`, SHA256
  `cd03809fae793b820391c5240f31c2e85d91de0e9dbfe48eb6161ac7249ee4ba`.
  Run `bash check.sh` for its exact C++17 local ring exclusion of a
  low O1 with no octagon neighbors (also covers one, not needed here).
  That local argument inspects only the indicated O1 and its cyclic
  neighbor ring and places no global octagon-component assumption.
* [pinned proof](../eg-projective-all-triangle-free-octagon-pseudoforests/PROOF.md), `Peter-EG-RP2-All-Octagon-Pseudoforests.tar.gz`, SHA256
  `1d6754626933cc3f1780b0383eb28e23e8d21320b235248e7fb9bbe02b9a7a9c`.
  Its intrinsic **local collar lemma** excludes any induced contractible
  four-cycle of O1/O2 in the dual whose primal annular rim on at least
  one side has entirely low nonoctagonal outside neighbors.
  The other rim is unconstrained. The local checker is present
  in the linked triangle-free packet as `check_c4.py`; it needs no pseudoforest assumption.
  Its prior proof analyzes four-octagon collars, then forced low
  flank types, two known shortcuts and one P1 detour. It finishes all
  108 remaining partial rows after checking 1,329,312 marked collars.
  For precise geometric coverage see the referenced proof, sections
  “Contractible four-octagon collar” through “Last cases”.
* If no octagons are present use the 5/6/7 arbitrary-mark theorem
  [pinned proof](../eg-projective-all-567-partial-truncations/PROOF.md), `Peter-EG-RP2-All-Partial-Truncations-567.tar.gz`, SHA256
  `02481e0e0e328acf933f54822dc689b5f8a9d97b40e527c5f9d0ff6037f5d7fd`;
  run `bash check.sh` for the finite portion.

The essential new step is the four-face **star**, not an orientation or
a pseudoforest assumption.

## Every O2 has at most two O1/O2 neighbors

Among O1/O2 the pair palette forbids O1–O1, permits O1–O2 only
on an ordinary edge (zero marked endpoints), and permits O2–O2
only with zero or one marked endpoint. These also follow directly
from the simple two-face boundary of length 14 and its lift
interval. For any number of octagonal faces inducing a tree in
the dual, their primal disks glue one at a time along single shared
edges, giving a disk with simple boundary. Cubicity makes every
common primal vertex lie on a shared edge of that pair of faces,
and polyhedrality rules out extra shared edges; hence there are
no unintended contacts when gluing. A k-face induced tree of
octagons has boundary length 6k+2, with boundary mark count
the sum of their mark counts minus the marked endpoints on the
shared edges. In a tree patch no core vertex has three selected
faces, which would induce a dual triangle.

Suppose O2 has at least three O1/O2 neighbors. Choose three.
They are pairwise nonadjacent by assumption 2, which applies to
the center O2 and any two selected O1/O2 leaves. The selected faces thus form an induced 4-face star
with length 26 boundary. Let t be the number of marked endpoints
on the three shared edges; each contributes at most one, and
O1 contributes none. The boundary has
`m=2+sum(leaf marks)−t≥5`, since each leaf contributes at least
one net mark. All m≤6 lift this boundary to 32. Consider ways
to avoid m≤6:

* With at least two marked shared edges, m≤2+6−2=6.
* With exactly one and an O1 leaf, m≤2+5−1=6.
* With none and at least two O1 leaves, m≤2+4=6.

In every other case at least two leaves are O2 on ordinary
edges. These with the center form an induced 3-face path,
whose simple boundary has d=20,m=6 and lifts to 32.
Thus no such star is possible, and O2 has at most two
O1/O2 neighbors. This statement is global and does not
require any face to be monochromatic.

## Transition cycles are induced and contractible

Use the exact pair table to color nonoctagonal faces low
(P0,P1,H0,B0) or high (H4,B3,B4). No low face is adjacent
to a high face, and O3 cannot touch a low face.

Octagon neighbors around any octagon form distinct seats in
its cyclic eight-link, with no two consecutive: a consecutive
pair meets the center at a known actual facial corner,
forbidden by assumption 1. Thus an octagon has at most four octagonal neighbors
and at least four nonoctagonal ones. Every O–O shared edge has
a nonoctagonal third face at each primal endpoint by
assumption 1. Those two faces are
distinct: were they the same it would share with one of the
octagons its two distinct edges immediately preceding and
succeeding the O–O common edge, violating polyhedrality.

Call an O–O edge a transition when its two third faces have
opposite colors. In the cyclic link after omitting octagon
seats, any switch occurs across exactly one omitted seat, and
then precisely when its O–O edge is a transition. Adjacent
seats not separated by any omission cannot switch because the
faces touch. Consequently the transition graph has even degree,
and its nonisolated vertices are O1/O2 (an O3 has no low contact).

An O2 has transition degree at most two by the star bound.
An O1 of transition degree four would have four alternating
O2 neighbor seats, and its four corresponding perimeter edges
would all be ordinary by the pair table. Every vertex of the
O1 perimeter belongs to those four alternating edges, leaving
no place for its single mark. Thus degree four is impossible
also at O1. Every nonempty connected component of the
transition graph is therefore a simple cycle. It is induced
in the full octagon graph: a chord cannot join two O1, and
a chord at an O2 would be a third O1/O2 neighbor beyond its two
transition neighbors.

Each transition cycle is two-sided. At any of its vertices
the two cycle edges delimit its two link arcs; within each arc
all nonoctagonal seats have the same color, since there is no
other transition incident to the vertex. Adjacent omitted
octagonal seats are prohibited, so there are nonoctagonal
seats on both arcs. The two arcs are oppositely colored. In
the tubular neighborhood take two sides of each edge strip
labeled by the two triangular dual facets sharing that edge.
The facet, with its particular third-face color, abuts the
same-color sector at both ends; hence following the cycle
can never exchange the labels. This gives two boundary
components of the tubular neighborhood, so the cycle is
contractible in the projective plane.

## Transition cycles cannot occur

Any induced O1/O2 cycle of length at least five is already
forbidden by elementary path windows. Every four successive
faces induce a path with d=26 and at least three marks
(at least six mark incidences since O1–O1 is forbidden, with
at most three subtracted). Avoiding 32 requires at least
seven marks. Thus at most one O1 can occur in such a window,
and if one occurs all internal shared edges are ordinary.
If that O1 is at the endpoint, the complementary three
faces are O2 on ordinary internal edges, giving the induced
path with d=20,m=6 lifting 32. Every vertex on the cycle
acts as a four-window endpoint, so all are O2. Every two
consecutive internal shared edges must then include at least
one marked endpoint (or their three-face path lifts 32),
and every three consecutive edges have at most one marked
endpoint by the four-face mark count. Hence every three-bit
window is 0,1,0, impossible for overlapping windows. This
uses only the induced cycle, not its placement or the rest
of its component.

A transition cycle thus has length four. We show its low
rim contains no extra octagon seat, which permits the exact
local collar exclusion. If an additional O–O edge lies in
a low link arc at a vertex v of the cycle, it is not a
transition because v has only the two cycle edges in the
transition graph. Both its third faces are low by that arc
(and belong to the same nontransition contact at its other
endpoint as well). The other octagon w is O1 or O2 because
O3 cannot touch low. If v is O2, w is a third neighbor of
these types, impossible by the star lemma. If v is O1,
w is O2 because O1–O1 cannot occur. At w there is a low
contact from the two third faces of vw. If w also has high
contacts, its reduced cyclic link has a positive even
number of switches, hence two transition edges with
O1/O2, distinct from vw. Again w would have at least three
O1/O2 neighbors, forbidden. If all its contacts with
nonoctagons are low, the same contradiction follows from
the next elementary fact.

A monochromatically low O2 has at least three O1/O2
neighbors. All its octagon neighbors are O1/O2 because
their shared edge has low third faces; hence no double
marked edge is allowed (also forbidden to every low
nonoctagonal type by the pair table). Its two marks are
nonconsecutive, leaving four ordinary edges, and its only
possible low ordinary contact is P0. Two P0 neighbors
cannot touch one another (would give an unmarked 8).
Together with O2 they would form an induced 3-face path
whose simple disk boundary of length 14 has the two O2
marks, lifting to 16. Thus O2 has at most one P0 contact
and at least three ordinary octagonal contacts. This
argument uses only this octagon's own nonoctagonal flank
colors; neighboring octagons need not be monochromatic.

We have excluded every extra octagonal low seat at the
transition square, with no need to constrain its high
rim. Its low primal annular rim consists of only low
nonoctagonal flanks (each rim edge corresponds to one of
those remaining arc seats). It is an induced contractible
O1/O2 square as required by the exact local collar lemma,
which gives a target cycle.

## Finish and replay

There are now no transition edges anywhere. For an octagon,
its reduced cyclic link has no switches and is monochromatic.
The color agrees at both ends of any O–O edge by looking at
either shared third face. Thus octagon components are
monochromatic. No low O3 is possible by the pair table.
A low O2 was just shown to need at least three O1/O2
neighbors, contradicting the star lemma. And all O1 in
a low component would have no octagon neighbors because
O1–O1 is forbidden, contrary to the exact isolated low O1
local ring exclusion. Hence all octagonal components,
if any, are high. High octagonal components and high
nonoctagonal faces are disjoint in adjacency from low faces,
which include the pentagons (there are pentagons by Euler).
Dual connectedness therefore rules out octagons in avoidance.
The known 5/6/7 arbitrary-mark theorem supplies the required
cycle.

Run `sha256sum -c SOURCE.sha256` for these files. The finite arithmetic is unchanged by this proof: run `bash ../eg-projective-triangle-free-octagon-adjacency/check.sh | diff - REPLAY.log`. The exact checks were also replayed cold directly from the standalone archive identified above. The exact checks replay both the small
star/path arithmetic and the finite four-octagon analysis.
Surface and gluing arguments are written, not Lean-certified;
no priority or unrestricted result is claimed.
