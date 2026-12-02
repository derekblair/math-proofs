# Without facial octagon triples, only pentagonal/hexagonal transition ears remain

Use the simple connected cubic, polyhedral cellular projective-plane
core setting and arbitrary partial triangle truncation, with face
sizes 5–8. Assume no primal vertex is incident to three octagonal
faces. We do not assume octagon adjacency is triangle-free.
Suppose the truncated graph avoids 8, 16, and 32.

**Theorem (necessary structure, not a full case closure).** No octagon
has a nonoctagonal neighbor of low type only. Here low nonoctagonal
types are pentagons with zero or one mark and hexagons/heptagons
with no marks. Every octagon that has any low nonoctagonal neighbor
is mixed (also has a high one) and belongs to a simple contractible
transition cycle of length five or six. In the octagon graph these
cycles must consist respectively of an induced square with one or
two of its edges replaced by adjacent two-edge triangle ears,
retaining each bypassed square edge as a chord on the high side.
In the six-cycle case one further chord may join the two ear
centers. The theorem does not yet exclude these final shapes.

## Previous exact local and structural bounds

Use the pinned [octagon triangle structure](../../eg-projective-octagon-triangle-structure/PROOF.md), `Peter-EG-RP2-Octagon-Triangle-Structure.tar.gz`,
SHA256 `35208d9daa1c11ebbe77b75ee6b84b94867c4b092d12d921ca2f4180f4f462b2`;
run `bash check.sh` after fresh extraction and manifest checking.
Its avoidance palette leaves P0,P1,H0,H4,B0,B3,B4,O1,O2,O3, with
letters denoting sizes 5,6,7,8 and subscripts giving mark totals.
Low types are P0,P1,H0,B0 and high nonoctagonal types H4,B3,B4.
There is no low–high nonoctagonal edge, O3 never contacts low,
O1–O1 is impossible, O1–O2 is ordinary, and O2–O2 has at most
one marked endpoint on its shared edge.

The graph J induced by O1 and O2 is subcubic. Any degree-three
O2 in J lies in exactly one triangle, which is contractible.
Triangles of J are vertex-disjoint. Opposite-color O–O contacts
are called transitions; they are counted by color switches
in the cyclic link after removing octagon seats. Transition
edges lie in J and form a graph of even degrees, hence a
disjoint union of simple cycles because J is subcubic. Each
transition cycle is contractible: opposite-colored boundary
sectors between its two edges at each vertex are propagated
consistently by the incident triangular dual facets along each
edge, giving a two-sided tubular neighborhood in RP².

The previous one-leaf ledger gives the following necessary case:
if an O2 has three J neighbors and its three shared edges to
them are ordinary, then its unique triangle is all O2, the
opposite edge of that triangle is mixed, and its third J neighbor
is O1. Read directly the center-shared endpoint counts and leaf
types in `EXPECTED_FOUR.log` of the cited packet; the only
records with all three counts zero have leaf types (2,2,1)
where the first two are paired, and paired-edge count one.

Every induced O1/O2 cycle of length at least five and induced
path on six O1/O2 vertices is excluded by old three-/four-face
window rules. The rules need the subsets to be induced, not
the whole graph to be triangle-free.

## Extended three-/four-octagon low annuli

The exact prior low-side annular collar exclusion applies to a
contractible nonfacial O1/O2 triangle or induced contractible
O1/O2 square whose nonshared primal rim edges on one side have
low nonoctagonal neighbors. Here we allow **one extra O1/O2
contact per selected octagon on that rim**. Its seat must be
internal to the rim arc of that face (not adjacent to a rung).
This requirement follows automatically in the applications:
two consecutive neighboring octagon seats make a forbidden
actual all-octagon facet. The extra contact is only in a flank
type table; the actual outside octagon is not selected in the
patch.

The original finite annular models are unchanged. Every octagon
contributes two positive rim arcs of complementary lengths summing
to six, and the shared edges form the intervening rungs. The
shared edges are disjoint within each selected face: a common
endpoint would give a facial all-octagon triangle. Cubicity and
polyhedrality preclude any other intersections. A contractible
dual triangle has both rims of length at least six, and an
induced contractible square has both rims length at least seven,
by applying the triangulated disk interior planar bound in the
sphere lift (see the pinned proofs). The rim edges in the
checker are the actual positive-gap perimeter steps for the face.

In a low ordinary O2 edge the flank may now be P0 or (at an
internal optional seat) O1/O2. A low mixed O2 contact is P1 or
optional O2; a double-marked edge remains impossible. For O1
add optional O2 only on its ordinary internal edges. Only one
extra octagonal flank per rim arc is permitted. Its two immediate
flanks on the same selected octagon cannot be octagonal either
(no facial triple), and when the added type is O2 they must be
P0/P1: the actual triangular facet at each intervening corner
forces their adjacency to O2, which excludes H0/B0. The at-most-
one P0 rule for every O2 and all prior endpoint consistency rules
are imposed unchanged. In particular at a rung endpoint the
same nonoctagonal third face appears on both adjoining edges.
A P1 cannot accept distinct marked endpoints on the two edges
meeting at an unmarked endpoint.

For C3 the bare annulus gives 1,368 survivors from 189,840
marked rows, then 6,132 low-flank rows after the enlarged
seat options. For C4 the 1,805 bare survivors give 12,764 low
flank rows, then 10,392 after any forced shortcuts. These
operations only add actual edge witnesses. The C4 first
shortcut occurs when successive unit arcs and their neighboring
flanks are the same P0, as mandated by the shared-third-face
rule: its fifth edge bridges the four marked-free rim edges
in its boundary. In the (1,1,3,3) geometry the additional
common flank identity across that P0 edge gives a second
edge linking the two X–Y corners; both shortcuts are precisely
the prior exact geometry, and are used only when their type
and shape tests hold.

Every remaining row (for either C3/C4) has a usable P1 detour
choice. The checker chooses a low mixed edge of an O2 whose
marked endpoint is internal to that O2 rim arc. Its P1
neighbor has no other mark. It cannot meet any other selected
O2 (must share its unique mark for each such adjacency), and
cannot touch the first O2 twice. It may additionally touch the
one selected O1 on an ordinary edge, which is mandatory if
that O1 also meets a selected shared-rung endpoint of this
mixed edge, or otherwise optional among the compatible
flank seats. Cases with more than one O1 are **not certified
by this detour check**; if any such rows remained without
another witness they would count as unresolved.

The unshared portions of this one pentagon are a length-four
path if there is one contact edge, or a length-three path
if two contact edges share an endpoint, or two positive
paths of total length three with all endpoint pairings if
they are disjoint. New internal vertices are unmarked and
disjoint from the collar; cubicity excludes isolated common
vertices. The optional octagonal flank is not selected and
requires no path construction. The check enumerates every
possible P1 completion, treating incompatible graph edges
as no witness (conservative). For each row some P1 gives
a simple cycle with a lift to 8,16,32 across all its
possible completions. This closes both enlarged local annuli.

## No uniformly low octagons

An octagon with a low neighbor cannot be O3. Suppose first
that an O1 has only low nonoctagonal neighbors. Its marked
corner has two adjacent P1 neighbors a,b (all possible
mixed O1 contacts among its low or low-touching neighbors).
Its octagon contacts can be only O2 ordinary, and their
seats cannot touch a or b: an O2–P1 contact would need
that P1's unique mark, namely the O1 mark, which would
force a mixed O1–O2 contact. Thus the O2 neighbors lie
in seats 4…7 of the full cyclic eight-link when a,b are
at 1,2. No two can be consecutive, so there are at most
two. Zero and one were resolved by the earlier exact ring
lemma, which needs only the marked O1 and its immediate
neighbor types, allowing its O2 neighbor to be mixed.
With two O2 neighbors, their flank pairs are extra P0/P1,
giving at least three distinct extra pentagons (each O2
needs two, and they can share at most one intervening
seat). Each extra P needs both contacts to the marked
a,b or the induced P–O1–P1 path gives a length-14 disk
with one or two marks. At most six slots exist among
a,b beyond each other and the center. Four extra P
overfill; with three, the last of the four extra
nonoctagonal seats cannot be P or H0 (H0 needs a slot
or the facial O1ab plus its hexagon leaf is an unmarked
16). Thus it is B0. The O2 pair with a lone intervening
seat is either (4,6) or (5,7), so that B0 must occupy
immediate flank 8 or 3 of the marked pair. But the
actual B0–O1–P1 facial disk there has length 14, its
one mark on the boundary, lifting16. This excludes
every uniformly low O1.

A uniformly low O2 has at most one P0 neighbor (two
would give an induced P0–O2–P0 path, d14,m2). None
of its octagon neighbors is O3; all their corners
there touch low. Its two marks cannot be consecutive
because no allowed low or O1/O2 contact accepts a
double-marked edge. Hence four ordinary edges, at
least three to J, all three ordinary by subcubicity.
The cited one-leaf ledger forces triangle vab all O2,
mixed edge ab, and outside neighbor c an O1.
Both a,b see low from their edges to v, but cannot
themselves be uniform low (it would require all
three J contacts ordinary, contradicted by ab).
Thus both are mixed, and their two transition edges
cannot include av or bv, so ab is a transition.

The contractible triangle vab has a wholly low
nonoctagonal rim except possibly one extra O1 at v.
At each of a,b choose its link arc between the spoke
to v and ab that avoids the other transition edge
at that vertex; it is entirely low on its nonoctagonal
seats, as the spoke to v has low third faces. At ab
these choices agree across its same low flank. Because
the triangle is two-sided they determine a rim; at v
both link arcs are uniformly low on nonoctagon seats.
The only possible additional J seat on these arcs
is the outside O1 c at v: a and b have full three-neighbor
degree in J, and their outside transition edges are
on the unchosen side. No additional O3 can occur
on these low arcs (its two third faces there would
be low). This is precisely the extended C3 exclusion,
regardless of whether c lies on the chosen side.
Thus uniformly low O2 is impossible.

## Five and six only

Take a transition cycle C. Every vertex on C has
two transitions and at most one further J neighbor.
Colors along its two sides are well-defined from the
tubular argument. A nontransition chord has the same
color on both its sides, either low or high.

No transition triangle is possible: the entire low
rim is low on nonoctagonal seats and has at most one
extra J seat per cell, so the extended C3 annulus applies.
Similarly no transition square: any chord of a square
would give two triangles sharing a chord, contradicting
the already known disjointness of J triangles. It is
therefore induced, and the extended C4 excludes its
same type of low rim.

A chord across two successive transition edges is called
short. Its triangle is contractible by the degree-three
triangle lemma: the chord has an O2 endpoint, whose two
T neighbors plus the chord are three J neighbors. If the
chord was low, that contractible triangle has a consistent
low side: at the two endpoints follow the arc between a
low chord and the low side of its incident T edge,
and at the middle follow the original low T sector.
The low side of the T path is already coherent across
the middle. At both ends the chosen sector adjoins the
chord on that side, since the chord lies in the low
T sector. These are the sectors of one rim of the
already contractible triangle. It belongs to J; no
all-octagon triangle is facial by assumption.
Its low nonoctagonal rim has at most one extra J seat
per cell, so the extended C3 again contradicts.
All short chords are high.

Any longer chord vw has an O2 endpoint v, because
O1–O1 is impossible. At v the three J neighbors
are w and its two transition neighbors v−,v+.
Exactly one pair of these is adjacent, by the earlier
degree-three triangle lemma. It cannot involve w:
by cyclic distance≥3 the edge from w to either v−
or v+ would be another chord at w (which already
has two T edges and vw), exceeding its subcubic
degree. Thus v−v+ is a short chord and v the middle
of its high ear triangle.

Bypass all short chords, deleting their middle
vertices and following the short chord instead of
its two T edges. The short-ear triangles are
vertex-disjoint (all J triangles are), so these
operations are disjoint. All short chords become
cycle edges, and every long chord disappears because
at least one of its endpoints is a deleted ear
center. Hence the retained cycle is induced in J.
It has length at most four by the old path windows.
It cannot have length three when any ear was
bypassed: its triangle would share the bypass
edge with a different J triangle (that of the ear).
A chordless C, or length three/four, was already
excluded, so the retained cycle is a square with
at least one bypass. There are at most two bypasses
(each uses two distinct retained vertices), giving
exactly the stated original lengths five or six.
In the latter case all four retained vertices
have used their third degree on their own short
chords, so any long chord can only join the two
ear centers. This proves the control.

## Reproducibility

Check the archive manifest after fresh extraction and
run `bash check.sh`. All numeric checks use exact
enumeration and deterministic order. The structural
and geometric arguments are written, not Lean-certified.
No priority or resolution of the full no-facial case
or unrestricted Erdős–Gyárfás is asserted.
