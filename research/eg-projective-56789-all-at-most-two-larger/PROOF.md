# Max-nine projective arbitrary truncations: all nonagons with at most two larger neighbors

**Main theorem.** Let a finite simple connected cubic graph have a
polyhedral cellular embedding in the projective plane, with every
face of size five through nine. Replace any subset of its vertices
by truncation triangles. The resulting graph has a cycle of length
8, 16 or 32 if each nonagon has at most two neighbors of size at
least seven, without restrictions on their mutual adjacency or on
the positions of those neighbors. This is not the full Erdős–Gyárfás
conjecture or the arbitrary-max-nine projective case. Exact finite
checks are Python, not Lean.

The intermediate theorem, proved first below, allows at each nonagon
any of: at most one larger neighbor; two including a heptagon;
two consecutive with at least one octagon; or two nonagons anywhere
in its link. The final two sections remove these extra restrictions.

## Inputs and local terminology

An edge is mixed if one endpoint is marked. A core simple cycle
of length d with m marked vertices lifts to all lengths in
[d+m,d+2m]. Assume no target lift. Face labels P,H,B,O,N denote
degrees 5,6,7,8,9 and subscripts count marks. Neighbors of an
N of degree below seven are called smaller; its larger
neighbors are the other ones. The earlier at-most-two packet
(Peter-EG-Max9-Two-Large-At-Least-One-Heptagon, SHA256
c84cddf4cf8af5dcba5e8518028cecc150967ebfd2e1881c478544951a3b2408)
excludes P4/P5/H3/B2. N8 and N9 are excluded without the adjacency
bound in the one-larger packet. Thus smaller neighbors have
types low P0/P1/H0 or high H4; the two sets are nonadjacent.
Each low N that occurs can only be N0/N1. A nonagon is mixed
in color when it has neighbors of both smaller classes (different
from a mixed primal edge); otherwise it is homogeneous.

A consecutive run of smaller neighbors must be monochromatic.
With at most one larger seat there is only one run. The same
holds for two consecutive larger seats. If two larger seats are
separated and one is a heptagon, that heptagon (B0 or B3/B4)
touches one smaller face in each run; neither B0 can touch H4
nor B3/B4 can touch low smaller faces, so it makes the runs
agree. Therefore in the theorem's scope every mixed-color N
has two N neighbors in separated seats. On each such N–N edge,
the two actual third faces at its two endpoints are smaller of
opposite colors. They are also smaller neighbors of the partner,
so the partner is mixed as well. All mixed N therefore form whole
components of the dual nonagon adjacency graph, and each is a
simple cycle of length at least three. Its larger seats are
nonconsecutive at every vertex, hence it has no actual all-N
dual corner. For any edge of these cycles its smaller high flank
is H4. The exact mixed-flank table from the consecutive-octagon
packet is replayed here: the opposite smaller low flank is
P0 or H0, and at least one of the two N–H4 contacts carries a
mark. Both conclusions follow from checking the induced
four-face diamond, with two prescribed actual triangular facets.

## Cycle length at least four, H4 saturation

Fix consecutive mixed N vertices A,B, and let X be their actual
common H4 flank on the high side. Let C be the other cycle
neighbor of B; the analogous prior neighbor of A is distinct
from C when cycle length is at least four. Suppose C does not
touch X. It misses A by chordlessness of the mixed component.
Then A/B/X form the actual three-face disk and C attaches as
an induced leaf along its edge to B. Nonneighbor selected
faces do not share a primal corner, since cubicity makes
two faces at a corner share an edge. The perimeter is a simple
cycle of length 25 (=9+9+6+9 minus twice four shared edges).

If the common actual corner of A/B/X is unmarked, all four
marks of X remain on the boundary of this disk plus leaf.
If that corner is marked, it is interior and the other
three X marks remain; if C is N1 its mark is a fourth distinct
boundary mark, because C does not touch X and can share no
mark with B (whose only mark was at the actual A/B/X corner).
In either of these cases there are 4–7 boundary marks,
so 32 is a lift. The only escape to this particular witness
is a marked common corner and C=N0.

If the component contains N0, select an incident cycle edge
as A–B; its actual common corner is unmarked and both sides
of the leaf argument necessarily work, forcing X adjacent
to four distinct consecutive nonagons including N0. A hexagon
with four marks and two unmarked corners has at most four
edges that are not doubly marked. Indeed the unmarked corners
are incident to either three distinct edges (if adjacent)
or four (if not); in the latter case all four edges are mixed.
Each of four N0/N1 neighbors occupies its own non-double
edge. Therefore all four contacts are mixed, impossible at
N0. No mixed N0 remains in any cycle of length at least four.

Now every mixed N on such a cycle is N1, so the leaf argument
always forces both extra contacts of X. Choose the four
consecutive neighbors A',A,B,B'. Their induced dual graph
is P4 for a cycle of length at least five and C4 for length
four. They each touch X at a mixed edge, because X needs four
distinct non-double edge seats. All four N1 marks are thus
already among the four marks of X. The mandatory actual facet
is X,A,B; the exact five-face check uses this known facet,
but assumes no other filled facet. It enumerates all rotations
at each skeleton vertex up to reversal, with every capped
complementary boundary walk and both possible capped surface
Euler characteristics (sphere or projective). The cyclic
rotation is determined at degree two/three; at degree four
all permutations are checked up to reversal and rotation.
Triangular regions not known actual can be filled or unfilled.
Every unfilled angle supplies a positive primal gap length,
with all compositions of each face's length after subtracting
shared edges. At a filled triangle there is one cubic
primal corner. Since pair intersections are unique shared
edges and cubicity excludes any further vertex intersections,
this constructs every actual primal patch (possibly
overcounted). It checks all marks by placing the two blanks
on X and requiring one marked vertex on each N1. It tests
all simple patch cycles of useful length. The P4 shape gives
121 rows/1 mask/zero survivors; C4 gives 4,650 rows/2,650
masks/zero survivors.

## Cycle length three, annulus geometry

The three selected N faces have exactly the three shared
edges as pairwise intersections. These edges have disjoint
endpoint sets: otherwise one cubic corner would belong to
all three selected faces, an actual dual facet, forbidden.
At each N the two rungs split its boundary into two positive
arcs whose lengths sum to 7. Actual high H4 flank faces pick
one particular endpoint of each rung, and the high small
run consistently joins the two high endpoints along each N;
the low run joins the two low endpoints. Thus there is no
twist: the entire selected primal patch is a subdivided
triangular prism with separate high and low side cycles,
whether the complementary regions are disks or not. No
extra vertex identifications exist, because two selected
faces at any shared vertex share their selected edge there.
This covers all six arc-order choices at each face by fixing
one cyclic order of the three distinct N labels and assigning
its high length any one of 1 through 6. There is no face-width
or disk-length assumption.

The checker assigns zero or one mark on each N, with at most
one unmarked N0 (N0–N0 forbidden), agreeing at all common
vertices. The three low rung endpoints are unmarked, since
their actual opposite flanks in the replay table are P0/H0.
For each high rung the table requires a mark on at least
one of the two contacts to its common H4. Those two edges
are exactly the first high-arcs edges leading away from
the high rung endpoint along the two incident N faces.
This condition uses only the selected band marks and loses
no actual configuration. There are 1,359 such marked rows,
77 remain after testing all band cycles.

Take the H4 of one high rung, say 0–1 in cyclic order.
It shares the two exact leading arc edges with the two N
faces, and may also have another edge to the other N.
Enumerate that extra contact by selecting a singly owned
old edge (or none). Enumerate the orders and directions of
all selected shared edges on H4; equal consecutive endpoints
give zero gaps, all others positive gaps summing to six
minus the number of selected shared edges. Already-coincident
nonconsecutive endpoints are impossible on a simple cycle.
All new gap interiors are disjoint new vertices; any
common old vertex must be incident to a chosen shared edge
by cubicity. Apply the old-edge pair perimeter tests,
exact four marks of H4, and all simple patch cycles. The
first extension yields 82 masks/12 survivors. In none
is the second high rung endpoint already on that H4, so
the next actual H4 is distinct. Extend along its two
prescribed leading edges, allowing additional adjacency
both to the remaining N and to the first H4 as before.
There are 16 masks, zero survivors. This is a finite
cover of all edge orders, including repeated-choice
overcounts, not enumeration of ambient graphs.

## Completion of the intermediate mixed-scope family

All mixed-color N are gone by the preceding exact cycle
closure. A homogeneous-low N1 is itself impossible under
the broader at-most-two condition. There is at most one
P0 neighbor (two independent P0 give an induced two-leaf
disk d=15,m=1), and at most two P1 neighbors (each must
use one of the two mixed edges of N1). The at least seven
smaller neighbors thus include at least four H0s. Yet H0
cannot be consecutive on N1 with P0/P1: the actual
three-face disk gives d=14,m=1. Nor can H0 be consecutive
with H0: that actual three-face disk gives d=15,m=1,
since the N1 mark lies on neither unmarked H0 and therefore
remains on its boundary. In either kind of disk, cubicity
and polyhedrality ensure the only shared vertices are the
given edges and common corner. Since at most two smaller
runs exist, at most two H0s can then occur, contradiction.

Therefore all low N are N0. Every N–N edge has a common
smaller flank (the two flanks are distinct and either N
endpoint has at most one other larger neighbor). With
homogeneous colors the edge necessarily joins equal colors,
and low N0–N0 is forbidden by the pair perimeter. No low
N–O contacts remain by the preceding homogeneous-octagon
elimination (Peter-EG-Max9-Two-Large-Consecutive-Octagon,
SHA256 bda8eb7a2b55ff14084d62fbf4f5b717f4a674b613fdd9d16e215ad4000ecf28).
The homogeneous N–B pair agrees in color through its common
small flank, and all low N–B contacts were excluded by the
earlier heptagon argument (P0 neighbor degree bound for one
larger seat, or K3,4 plus universal vertex for two).
Thus all low N are isolated among larger faces, and high
N are proxy-high. The existing max-eight octagonal
low-localization argument and isolated-nonagon conclusion
apply without change, closing the theorem.

## Reduction to isolated mixed nonagons in the entire at-most-two scope

Drop the restriction on the types and positions of the two larger
neighbors. A mixed N still has two separated larger seats, each
either O or N (a heptagon forces color agreement). Each N partner
is itself mixed. Consider the induced graph on mixed nonagons.
Its components are paths or cycles; any cycle consists exclusively
of N/N choices and was just excluded.

No induced four-N path is possible, even for endpoints that have
O partners outside the path. The middle high H4 must see both
endpoints by the same 25-perimeter triangle-and-leaf witness.
If one leaf is N0 and the actual high corner of the middle edge
is marked (the one exception), use the induced four-N path itself:
its perimeter has length 30 and at least one, at most two
distinct marks (middle marks coincide and one end has zero).
It has a 32 lift. Thus the H4 sees all four, all four spokes
must be mixed, and the exact P4 cone already excludes it.
Any remaining mixed-N path has at most three vertices.

For a three-N path, label it A–B–C. At A and C the other
larger neighbors X and Y are octagons (either O1 or O2
since each meets a low flank); X and Y may coincide.
Choose A–B (or B–C) to meet an N0 if any N is N0.
Its actual common H4 flank Z must see C by the 25-perimeter
witness: if an N0 exists, the chosen edge has unmarked
corner; otherwise the possible leaf is N1. Independently
Z must see X: if not, the marked actual triangle A,B,Z
and induced O leaf X form a perimeter of length 24.
X misses B because B already has two distinct larger
neighbors. If the actual high corner is unmarked all four
marks of Z remain; if marked, three remain and the
distinct O leaf supplies at least one more. At most eight
marks are possible (A/B have at most one each and X at most
two). These counts always give 32. Thus Z sees X,A,B,C,
four non-double spokes, with all spokes mixed. This rules
out an N0 and forces X=O2, since H4–O1 can only be ordinary.
The selected rim is induced P4 or C4 depending on whether
X=Y, with mandatory actual central facet Z,A,B.

For a two-N path A–B with distinct octagon partners X,Y,
the same 24-perimeter O-leaf argument forces the actual
high H4 flank of A–B to see both X and Y; each misses
the opposite N because it is not that N's assigned
second larger neighbor. All four spokes mixed again
force two N1s and two O2s. The rim X,A,B,Y is induced
P4 or C4 depending on X–Y.

These are the same exact cone incidence covers as before,
now with degree eight and two marks on the one or two
specified rim vertices. Each O2 has one marked vertex
on its spoke, already included in H4. Its extra mark
cannot belong to any selected N1 because that N1 has
its sole mark on H4. In the two-O case the two extra
marks can coincide, and the checker includes this
when both O2 mark totals remain correct. All simple
cycles are tested as before. One-O P4/C4 counts are
111/5 and 3,530/6,440; two-O P4/C4 counts are 101/25
and 2,672/17,392. None survives.

Only the two-N path with a shared octagon remains.
Its three chosen faces form a nonfacial cycle:
at either N its two larger contacts are in separated
seats, so no cubic corner belongs to all three.
Actual high flanks coherently pick the high side of
each rung, so exactly the same untwisted band geometry
holds, with N arc sums seven and O arc sum six.
The replay uses the doubled-flank signatures for
N–N and N–O separately. Each signature records the
types and five numbers of marked endpoints: rung, first
face's low and high arc edges, second face's low and
high arc edges. They are computed directly in the
prism so all actual color order, shared marks and
potential low marks across N–O are retained. Among
2,330 base rows 73 survive, after which the first and
second prescribed H4 attachments give 92/12 and 24/0.
As for the pure three-N band there are no survivors
where the same H4 fills the first two chosen high flanks.
Thus this final path also fails.

Hence every mixed N is isolated in the graph on mixed
nonagons and has exactly two nonconsecutive O partners.
This is a necessary structural reduction, not the full
at-most-two proof. A mixed N1's low run cannot contain H0:
if it did, either it had a consecutive low forbidden by
one of the d14/15,m1 patches, or it is the singleton.
In the singleton case the two octagons must each be O1,
and the mixed N–O diamond ledger requires N1's only
mark on its edge to each of the two far high H4 flanks.
Those edges correspond to the ends of the six-seat high
run and share no endpoint, impossible.

## Excluding the isolated mixed nonagon

The two larger partners are distinct octagons in nonconsecutive
seats; the small runs on either side are nonempty and one is low,
one high. Each O is O1 or O2 because O3 has no low small contact.
Take either larger rung and its actual low flank L and high H4.
Their dual incidences are the induced diamond (the two flanks
cannot be adjacent), with two known actual triangular facets.
The exact table from the consecutive-octagon packet is replayed
here. In the table the following properties hold:
* For N0 the partner is O2 and the low flank P0 or P1.
* For N1–O1 the low flank can be P0/H0 only, and the N1–H4
  spoke is mixed, with the N1 mark at the far endpoint, not on
  the N1–O1 rung.
* For N1–O2 with low P1, the N1–O2 rung is mixed and
  its marked endpoint is the low corner. This follows also from
  the table recording N1–P1 mixed and N1–H4 ordinary in this case.

For N1 the low run contains no H0, as already established at
the end of the preceding section. There is at most one P0 and
at most two P1; so its low run has at most three seats and its
high run at least four. Two O1 partners would force the single
N1 mark onto the two separated extreme H4 edges of that high
run. Because those N1 boundary edges have at least two intervening
high seats, they have no common endpoint. If exactly one O is
O1, the same placement of the N1 mark at the high spoke of
that O forbids a P1 low flank at the other O (that would place
it on that other rung, at its low endpoint). The corresponding
corners are distinct since larger contacts are separated.
Thus both low ends in this case are P0, and the entire low
run is a singleton P0, by the at-most-one P0 count and distinct
small seats. With two O2 partners there cannot be P1 at both
ends (it would use the N1 mark on both disjoint larger rungs).
If both ends are P0, they are the same singleton. Otherwise
one end is P1 and the other P0. The next smaller seat inward
from the P1 cannot also be P1: it would need the N1 mark
from the outer N1–O2 endpoint, whereas the shared N1 boundary
edges of the two smaller faces meet at their inner corner
and that is different. More explicitly, the marked outer
endpoint already belongs to the three selected faces N1,
O2 and P1. No fourth face, in particular no inward P1,
can contain it. Hence the low run is exactly P1/P0.

A singleton low run (P0 or P1), for either N0 or N1,
is excluded by the first local patch. Select N, both
octagons, and the singleton flank. Its mandatory actual
facets are N,flank,O at both O-neighbor corners of the
singleton. The octagons may or may not be adjacent;
the induced skeleton is a diamond or K4 and all actual
optional facets are included. Their seats at N are
nonconsecutive; the replay excludes a branch in which
the high corner of one N–O rung is already in the other
O (this would be a facet of all three and would make
the seats consecutive). For either rung, its high H4
is distinct from these four selected faces by color
and degree. Add it at the known N–O high corner and
allow either optional old contact by the full edge-gap
cover. 2,184 masks are tested, all giving a target.

For N1's P1/P0 two-seat run, start instead with the N1–O2
rung next to P1, and its known P1 and H4 flanks. The opposite
end of the N1–P1 edge carries the P0 next seat; it is a new
face because its label is different from every selected
face. The exact edge-gap cover of this P0, with optional
contacts to O2 and H4, tests 14 masks and finds a target
every time. No assumption about the opposite octagon's
optional adjacency is used; it is not selected.

Finally consider N0 with a low run of size at least two.
At either O2 rung, select its P0/P1 low flank and its
H4 high flank; their types prohibit adjacency. The next
low seat after the first flank is distinct from all
selected faces: it is a different position in the simple
dual link of N0 (hence not the low flank, O2 or H4).
It is P0/P1/H0, except that P0–P0 adjacency is forbidden,
and consecutive P1,H0 at N0 form the actual three-face
disk d=14,m=1. Attach the next low face at the outward
N0–first-low corner, allowing both optional old contacts.
There are 66 masks, with exactly 8 survivors, all for a
first low flank P0 and next smaller seat H0. Apply at both
ends of the low run: it has at least three seats, since
a two-seat run would require each of its endpoints to be
P0 by looking from itself and H0 by looking from the other.
The third seat from the initial end is then a distinct
new face (again by distinct link seats), and is P0/H0,
because H0 followed by P1 is forbidden around N0.
Add it along the two existing outward edges at the next
known N0–H0 corner. Every optional old contact is included,
even to the first P0 or the octagon. There are 64 masks
for P0 and 16 for H0, with zero survivors. If a prescribed
new-corner pivot were already on a different selected
third face, the new chosen face would be a fourth face at
one vertex, so that row cannot represent the designated
sequence. This covers all possible identifications of
selected and unselected faces without conflating distinct
faces of the N0 link.

All mixed nonagons are therefore gone under the plain
at-most-two condition. For homogeneous N the proof under
the intermediate scope now applies literally: N1 low is
excluded by the two-H0 facial witness, N–N colors agree
from their common smaller flank and therefore cannot be
low N0–N0, homogeneous low N–O is excluded by the earlier
exact packet, and homogeneous low N–B is excluded by the
earlier cone bound. The old max-eight localization with
high N as proxy-high and then the isolated-nonagon finish
give the desired 8-, 16-, or 32-cycle. No planarity case
or non-polyhedral core is asserted beyond the stated
hypotheses.
