# Max-nine projective arbitrary truncations: arbitrary nonagon/nonagon pairs

**Theorem.** Let a finite simple connected cubic graph have a
polyhedral cellular embedding in the projective plane, with every
face of size five through nine. Replace any subset of its vertices
by truncation triangles. The resulting graph has a cycle of length
8, 16 or 32 if at each nonagon, independently, one of these
conditions holds:

* at most one neighbor has size at least seven;
* exactly two do, with at least one heptagon;
* exactly two do, in consecutive seats around the nonagon, with
  at least one octagon;
* exactly two do, both nonagons, anywhere in its link.

The last option is new. This is not the full at-most-two theorem;
it leaves nonconsecutive O/O and O/N together with the preceding
allowed choices. Exact finite checks are Python, not Lean.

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

## Completion of the full stated mixed-scope family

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
