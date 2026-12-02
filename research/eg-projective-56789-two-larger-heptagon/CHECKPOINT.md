# Max-nine projective truncations, two large neighbors: exact necessary reductions

Scope: finite simple connected cubic core polyhedrally and cellularly embedded
in the projective plane, all face sizes 5–9, then truncate arbitrary vertices
into triangles. Suppose no lifted cycle of length 8, 16 or 32. Assume at most
two neighbors of size at least seven at every nonagon. Then:

1. A pentagon has zero or one marked corner.
2. A hexagon cannot have three marked corners.
3. A heptagon cannot have two marked corners.

No full two-large-neighbor closure claimed. The surviving four-face
patches are local necessary configurations, not embedded graph
counterexamples. This is exact Python/C++ backed, not Lean formalized.

## Geometry and palettes

Write P/H/B/O/N for degrees 5/6/7/8/9 and use mark counts as subscripts.
For a core simple cycle of length d with m marked vertices, the lift
length set is the full integer interval [d+m,d+2m]. A face-cycle must
avoid the three lengths. For adjacent faces (d,i),(e,j) with t marked
edge endpoints, their union perimeter is a simple cycle with data
(d+e-2,i+j-t). This follows from polyhedrality: their facial cycles
intersect precisely in their common edge. These yield the pair table
in the preceding one-larger-neighbor packet (its N8 and N9 exclusion
did not use any restriction on larger adjacency). N8 exclusion used
only the overfull K4/K3 parity chord skeleton, and N9 has no pair.

For any finite selected-face induced dual skeleton the capped regular
neighborhood is a sphere or projective plane: cap Euler is at least
ambient Euler, by additivity and the fact that complementary surfaces
have Euler characteristic at most their boundary count. Its rotation
boundary walks consume each skeleton edge twice and each degree-three
vertex angle once; the wheel code also enforces the selected link
cycles at higher degree. Enumerating capped walks with these conditions
can overcount but includes every actual one. Every filled walk is an
actual selected dual triangle; then its three primal shared edges
meet at one vertex. Along a nonfilled walk, each corner is a positive
gap path on the corresponding selected primal face. A zero gap would
make the triple an actual dual triangle. A common primal corner of
two faces necessarily belongs to their unique shared edge by cubicity;
a common corner of three is exactly a filled walk. Thus independent
positive gap compositions recover the actual primal patch without
unknown identifications. Enumerations choose arbitrary marks on the
patch subject only to the stated constraints and exact face counts,
and test all its simple cycles.

## Pentagons

The only face-paletted types are P0/P1/P4/P5. Every neighbor of P4/P5
belongs to B4/O3/N2/N3. The three consecutive double seats on P4 all
require N3; the other two may be any of the four types. In a selected
pentagon wheel the five center triangles are known facial, the five
rim-neighbor adjacencies are actual, and any rim N already has the two
distinct flanking faces both large. So no additional selected chord
can touch N. In P4 this rules out all chords (the remaining two
rim faces are consecutive). For P5, arbitrary chords between non-N
seats remain covered. The five center corners are all marked for P5;
for P4 exactly the corner shared by seats 5 and 1 is unmarked (rotate
the actual pentagon to enforce this). In particular center marks
are prescribed by vertex identities, not by a face-wide inference
in the binary. C++ exhausts all distinct simple-cycle length/vertex-set
pairs with length at most 32. It yields P4: 16 patch rows, 107,377
mark assignments, zero; P5: 56,315 rows, 9,350,444 mark assignments,
zero. There is no pair-palette filtering on rim contacts, only the
exact center marks and selected perimeters; this is deliberately a
relaxation.

## Doubled H3/B2 central contacts

Only N3 permits such double contacts after N8 is gone. The two third
faces at the endpoints are distinct: every edge of the simple dual
triangulation is incident to two triangles, and if both had the same
three vertices their disks together would exhaust the surface.
Each third face touches the center H3/B2 along a marked endpoint, so
it is P1, B4, O3, N2 or N3. N3 cannot meet P1, leaving just four
large candidates. Select the induced four-face diamond, allowing its
missing edge as optional. Two dual facets are known filled along the
double edge; remaining triangular walks may be filled or not.
For the diamond or K4 each skeleton seat degree is two or three.
The rotation region generator considers every allowable capped walk
multiset and the same exact gap realizations as for the wheel.
Mark the two known central edge endpoints, prescribe face counts,
filter by permitted pair perimeters, and test all simple patch
cycles. H3 diamond: 17,156 mark assignments, 24 survivors; B2
diamond: 7,385 assignments, 12 survivors. All 300,610 K4 assignments
are excluded. Every survivor has N2 flanks, neither flanking H3/B2
edge double, and exactly one double edge between N3 and a flank.
Rows for both reflected possibilities are in the replay.


### Complete elimination of doubles

For B2, that unique three-nonagon diamond gives three larger neighbors
to N3 (the heptagon B2 and both N2s), immediately forbidden. For H3, the
third face S at the far corner of the double N3–N2 edge has degree at
most six: it sees N3, which already has both N2 flanks. It is not one
of the two other selected faces, by the known double-edge facets and
the exact diamond incidences. Since P4/P5 are gone and it sees both
N3 and N2 at a marked corner, S is H3 or H4. Extend the known marked
diamond by its face. The two contacts to N3 and the saturated-rung
N2 are the two existing outward edges at the far endpoint (one on
each face); each of the other two old faces may or may not share a
single edge. For each such extra contact choose its edge among old
boundary edges, order and orient all contacts cyclically, and distribute
the unshared length 6 minus contact count as positive gaps, except
consecutive contacts with common endpoint (zero gap). By polyhedrality
and cubicity no vertex of S otherwise coincides with any old face
vertex; a corner in two selected faces belongs to their shared edge.
Consequently this reconstruction covers every actual extension.
The checker enumerates all compatible new mark masks (664 for H3,
48 for H4, counting local labels) and finds a target every time.

### Alternating H3

With doubles excluded its marks alternate and every neighboring
face belongs to P1/B4/O3/N2/N3. At each consecutive pair, actual dual
adjacency forces the same class P1 or high (everything else), since
P1 cannot contact any high on this list. The all-P1 exact max-eight
argument uses only these seven faces and external minimum degree
five, so applies. The same max-eight argument when all neighbors
are high and there are no nonagons uses just the B4/O3 local witness
and projective dual edge bound.

If a nonagon occurs, every cyclic three-seat window starting or
ending with a nonagon has no end-seat chord, because that nonagon
already uses both its high rim flanks. The induced four-face diamond
is thus precisely a wheel sector, with its two triangles being actual
dual facets. Check all positive gaps and all mark masks with prescribed
alternating H3 center. The output records the three high types, which
near rung corner is marked, and the two rung endpoint totals for every
survivor. It excludes N3 everywhere, since every N3 would be endpoint
of a tested window. Reflection and drop of N3 yield 12 edge-word states.
The two far rung endpoints on an N2 are distinct: its rim contacts
have the H3 contact between them on one side and the six remaining
link seats on the other, so they are nonconsecutive. Its center edge
has exactly one mark; hence it cannot have marks at both its far rung
ends. The independent six-window enumeration assumes only these
necessary states and the near-rung alternation. It gives two rows:
all N2 with alternate far marks, in either phase. In this wheel no
chords at all are possible. Take the center and four consecutive
rim faces; they form a disk, grown by a single edge then by three
two-edge paths at actual corner facets, with no extra contacts.
Its boundary length is 28. There are 11 mark incidences in the five
faces, minus four mixed spoke endpoints and the mark totals on the
three intervening rungs. Choose the four-seat window so these rungs
sum to 3 or 4 (all totals 1, or alternating 0 and 2). This gives
m=4 or 3 and a 32 lift.

### Nonconsecutive B2

At a marked corner the two mixed flanks are either both P1 or
both high B4/O3/N2/N3. These classes cannot differ at the two marked
corners. If the shorter B2 arc between marks has length two, the
two nearest mixed flank faces touch, forbidden in different classes.
If the arc has length three, the intervening ordinary neighbor
shares an ordinary edge with the P1 (its mark is on the other
endpoint of its B2 edge), hence is P0/H0 by the ordinary pair-table
intersection. Neither P0 nor H0 can touch the opposite high flank.
The all-P1 or all-high without-N cases now follow the prior exact
max-eight palette; those arguments only use selected high types
and minimum exterior degree five, not maximum degree.

In an all-high config with a nonagon, that nonagon already has B2
and its actual marked corner's high mate as two large neighbors.
It misses both faces of the opposite pair. Thus B2 with the opposite
pair forms a known facial-triangle disk and the initial nonagon
attaches as an induced leaf. The boundary has d=7+|A|+|B|+9−8,
m=2+m_A+m_B+m_N−3−t where t is the mark count (1 or 2) of the
opposite pair shared edge; the three B2 spokes are mixed and
the two opposite pair spokes and rung share their known marked
vertex. The exact arithmetic yields 32 except if A,B,N are N3
and t=1. In that exception repeat with A as leaf, forcing the
initial leaf's high mate also N3 and both pair rungs mixed. At the
far unmarked endpoint of either rung the actual third face S is
small (both Ns already have their larger-neighbor quota saturated),
and by the pair table after P4/P5/H3 elimination it is H4.
Consider N3,N3,B2,H4 with two known filled facets and the two
known rung endpoints marked/unmarked, and the B2 spoke ends mixed.
Enumerate the same exact diamond/K4 patch cover. There are 700
allowed diamond masks, all hit, and no allowed K4 mask.

## Strict max-nine family closure, two large contacts if one is a heptagon

**Theorem.** Under the same projective-polyhedral, max-nine and arbitrary
marking premises, the truncation has an 8-, 16- or 32-cycle if each
nonagon has either at most one neighbor of size at least seven
(no restriction on that neighbor), or exactly two such neighbors
and at least one is a heptagon.

The preceding local exclusions hold since the at-most-two bound
is present. Use the same low/high labels and general reductions as
the previous one-larger-neighbor closure. In particular a small
neighbor of N is low P0/P1/H0 or high H4, and the classes do not
touch. A heptagon neighbor is low B0 or high B3/B4, and none of
these joins the opposite class of small neighbors. When N has
two larger seats, if consecutive there is one contiguous small
run; otherwise its heptagon flanks both small runs and forces
them to agree with its own color. In either case all the small
neighbors have the same color, agreeing with the heptagon.
A low N has type N0 or N1, and N1 cannot meet B0 in the pair table.
Hence the sole new case is low N0 with two larger seats including B0.

The B0 seat of N0 has at least one smaller flank (at most one
other larger seat). This flank is P0: if H0 or P1, the three faces
at the known corner form a disk with simple perimeter d=16,m=0
or d=15,m=1, respectively.
Let p be the number of P0 among the seven smaller seats. These
P0 are independent (a P0–P0 pair perimeter would give 8).
Every P0 sees every non-P0 small neighbor of N0: otherwise the
induced three-face path with center N0 gives either d=16,m=0
or d=15,m=1. Indeed the leaf faces are disjoint by polyhedrality
and cubicity if not adjacent; gluing to the center then gives a
simple disk perimeter. The known flank P0 sees N0 and B0, so by
degree five it gives 1+1+(7−p)≤5 and thus p≥4. Independence in
the one or two paths with total seven seats gives p≤4 (with two
paths one length is even and the other odd). Hence p=4.
Select the seven small neighbors. The four P0 and three others
form a K4,3 subgraph, and N0 is adjacent to all seven vertices.
This is impossible in the projective plane. The capped embedding
of this K4,3 cannot be spherical (12>2·7−4), so is projective.
Euler with bipartite minimum facial walk length four (and no
immediate reversal at vertices of degree at least three) forces
every region quadrangular. Capping did not change Euler:
each genuine complementary component attains Euler equal to
its boundary count, hence is a disk. N0 lies in one of those
disk faces and can only be joined to vertices on its boundary,
at most four. This contradicts seven. The seat relaxation is
independently enumerated in the replay.

Thus no low N has two larger contacts. Independently every
N–N edge still joins equally colored N: at least one actual
third face around the edge is small, because the two flanks are
distinct and either N endpoint has at most one larger neighbor
other than this partner. The small face is common to both N
endpoints, and forces both homogeneous small colors to agree.
Every N also agrees with any heptagon it meets by the same
flank logic. Therefore the remaining low-N B/N/O cases are
exactly the one-larger-neighbor proof: B0 uses the one-large
degree bound, N–N cannot join low on either side, and low N–O
uses the original exact K4 patch. All high N are proxy-high
and low N lose their larger contacts, so the imported max-eight
localization eliminates high and octagons, and the imported
isolated-N finish applies. This condition is strictly weaker
than the previous at-most-one larger-neighbor condition.
