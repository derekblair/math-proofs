# Unrestricted local reductions for projective partial truncations, face sizes 5–8

Let G be a finite simple connected cubic core with a polyhedral cellular
embedding in the real projective plane and face sizes 5,6,7,8. Mark any
vertices of G and replace each by a triangle whose three distinct
attachments receive the original edges. Suppose the resulting graph
has no 8-, 16- or 32-cycle. Write P_i,H_i,B_i,O_i for a face of degree
5,6,7,8 with i marks, respectively.

**Theorem.** With no adjacency restriction among octagons or heptagons,
P4, P5 and H3 cannot occur. Every B2 has two nonconsecutive marks,
and all four edges with exactly one marked endpoint have neighbors
in {B4,O3}. They form two pairs corresponding to the two marked
corners; each of the four neighbors has a cross adjacency to one of
the other pair. This is a necessary local reduction, not a resolution
of the unrestricted 5–8 case.

Use the exact face and edge palette in check.py. For a simple core
cycle with length d and m marks, its possible lifts include every
integer between d+m and d+2m, by independently choosing either path
between the distinct attachments in each marked triangle. By
polyhedrality, adjacent face disks meet just in their shared edge,
and their union has a simple boundary on which this interval test
gives the pair palette. The dual is a simple triangulation by
polyhedrality and cubicity; the list of cyclic edge neighbors on
any chosen face has distinct entries. Every consecutive pair makes
an actual triangular facet with the center. Two primal faces
sharing a vertex must also share an edge there, by cubicity.

## P4 and the unrestricted P5 wheel

P4 has neighbors only B4/O3, and all its allowed contacts have
exactly one marked endpoint. A pentagon with four marks has a doubly
marked edge, so this is impossible. P5 also has neighbors only
B4/O3, each along a double-marked edge. We exhaust the legal
incidence and marking possibilities in the selected six-face wheel.

The simple dual wheel S has a center of degree five and five ring
vertices in cyclic order. Deck labels 1…5 refer to those seats.
Its five center triangles are always actual dual facets. Apart from
them its induced skeleton contains k of the five possible diagonals,
where k ranges from zero through five. The regular neighborhood of
the connected S, capped with disks at its boundary components, is
a sphere or projective plane. This follows from Euler additivity as
the ambient surface has Euler characteristic one: capping cannot
decrease it, since each complementary surface has Euler
characteristic at most its number of boundary curves. The number of
outside region walks is therefore k+1 or k respectively, computed as
the capped-map face count minus the five fixed center facets. We do
not assume the original outside regions are disks or infer orientability
from incidence conditions; keeping any overcount only enlarges the
finite cover.

The k or k+1 outside walks together use the five ring edges once
and each diagonal twice. At any ring vertex consecutive incident
edges of S are different (S has degree at least three at all its
vertices), so the walks do not immediately reverse; each has length
at least three. We enumerate all cyclic walks using no more than the
edge capacities and no longer than total capacity minus three
per remaining walk, allowing repeats, identifying rotations and
reversal of an entire walk, and allowing multisets of walks.
Require that vertex link adjacencies from the outside walks plus
the fixed five center faces form one cycle at each ring vertex.
Every real embedded S satisfies all these constraints. This gives
57 outside incidence families.

For each family assign B4 or O3 to each seat, without symmetry
assumptions. In an actual primal patch each corner of the S
boundary walk supplies a possible gap path around that selected
face between two shared-edge endpoints. The five center triangles
are filled, and any triangular outside walk may also be filled
if it is an actual triangular facet. In a filled triangle, three
shared primal edges meet in one vertex. In every other walk each
gap path has positive length, because a zero gap would be a
shared corner of three selected faces and hence an actual facet.
A vertex with two selected face incidences is already an endpoint
of their paired shared edge, by cubicity. A vertex in only one
face belongs to its own gap path; one in three is a filled corner.
Thus there are no further identifications and every real local
patch is recovered by distributing the known nonshared length
at each face in all positive ordered gaps, including the possible
zero-gap list of a face with no outside seats. Each labeled
shared edge is placed once between its two specified occurrences.
This is the same geometric recipe as the earlier five-B4 wheel,
with no reliance on its four-seat witness to remove chord patterns.

All center vertices are marked. Enumerate every choice of marks
on other patch vertices subject to the face counts (4 for degree
7, 3 for degree 8). This is a relaxation; losing extrinsic
constraints cannot give a false exclusion. For every resulting
marked patch, an exact simple-cycle DFS finds a lift to 8, 16
or 32. Counts: 25,173 primal patch rows and 3,468,848 compatible
internal mark assignments, no survivor. Only the selected
faces, their induced dual incidences, and their own marks are
used. Earlier identical all-B4 geometry is given in
`Peter-EG-RP2-Partial-Truncations-Isolated-Pentagons.tar.gz`,
SHA256 `01cb1f81098c3814ca19ce18b8b60ab6fba41698f89a7160d85495be4d388ab8`.

## Unrestricted H3 elimination

The pair table forbids any doubly marked edge of H3, hence
its three marks alternate and all six contacts are mixed.
Only P1,B4,O3 are possible neighbors. P1 cannot meet either
B4 or O3. Therefore all six are P1 or all six are high
(B4/O3). All P1 is the already exact local wheel exclusion in
`Peter-EG-RP2-Partial-Truncations-No-Pentagon-Triple-Marks.tar.gz`,
SHA256 `ad5aef1d325a57ce0362d0873dac306a5784ba07f0e464066b55cf2105a0a3b4`.
That proof uses only the center and its six selected P1,
so an external octagon makes no difference.

For a high wheel, suppose a triple of consecutive seats has
no chord between its end seats. The four faces with H3 make
a disk: first glue one neighbor along its single center edge,
then each following one along its two consecutive edges of
the actual facial triangle with its predecessor and center.
There are no other shared edges or isolated shared vertices.
If k of these three are O3, the boundary length is 17+k.
The four faces have total mark incidence 15−k. Subtract
three marked endpoints on the center edges and between one
and three on the two chain edges (one of their known center
corners is marked and the other is unmarked; the other two
endpoints may be marked). This yields 9−k through 11−k
marks, and every resulting interval contains 32. The
endpoint subtraction is valid because at a vertex in two
faces it counts once, and a vertex in three (interior)
is subtracted once for each of the three shared edges.

Consequently all six distance-two chords of the six-ring
are present. The seven-vertex wheel plus all those chords
saturates the projective simple edge bound 3v−3=18, leaving
no additional edges. Its regular-neighborhood cap is not
a sphere since 18>3v−6; it is a cellular projective
triangulation because capped Euler is one and the edge
bound is attained. Its six ring edges each need an exterior
facial triangle in addition to the known center triangle.
In the square of the six-ring the only triangles are the
six consecutive triples and the two alternating triples.
Each consecutive triple uses two ring edges; each alternating
triple none. Exactly three consecutive triples are then
needed in the exterior, which requires six exterior triangles
(Euler, total twelve minus six center). At most the two
alternating triples can supplement them, leaving at most
five. A triangle cannot bound two distinct disk facets of
this skeleton (their closures would together be a closed
sphere, exhausting the connected surface). This is a
contradiction. This high-wheel logic does not use ring
degree labels except in the length calculation.

## Necessary conditions on B2

Again the pair table forbids any doubly marked edge on B2.
At each marked corner its two mixed neighbors are both P1
or both high B4/O3, because no P1–high contact is allowed.
The two pairs cannot have different types. Along the
shorter mark-to-mark arc of length two, the nearer mixed
edges are consecutive and their neighbors adjacent,
impossible. At distance three one ordinary edge lies
between the two nearer mixed edges. Across it its face W
meets both their neighbors. Its contact with the P1 is
ordinary: along the P1 this edge continues away from its
unique marked endpoint. The intersection of the tables
for ordinary B2 and P1 is only P0 or H0, neither of which
can meet B4 or O3. Thus the pair types agree.

When they are all P1, the earlier B2 exclusion (in the
all-P1/H3 companion cited above) applies. To identify the
only potential difference in its premises: at mark distance
three the ordinary intervening neighbor needed there is
indeed P0 or H0 by the same ordinary-contact reasoning.
At distance two the old proof uses no ordinary-neighbor
type at all: the first cross edge is the existing common
corner between mixed edges. All subsequent checks use
only B2 and its four P1 contacts, and in the contractible
triangle/four-cycle check only the lower bound five on
external degrees. Those hypotheses persist here.

Thus all mixed neighbors are high. If a neighbor x of
one pair misses both members y,z of the other pair,
select B2,y,z,x. The known facial triangle B2yz makes a
disk, and x glues along its unique edge to B2, no other
vertex contacts being possible. If k of x,y,z are O3,
the boundary has length 20+k and total selected mark
incidence 14−k. Subtract three mixed center endpoints
and either one or two marked endpoints on yz. Its mark
count is 9−k or 10−k, and its lift interval includes 32.
Hence every neighbor has a cross contact. This still
leaves rank-three and rank-four cross patterns, and in
contrast to the all-B4 case not every two-cross patch has
yet been excluded. No full 5–8 theorem is claimed.

## Replay scope

Run check.py, regions.py, patch.py in that order. The latter
two write regions.json and bad.json. They take exact integer
and finite graph steps; the covering/gluing arguments are
written, not Lean. This is a local reduction and makes no claim
of priority or resolution of unrestricted Erdős–Gyárfás.
