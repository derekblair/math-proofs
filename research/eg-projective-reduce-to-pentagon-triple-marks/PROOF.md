# Elimination of marked heptagons and hexagons in projective partial truncations

Let the core G be finite, simple, connected and cubic,
polyhedrally and cellularly embedded in the projective plane
with faces of sizes 5, 6 or 7. Replace any subset of its
vertices by triangles with three distinct attachments for
their original incident edges.

**Theorem.** If the result has no simple cycle of length
8, 16 or 32, then every mark occurs on **three pentagonal
faces** of the core. In particular, for any marking
in which no marked vertex lies on three pentagons, at
least one of those three cycle lengths occurs. This includes
arbitrary markings when the pentagon adjacency graph is
triangle-free, with arbitrary heptagon adjacency. The number
of marks, core size and edge-width are otherwise unrestricted.

This restricted-family result does not settle arbitrary
marks shared by three pentagons or the unrestricted
Erdős–Gyárfás conjecture. It uses the [published six-type reduction](../eg-projective-shared-pentagon-residual/PROOF.md)
and the companion archive
`Peter-EG-RP2-Shared-P1-Palette-Reduction.tar.gz`,
SHA-256
`b4c7d523abe1a6cc6dbb3956c059de5ac15ba99e30035b294c9ee8a6bbd47ef8`.
The zero-mark case is covered by the unmarked theorem
pinned in that companion.

## Set-up and patch facts

In the absence of 8,16,32, the companion proves that
the only surviving face types are P0,P1,H0,H3,B0,B2,
using P,H,B for sizes 5,6,7 and the subscript for the
mark count. Every marked vertex is in at least two P1.
An H3 alternates marks and has six distinct P1
neighbors along its edges. A B2 has two nonadjacent
marks, each with two mixed edges to P1; these four
P1 are distinct, with an edge in each pair at the
marked corner. Its ordinary edge neighbors are
P0,P1,H0. At a cubic primal vertex all three incident
faces are distinct and pairwise adjacent. Face
adjacencies are simple, by polyhedrality.

A core cycle of length d meeting m marks has simple
lifts of every integer length d+m through d+2m,
using either path between its two attachments in
each replacement triangle. The boundary of a disk
patch is simple; its length is the sum of face
degrees minus twice the number of internal shared
edges. Its mark count is the sum of face mark
incidences minus total marked endpoints over all
internal edges. This endpoint count subtracts once
at a boundary vertex in two selected faces and three
times at an interior vertex in three of them.

For an induced cyclic set of three or four dual
vertices, if the dual cycle is essential and not a
facial triangle, the union of the corresponding
primal disks is a band on that curve. Its gluing
edges in any selected disk are disjoint: if two
met at a primal vertex, the three relevant faces
would meet there, giving a chord for a four-cycle
(or a facial triangle for a triangle). By cubicity
and polyhedrality there are no other intersections.
The band is a Möbius band because its core is
essential in the projective plane, and its single
boundary is a simple core cycle. The same length
and mark formula applies. For a facial triangle,
the three disks form a disk instead. Appending a
dual leaf in either case glues a disk along one
edge and preserves a single simple boundary.

## B2: a dense cross pattern is necessary

Let a,b and c,d be the two P1 pairs of a B2.
They correspond to the two marked corners and
their marked pair edges. There is at least one
cross adjacency between the pairs. If the marks
have cyclic distance two on B2, the intervening
unmarked corner gives such an adjacency.
At distance three, there is one ordinary edge of
B2 between the two nearest mixed edges. Let W
be its neighbor, of type P0, P1 or H0. If the
two nearest P1 did not meet, these three
successive neighbors with B2 form a four-face
disk (two consecutive gluing edges per added
neighbor, no extra intersections). Its length
is (7+5+\deg W+5-10), and its mark count is
(2+m_W): subtract two marked endpoints at the
two mixed center edges, and no other marks,
because the shared chain edges of the P1 run
away from their respective sole marks. All three
variants (12,2),(12,3),(13,2) lift16. Thus the
cross edge is necessary in this case too.

If there is exactly one cross edge, the four
P1 induce a path. Its disk length is 14 and
it has two marks (one for each paired edge),
so it lifts16. Exactly two cross edges sharing
an endpoint give an induced triangle and leaf.
The triangle is facial or essential. To see
why it cannot be contractible nonfacial, lift
a supposed contractible triangle to the sphere,
where both sides are disks. For m interior
vertices and S edges from boundary to interior,
disk Euler gives (3m-S) interior-only edges.
Minimum degree at least five forces (m>=3)
(otherwise an interior vertex has degree at
most four; (m=0) is the facial case).
The planar bound gives (S>=6) on each
side. But for three degree-five boundary
vertices the two sides' attachment counts sum
to (3(5-2)=9), impossible. So the triangle-
plus-leaf patch has a single simple boundary
by the disk/Möbius rule, with length 12 and
two marks, lifting16.

Exactly two disjoint cross edges yield an
induced four-cycle on the P1. If it were
contractible, after lifting to the sphere
the two sides would again be disks. Each
has at least three interior vertices.
Zero interior would require a diagonal of
the induced cycle. One interior vertex
has degree at most four. With exactly two
interior vertices, each must have degree
five so must meet all four boundary vertices
and the other interior vertex, giving
eight attachments and one interior-only
edge. Disk Euler for this four-boundary
disk reads (E_{int}+S=3m+1=7) in that
case, a contradiction. For (m\ge3) the
same identity and planar bound yield
(S\ge7). The two sides' counts sum to
(4(5-2)=12), impossible. Thus the induced
four-cycle is essential, and its primal
Möbius band's simple boundary has length
12 and two marks, again lifting16.

In all these calculations the two within-pair
edges are mixed and the cross edges are
unmarked, since the two pairs have distinct
marks. This shows the only surviving
cross counts are three or four: together
with the B2 center the selected five dual
vertices give K5 minus one cross edge, or
K5, respectively.

## Exact B2 incidence and patch enumeration

Label the center 0, and its four P1
neighbors 1,2,3,4 in cyclic order, with
012 and 034 facial at the two marked
corners. For a chosen set of selected
dual faces, the regular neighborhood of
their induced dual graph S caps to
either the sphere or the projective
plane. Indeed capping its boundary
components gives Euler characteristic
at least one, because each component
of the ambient complement has Euler
characteristic at most its number of
boundary components. Thus if S has v
vertices and e edges, the number b of
regular-neighborhood boundary walks is
(e-v+1) or (e-v+2). This argument
also covers a noncellular embedding
in the ambient projective plane; the
unfilled regions do not have to be disks.
The two forced actual facets give
two of these walks.

The finite check enumerates all boundary
walks of the chosen S with correct
multiplicities: every edge is used twice,
every vertex link is a single cycle, and
the central link order is given. There
are no immediate reversals along a
walk, because the cyclic neighbor order
has distinct consecutive seats at
each vertex and degree at least three.
A walk therefore has length at least
three; maximum possible length is
(2e-3(b-1)). Repeated vertices and
edges in a boundary walk are explicitly
permitted. The four possible missing
cross edges are treated separately;
there is no appeal to dihedral
equivalence between different missing
edge distances. The output is 19
incidence families: 3 for K5 and
16 for K5 minus one edge.

For clarity, the primal patch construction
is common to this enumeration and the H3
one below. At any selected dual edge there
is a shared primal edge, with one endpoint
for each occurrence on a boundary walk
of the regular neighborhood. A boundary
walk may be an actual triangular facet
of the full dual; then all three endpoint
labels on that side coincide in one
primal vertex (filled triangle). In
any other walk, successive endpoints
are separated by a positive-length
nonshared path at their intervening
selected face. A zero gap there would
mean those two shared edges have a
common primal vertex, hence the three
faces around that cubic vertex form a
filled triangle. There are no other
endpoint identifications: a vertex in
one selected face is on its nonshared
path, one in two is the endpoint of
a shared edge, and one in three is a
filled triangle. This follows from
cubicity and polyhedrality. Thus all
actual patches occur by choosing which
triangular walks are filled and
composing the positive gaps at each face
to sum to its degree minus the number
of edges it shares with other selected
faces. The two forced triangular
facets are always filled. A primal
edge with both boundary incidences on
the same walk is handled using its two
separate positions.

For B2 the only marks in that whole
patch are the two corresponding to
012 and 034. They account for the B2's
two marks and for the sole mark in each
selected P1. The gap constraints leave
ten primal patches, two for K5 and
eight for K5 minus one edge. A simple
cycle DFS on each finds one of the
target lift intervals; none avoids.
This proves B2 impossible.

## H3 and its all-P1 wheel

For H3 label its six cyclic P1 neighbors
1 through 6, with H3 center 0. All six
triangles ((0,i,i+1)) (cyclic) are
actual filled facets; three alternating
ones correspond to primal marks and
the other three are unmarked. Every
selected P1 already shares three
edges (center and two cyclic neighbors),
so can have at most two chords, and
the projective edge bound gives at most
six chords overall in the seven-vertex
selected graph. All candidate chord
sets with these properties are
considered. For k chords, the regular
neighborhood has either (6+k) or
(7+k) boundary walks as in the capping
argument. After the six forced triangles,
the residual walks have total length
(6+2k), using each cyclic edge once
and each chord twice. Enumerate closed
nonbacktracking walks in the outer
graph under exactly these constraints
and require the cyclic link at every
vertex. This yields 339 incidence
families. Repeated vertices and edges
are permitted also here.

The same primal gap enumeration uses
nonshared budgets (2-j) for a P1 with
j selected chord neighbors. The H3 itself
has no outside corners or nonshared
edges. In every valid patch the
three known alternating marks exhaust
the entire patch's marks because each
P1 already meets exactly one. Only
one primal patch is possible among
all 339 incidence families: the
unchorded wheel, every outside P1
gap of length two. Exact cycle DFS
finds a target-length lift also there.
Hence H3 is impossible.

With both B2 and H3 absent, the
companion's six-type reduction leaves
each remaining mark on three P1 only.
This proves the theorem.

## Exact replay and scope

Run `bash check.sh` to regenerate
the two region inventory lists and
replay all primal patch cycles.
Graph completeness of the finite
enumerations is from the incidence
arguments above; the computations
do not assume a fullerene census.
All scripts use exact arithmetic.
The topology is written, not
Lean-verified. No claim is made that
three-pentagon marking patterns on
arbitrary pentagon adjacency graphs
are also excluded.
