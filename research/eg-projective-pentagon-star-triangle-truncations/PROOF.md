# Partial truncations with pentagon components that are stars or triangles

**Theorem.** Let the core be a finite simple connected cubic
graph polyhedrally and cellularly embedded in the projective plane
with only pentagonal, hexagonal and heptagonal faces. Suppose the
adjacency graph on its pentagons contains no simple path on four
vertices (not necessarily induced). Mark any subset of core
vertices, replacing each by a triangle with distinct attachments
to its three original incident edges. The resulting graph has a
simple cycle of length 8, 16, or 32.

Equivalently, the allowed pentagon components are stars (including
isolated vertices) and isolated triangles. In an acyclic component
absence of a four-vertex path bounds the diameter by two, and if
there is a cycle, only a triangle is possible and no further vertex
can attach to it. In particular marked vertices may lie on two or
three pentagons. The heptagon adjacency graph, marks, order and
edge-width are otherwise unrestricted. This is a restricted-family
result, not the unrestricted Erdős–Gyárfás conjecture.

We use the verified six-type reduction in
`Peter-EG-RP2-Shared-P1-Palette-Reduction.tar.gz`,
SHA-256
`b4c7d523abe1a6cc6dbb3956c059de5ac15ba99e30035b294c9ee8a6bbd47ef8`.
It states that in the absence of the three target lengths the
only face states, with subscripts counting marks, are
P0,P1,H0,H3,B0,B2. Each H3 has all six adjacent faces P1;
each B2 has four mixed edges meeting four distinct P1 and
the other three edges meeting P0,P1,H0. Every mark occurs
on two or three P1, and if just two then the third face is
H3 or B2. The unmarked result used at the end is pinned
by that companion.

We also use two simple patch rules. A core cycle of length
d with m marked vertices lifts to every length between
d+m and d+2m via independent triangle paths. A facial
dual triangle gives a disk when its three corresponding
primal faces are glued around their common vertex; append
a dual leaf by gluing its disk along a single edge. For a
center face and three successive neighbors with no endpoint
chord, the four faces form a disk: each new neighbor glues
along the center edge and its edge to the preceding neighbor,
two consecutive edges of the previous boundary. No further
vertex intersections occur without edge contacts, by
cubicity/polyhedrality. The boundary length is total degrees
minus twice the internal edge count; marks are total marked
incidences minus the marked endpoints on internal edges,
counting with multiplicity.

## Every B2 forces a pentagon path on four vertices

On B2, the two marks are separated and each has a mixed pair
of edges adjoining two P1. Each of the two P1 pairs meets at
this corner, and the four pentagons are distinct (simple dual).
The shorter arc between the marks has length two or three.
At length two the nearest edges of the two pairs are consecutive
at the intervening unmarked vertex. Their adjoining pentagons
meet; this cross adjacency makes a simple four-vertex pentagon
path together with the two within-pair edges.

At length three there is one intervening unmarked edge, whose
neighbor W is P0, P1 or H0 by the companion reduction. Let a,b
be the two pentagons on the mixed edges immediately before
and after W. If a,b are adjacent they again provide the cross
edge giving a four-vertex path. If not, B2 plus consecutive
neighbors a,W,b gives the disk described above. Its core
boundary length is (7+5+\deg W+5-10), equal to 12 or 13.
There are (2+1+m_W+1=4+m_W) marked face incidences, minus
two from the mixed edges to B2. The two chain shared edges
are unmarked, since the unique mark of each of a,b is on its
far corner with B2, and on the chain edges the endpoints are
the unmarked vertex at B2 and the next vertex of its simple
pentagon boundary, different from its unique mark. Thus the
boundary has (2+m_W) marks. The three possibilities (12,2),
(12,3),(13,2) all lift to 16. Hence B2 cannot occur without
a pentagon path on four vertices.

H3 also cannot occur, since its six distinct P1 neighbors
form a simple six-cycle of pentagon adjacency by the meetings
at consecutive H3 corners. So the only possible marks are
on a triple of P1 pentagons, all sharing that one mark.
Such a triple is necessarily a triangle component of the
pentagon adjacency graph (an additional pentagon connected
to it would give a forbidden four-vertex path).

## The marked pentagon triangle cannot see a B0

Fix such a P1 triple a,b,c. All its other neighbors are H0
or B0 (the three pentagons form an isolated pentagon
component and H3,B2 are absent). At the unmarked endpoint
of the three pairwise shared edges, let the third faces
be A (for ab), B (for bc), C (for ca). These are pairwise
distinct: on each pentagon the two endpoint thirds occupy
the first and last of its three exterior edge slots, which
have distinct neighbors by dual simplicity. On a, b, c
the three exterior slots are ordered respectively
(A,M_a,C), (B,M_b,A), (C,M_c,B).

Suppose some B0 sees one of the P1. Any induced three-face
path of types B0,H0,P1 (any order) gives boundary (14,1)
and lifts16, as both nonpentagonal faces are unmarked.
Likewise B0,B0,P1 (15,1), B0,B0,H0 (16,0), and
P1,B0,P1 (13,2) with the two P1 not adjacent are forbidden.
In the last path their marks must be distinct, because
sharing a primal vertex would make the two pentagons
adjacent. It follows adjacent B0 share their H0- and
P1-neighbor sets, and adjacent B0 and P1 see the same H0.
Also all B0 neighbors of any P1 form a clique, and all
P1 neighbors of any B0 are pairwise adjacent. Thus a P1
touching a B0 component of order b sees exactly those b
B0 vertices and at most 3−b H0 (two of its five slots are
the other two P1). These are also the H0 neighbors of
the B0 component.

Each B0 sees at most two P0: three independent unmarked
P0 together with B0 would form an induced star giving
boundary 16. It sees only the present three P1 at most,
since all P1 seen are pairwise adjacent and this
pentagon triple is isolated. Its degree is therefore
at most ((b-1)+3+(3-b)+2=7); to achieve seven, each B0
has all three P1 and exactly 3−b H0. Each P1's exterior
slots are consequently the same three faces, namely
A,B,C. Their exterior-slot paths at a,b,c force all
three pairwise edges among A,B,C. The six selected
faces induce K6.

An embedded simple graph on v vertices and 3v−3 edges
in the projective plane is saturated and has triangular
disk faces in its given embedding: its spherical lift is
connected (otherwise each isomorphic component violates
the planar bound), with exactly the maximal planar edge
count. It triangulates the sphere, and the triangles
are paired and project injectively under the free deck
involution (a fixed triangle cannot have its three
vertices freely permuted, and identification of two
would project a loop). Apply this to K6. Every P1 has
degree five already, so any refinement of its K6 region
must avoid all three P vertices; only the possible
triangular region ABC could receive additional vertices.
Yet neither abc nor ABC can be complementary facial
triples in such a K6 triangulation: if both were faces,
the eight other triangles would be mixed, each using
one within-part edge, but the six within-part edges have
only one available incidence each after the two faces.
Here abc is facial, so ABC is not. No region can be
refined, contradicting the fact that A,B,C have
degrees at least six in the full dual. Thus B0 never
touches the marked P1 triple.

## Exact collapse of its hexagon exterior

Now A,B,C,M_a,M_b,M_c are all H0. Each exterior
triple is distinct within itself, with possible
identifications across the three lists. Consecutive
exterior slots at a P1 meet, so the edges of each
of (A,M_a,C), (B,M_b,A), (C,M_c,B) are forced.

Two triangle-plus-leaf obstructions apply to these
H0s, and indeed to any other H0:

1. The triple (a,b,A) is facial (the unmarked endpoint
   of ab), and similarly (b,c,B),(c,a,C). An H0 that
   sees exactly one of its three members makes a
   triangle-plus-leaf disk of boundary length
   (5+5+6+6-8=14) with one mark; the shared
   P1–P1 edge cancels one of the two initial mark
   incidences. It lifts to length 16. Hence every
   other H0 has either zero or at least two contacts
   with each unmarked endpoint triple.
2. For a fixed P1, either pair of consecutive H0
   neighbors in its exterior list makes a facial
   triangle together with that P1 (at an unmarked
   core corner). An H0 outside the list that sees
   exactly one of those two makes a triangle-plus-leaf
   boundary of length (5+3\cdot6-8=15) with one
   mark, lifting16. Hence its adjacency to all
   three members of the exterior list is identical.

Enumerate the aliases of the M's (each can be its
opposite A/B/C or one of up to three new names)
and possible relative edges of the at most six
distinct exterior H0. Require the two obstructions,
the forced path edges above, and total degree at
most six counting P1 contacts. This uses only the
selected exterior H0s: it does not assume anything
about unlisted H0 neighbors. The exact checker
leaves just five cases, using labels A=0,B=1,C=2:
```
(Ma,Mb,Mc) = (1,2,0)                    (three H0)
          or (1,3,3),(3,2,3),(3,3,0),
             (3,3,3)                   (four H0).
```
In every case the H0s form a clique. The first
would again give K6 with saturated P1 and no
eligible triangular region, already excluded.
In each of the others the selected dual subgraph
has seven vertices and eighteen edges (3 P1
edges, 9 P1–H0 contacts, and 6 H0 clique edges),
saturated on the projective plane. All region
faces are therefore triangular disks. The P1
have all their degrees, and exactly one H0 has
degree six already (the other three have degree
five), as the checker also confirms. Hence the
only possible triangular region admitting a
refinement is the face on the three unsaturated
H0, if it is even facial. Each of them needs
exactly one interior neighbor. A triangular disk
with one neighbor at each boundary vertex has a
single common apex: the facial third on each
edge is forced by its endpoints' unique
neighbor. The three resulting faces fill the
disk and the apex has degree three, impossible
in a dual minimum-degree-five map. Thus this
last pattern also cannot occur.

Therefore an avoidance candidate has no marks
at all, and the unmarked theorem finishes the
claimed arbitrary-mark class.

Run `python3 check.py` for the exact local
enumeration and numerical patch checks. The
geometric arguments are written, not Lean-verified.
