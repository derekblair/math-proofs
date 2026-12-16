# Long-face envelope for triangle-heavy projective quotients

Use the [two-free-U short-face lemma](PORTS.md), with its original
hypotheses (finite connected simple cubic polyhedral map of the
projective plane, avoiding C4, C8, C16). Use its notation T,f,I,J,B,m.
Thus T counts facial triangles after contraction, f counts free
unmarked vertices outside them, I counts triangle–pentagon edges,
J triangle–hexagon edges, B hexagons, and m long faces (degree≥9).
This packet assumes \(T\ge4,\ f\le2\). The sharper envelope rules
out all \(4\le T\le13\) at f=0 and \(4\le T\le10\) at f=1 or 2.
It does not assert that the first surviving profiles occur in an
actual map.

## Exact long budgets

Let \(E=\sum_{\mathrm{long}}(d-9)\), and let P count pentagons.
The exact Euler identity is \(P=6-3T+3m+E\).
Combining with the projective bipartite bound, without dropping E,
gives
\[
7m+3E\le 8T-20+2(I+B).
\]
Each pentagon meeting a triangle has its sole U free, so its shared
edge is necessarily the triangle's unique marked–marked edge.
Thus I≤min(T,2f); with any hexagon I=0. In that case f=2 and each
hexagon contains both free U. At most one hexagon contains a triangle
U: two such hexagons either share three U, or have distinct triangle
U and form a 10-cycle with four U, which lifts C16. A hexagon can meet a triangle without containing
its U. Accordingly distinguish \(K\), the number of external triangle-U
incidences on hexagons: \(K\le\min(1,J)\), whereas \(J\le B\).
Both counts are zero if B=0.

A long face of degree d containing j U satisfies \(2j\le d+f\)
by the disjoint marked-partner ports. In addition exclude any j
for which the direct cycle interval contains a target, or for
which \(j>f\) and attaching the triangle at one U gives a
target in size d+1 with j U. The latter removal is optional
for this envelope, and the runner omits it to keep the envelope
a simple upper bound. Thus the capacities at d=9,10,11 are
1,3,5 and all capacities satisfy \(j\le2d-17\). (For d≥12
use \(j\le(d+2)/2\).) The long faces need at least \(2T-K\)
triangle-U incidences. If B=0, each free U needs at least two
long incidences since at most one pentagon meets it. If B>0,
no pentagon contains free U, so exactly \(3f-2B\) additional
free incidences go to long faces. In particular
\[
2T-K + \begin{cases}2f & B=0,\\3f-2B & B>0\end{cases}
\ \le\sum_{\mathrm{long}}\max\{j:2j\le d+f,\ (d,j)
\text{ avoids the target intervals}\}\ \le m+2E.
\]

Let \(e_{LL}\) count edges between long faces in the dual.
Pairs of long neighbors at triangle corners give
\(3T-2(I+J)\le2e_{LL}\le\min(m(m-1),6m-6)\). The second bound
comes from simplicity and the planar upper bound on the sphere
lift; for m≥2 that lift has at least four vertices. If m≤2,
the earlier two-long-pair lemma also requires \(I+J\ge2T-2\).
Count the total \(9m+E\) of long-face degree incidences:
at least \(3T-I-J\) face triangles' edges,
at least \(5P-I\) pentagons' edges (pentagons cannot meet
hexagons), and \(3T-2(I+J)\) ends of long-long edges.
Consequently \(6m+4E\le9T-30+4I+3J\).
Finally, the triangle contacts of one long face are disjoint
boundary edges, so
\(\sum_{\mathrm{long}}\lfloor d/2\rfloor\ge3T-I-J\).
Every long face must have fewer edges than the total number of
faces because all its neighbors are distinct.

## First exact profiles and the T=12 obstruction

The integer replay enumerates nondecreasing degree partitions
of E within these budgets. There are no profiles for T=4..11
when f=0 and no profiles for T=4..10 when f is 1 or 2.
At f=0,T=12 there is precisely one degree multiset,
\(d=(10,10,10,10,10,10,12)\), with m=7, E=9, P=0. In this
profile T has exactly 36 long contacts, equal to half the
total long lengths. Every vertex on each long face therefore
lies at an endpoint of a triangle contact. It follows that
the first quotient is partitioned by its twelve disjoint
facial triangles.

Contract those twelve triangles once more. The resulting graph
is simple: a parallel pair would lift within the first quotient
to a C4 with at most two U, excluded by original C8 (each
triangle has just one U). All the original arguments for
preserving polyhedrality under contraction apply: faces touch
triangles along single edges, and if two faces get a common
point from contracting a triangle, they already shared the
external edge at the triangle corner. Every remaining face
retains a simple boundary (its original length here is at least
ten and it loses exactly half its edges). The resulting cubic
polyhedral projective map therefore has face lengths (5^6,6).
Its dual would be a simple triangulation on seven vertices of
degrees (5^6,6). It must be K7 minus a matching on the six
degree-five vertices: the complement degree sequence has six
ones and one zero.

The six apex neighbors induce the octahedral graph, with eight
possible non-apex triangular triples (choose one vertex from
each opposite pair). A manifold apex link must be a 6-cycle,
so exactly six faces use the apex and exactly six of the eight
remaining triples are used. The two omitted triples must be
edge-disjoint: otherwise their common edge would have no
remaining non-apex triple and could acquire at most one apex
face. An edge belongs to the apex link exactly when it is in
one omitted triple, since each octahedral edge belongs to
two possible non-apex triples. Thus the link is the union of
two edge-disjoint 3-cycles, not a simple 6-cycle. This rules
out the triangulation. As an independent exact control, of
the twenty candidate triples in the full graph, exactly four
selections of twelve cover every edge twice; in each the
apex link is two disjoint triangles.

## T=13 and no free U

At f=0,T=13 the exact degree multisets are
\[
 (9,10^5,11^2),\qquad (10^7,11).
\]
Both have m=8,E=9,P=0 and no hexagons in the first quotient.
It has \(2(13+8-1)=40\) vertices by cubic Euler, 39 of them
on disjoint triangular faces. Every degree-d long face has
exactly two boundary vertices for each triangle it touches,
since that intersection is one edge, and their contacts are
disjoint. Thus d is odd iff that face contains the unique
outside vertex. It lies on three distinct faces, so there
are exactly three odd degrees. This eliminates (10^7,11).
For the other multiset, contracting all triangles leaves
face lengths \(\lceil d/2\rceil\), namely six pentagons and
two hexagons. Here second contraction also preserves
simplicity: two edges from a triangle to the lone outside
vertex would produce a C4 with at most one U in the first
quotient (the outside vertex is marked since f=0). The case
of two edges between triangles was already excluded. The
same disk-shrink argument gives a polyhedral map.

Its dual would be a simple triangulation on eight vertices
of degrees (5^6,6^2). The graph complement has degrees
(2^6,1^2), and so is one path between the two degree-one
vertices plus disjoint cycles. Up to relabeling the only
choices consist of a path on 2 vertices with C6 or C3+C3;
a path on 3 with C5; a path on 4 with C4; a path on 5 with
C3; or a path on all 8 vertices. Each graph has 18 or 20
candidate triangular triples. The replay tests all sets of
fourteen triples, and none covers every edge twice, ruling
out this triangulation even before testing vertex links.
A valid triangulation cannot have duplicate face triples:
their simple boundaries would coincide and together their
disks would fill an embedded sphere in the projective plane.

The topology is written, not Lean formalized. The arithmetic
and literal seven/eight-vertex checks replay with Python.
