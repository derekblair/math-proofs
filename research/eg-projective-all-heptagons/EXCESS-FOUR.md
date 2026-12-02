# Four units of facial excess, and independent heptagons

**Theorem.** Let G be a finite simple connected cubic graph
polyhedrally and cellularly embedded in the projective plane,
with face sizes at least five. If its total facial excess
`R = sum_{d>=7}(d-6)` is at most four, then G has a simple cycle
of length 8 or 16. The conclusion also holds for **any number**
of heptagons if all other faces are pentagons or hexagons and no
two heptagons share an edge. There is no order or edge-width
restriction. This is not the unrestricted Erdős–Gyárfás conjecture.

Earlier cases R<=3 are included in the supporting proof files.
The paper of [Culus](https://arxiv.org/abs/2610.26403) allows
unrestricted face sizes but assumes face-width at least 3 and
edge-width at least 48, with a conclusion of lengths 4 through
128 restricted to powers of two. The present results use a facial
hypothesis instead and yield length 8 or 16. No priority is claimed.

Assume absence of 8 and 16. Use the simplicial dual and notation
P,H,B for degree five, degree six, and larger vertices. At R=4
there are ten P, independent by the adjacent-pentagon 8-cycle.
An octagon already gives 8, so the remaining possibilities are
one decagon, a nonagon and a heptagon, or four heptagons.

We use the arc/rung collar construction and dual-neighborhood
support argument in FOUNDATION.md. In particular an all-small
contractible nonfacial triangle is impossible. Given an essential
triangle C, a vertex is near if in N[C], otherwise far. We may
take near empty if there is no essential triangle. Near count
is at most `9+sum_{v in C}(deg(v)-6)`, with outer-near meaning
near but not on C and having a bound three smaller. An H is clean
when touching no large vertex and dirty otherwise. Each far clean
H has three H supports, all distinct across those H. Supports
are outer-near or dirty and each has exactly two P neighbors.
Each H has at most three P neighbors. A dirty H with no P is
sterile and cannot be a support.

## Decagon

A decagon cannot have two P neighbors, since they would give an
induced three-face path of boundary length `10+5+5-4=16`.
Thus it has at least nine H neighbors and there are consecutive
H in its cyclic link. Those two and the decagon are a facial
dual triangle and give a three-face disk boundary of length
`10+6+6-6=16`.

## Nonagon and heptagon

Write A for the nonagon and B for the heptagon. If A sees a P,
then every H neighbor of A also sees that P; otherwise we have
an induced three-face path yielding `9+5+6-4=16`. There are
at least four H neighbors of A, since at most four independent
P fit in a nine-cycle and there is only one other large vertex.
With five H this contradicts the degree of that P. With exactly
four H, A must have four P and one B neighbor, and all four of
those P see all four H. This embeds K_{4,4}, impossible by the
bipartite projective-plane bound `E<=2V-2`. This Euler bound
applies here also to noncellular embeddings: cap the boundary
components of a regular neighborhood, yielding a closed surface
of Euler characteristic at least one and facial walks of length
at least four, since the complete bipartite subgraph has no
loops, parallel edges, or bridges.

Thus A sees no P. An H neighbor of A touching a P would give the same
induced three-face path, so every H neighbor of A is sterile.
A and B cannot be adjacent: the facial thirds on their edge
would be H (A is P-free), giving a three-face facial-triangle
boundary `9+7+6-6=16`.

No essential C contains B. Such C would omit A by nonadjacency,
and might have at most ten near vertices and at most seven outer
near. Its near set includes B. Any far dirty H touches A and
is sterile. Thus the number of H with any P neighbor would
be at most nine near plus two far clean from the outer seats.
But B has at most two P neighbors (a heptagon with three
independent P neighbors gives a forbidden four-face star), so
at least 48 P–H edges require sixteen H with P.

We also rule out a contractible nonfacial triangle C through B.
It cannot contain A. Type (7,6,6) is excluded by the mixed collar
argument in TWO-HEPTAGONS.md; the only other type is (7,6,5)
by independence of P. Both collars have length six. The actual
triangular disk has maximal interior plane graph. As in the
foundation, its outer triangle is a strictly inner contractible
nonfacial triangle (three interior vertices would have degree
sum 12<15), so it contains A. In particular A is strictly
inside C's disk. The nine distinct neighbors of A are sterile
H. At most one lies on C, since A sees neither B nor the P on
C. At most three of these interior neighbors see B, because
each internal attachment from B enters the triangular outer
face of the maximal interior graph. Hence some interior H
neighbor of A sees no B or P. Its other five neighbors are H.

Such an H must lie on an essential triangle. To verify the
last fact in general if no 16-cycle, label five consecutive H
neighbors 0,1,2,3,4 in its six-seat link. The triples 013,
124, 023 and 134 would give a four-H disk of boundary 16
unless there is respectively a chord in each of the pairs
`{03,13}, {14,24}, {02,03}, {13,14}`. If 03 is absent,
02 and 13 must occur and cross; if 14 is absent, 13 and 24
cross. Otherwise 03 and 14 cross. The two crossing chords
give two nonfacial triangles sharing only their central H
and meeting transversely there (alternating incident edges).
Their mod-two intersection is one; hence both are essential.
But an essential triangle cannot pass through a vertex strictly
inside a triangular disk: its other vertices must be in the
disk closure, and any edge between two boundary vertices is a
boundary edge by simplicity. This contradiction rules out C.

B now has a chordless link with no A neighbors. It is P-free:
if it had a P seat, there are four seats at cyclic distance at
least two from it, at most one other P, hence an adjacent H
pair not adjacent to the P. That gives a facial triangle plus
leaf of boundary 16. The all-H B link then makes every H
neighbor sterile by the propagation lemma in EXCESS-THREE.md.
All 50 P–H edges require at least seventeen clean H. If an
essential triangle omits A, it also omits B and provides at
most nine near plus two far clean H. If it contains A, it
has at most twelve near vertices and at most nine outer near
supports, at most fifteen clean H. With no essential triangle
there are no possible supports. All cases contradict seventeen.

## Four heptagons: no contractible separators

In any number of heptagons, each has at most two P neighbors
by the forbidden heptagon-with-three-P star. Adjacent heptagons
have identical H-neighbor sets: an H seeing exactly one would
give a three-face path of boundary `7+7+6-4=16`. Therefore a
connected component of the graph induced by heptagons has a
common H-neighbor set.

If a contractible nonfacial triangle exists, choose one whose
actual triangular disk is inclusion-minimal. Its collar has
length at least seven because length six gives a strictly
inner nonfacial triangle (maximal interior, as above).
All-small and (7,6,6) boundaries are already excluded by the
collar rules; (7,6,5) gives length six. Thus at least two
boundary vertices are heptagons.

If there are three boundary heptagons, an interior H touching
any of them sees all three, splitting the disk into three
triangular subdisks. Minimality would make all three facial,
giving the interior H degree three, impossible. If an
interior heptagon sees a boundary heptagon, it shares the
boundary's H neighbors; its H neighbors can only be within
the disk closure, where there are none adjacent to the
boundary. This contradicts degree seven, at most three
heptagon neighbors and at most two P neighbors. Thus each
boundary vertex has only P attachments to the interior.
Independence of P allows at most one interior seat per
boundary vertex, contradicting width at least seven.

If there are two boundary heptagons, an interior H seeing
either sees both, and must be the unique facial third vertex
of their common boundary edge on the disk side. Otherwise it
would give a strictly smaller nonfacial triangular disk.
If any interior heptagon attaches to a boundary heptagon, its
H neighbors are inside the disk closure and common to the
component. Hence this common set has at most two H, namely
the at most one boundary H and the at most one interior H
touching the boundary. The degree-seven and at-most-two-P
conditions then force every heptagon of the component to have
at least three heptagon neighbors; with four total, they form
K4. Both interior heptagons would then see both boundary
heptagons, and both must be the unique facial third of that
edge on the disk side, contradiction by minimality. Thus no
interior heptagon attaches to either boundary heptagon.
With at most one shared interior H and with independent P,
each of the two boundary heptagons has at most three interior
seats. The exact collar table in EXCESS-THREE.md handles both
(7,7,5) and (7,7,6) with these seat limits, giving 8. Therefore
all nonfacial triangles are essential.

## Independent heptagons: Möbius patch and degree cap

The following argument works for any number of independent
heptagons. In that setting the minimal separator reasoning
immediately excludes all contractible nonfacial triangles:
there cannot be two boundary heptagons, while the all-small,
(7,6,6) and (7,6,5) types were ruled out above.

A nonfacial essential dual triangle can replace a facial
triangle in the triangle-plus-leaf patch rule. Its three
primal face disks glue cyclically along three edges. The two
gluing edges within each disk are disjoint: if they met, the
three faces would meet at a primal vertex, making the dual
triangle facial. There are no other intersections by
polyhedrality and cubicity. The glued surface is a band
whose core represents the dual triangle; since this curve is
essential in RP² the band is Möbius, with a single simple
boundary. For example, choose disjoint arcs from face
centers to midpoints of edges within each disk; they realize
the core curve and a regular band. Gluing a leaf face
along the sole common edge keeps a single simple boundary.
Its length is the sum of the four degrees minus eight, as
for the facial triangle.

Consider a heptagon having no heptagon neighbors and such that
every nonfacial triangle through it is essential. Its seven-seat
link has only H and at most two P. For chord pairs with four
distinct endpoints, their endpoints must alternate in cyclic
order: the two triangles have exactly one common vertex, and
their mod-two intersection equals one, so the edges cross
transversely there in the surface sense (not as a drawing
intersection between edge interiors). Every P seat can see at
most four other seats because it already sees the heptagon
center. No two P are adjacent. Exact enumeration in check.py
shows that with these restrictions and at least one P seat,
some H,H,P triple induces exactly one edge. Together with the
center it forms a triangle-plus-leaf patch; the triangle is
facial or essential, and the resulting simple boundary is
`7+6+6+5-8=16`. Thus the heptagon is P-free. All its seven
neighbors are H and become sterile by propagation.

For independent heptagons this applies to each. With at
least two heptagons, there are at least 40 P–H edges by Euler,
all incident to clean H, requiring at least fourteen clean H.
An essential triangle includes at most one heptagon and hence
has at most ten near vertices and at most seven outer-near
supports. Sterile H are ineligible, giving at most twelve
clean H overall. If there is no essential triangle there
are no supports. Either case contradicts fourteen. The cases
of zero or one heptagon follow from FOUNDATION.md.

## Four heptagons: no adjacency

It remains to exclude an adjacent heptagon component. Such a
component must give a nonfacial triangle (B1,B2,H). For common
H-neighbor count at least three this is immediate from the two
facial triangles of any B1B2 edge. If the count is smaller,
each heptagon must have at least three heptagon neighbors by
the bounds above; thus all four form K4 with exactly two
common H. If every BBH triangle with those two H were facial,
the three heptagon seats in the cyclic link of each heptagon
would each have to be flanked by the same two H seats.
This is impossible (each seat has only two cyclic neighbors).
So in all cases there is a nonfacial triangle of the specified
type, necessarily essential. Fix it as C.

All heptagons in that component are near, since they see the H
on C. All their H neighbors are near, since these also see
B1 and B2. There are at most eleven near vertices. An outer
heptagon on an essential triangle is near because its triangle
meets C; it has at least three near neighbors (a C neighbor
and two facial thirds of their edge), hence at most four far
H neighbors. A chordless outer heptagon with at most one
heptagon neighbor is P-free by the link check of EXCESS-THREE.md;
its H are a contiguous six-seat path or seven-seat cycle and
become sterile by propagation. Isolated outer heptagons are
P-free in any event by the Möbius link check above.

Use the defect count over all H other than the sterile dirty
ones, so if their number is h', the total is `3h' - (# P–H)`.
Each far clean H uses three distinct supports of defect one.
Hence the number of P–H edges is at most three times the sum
of the upper bounds on the near H and on the far nonsterile
dirty H. There are at least 42 P–H edges, since each of the
four heptagons sees at most two P.

If the component of C has size at least three, there are at
most eight near H and at most four far nonsterile dirty H
from the at most one other B, giving at most 36 P–H edges.
If the component has size two and the remaining heptagons
are adjacent, their common H-neighbor set produces at most
four far nonsterile dirty H if either belongs to an essential
triangle, and at most eight H are near in that case since at
least three heptagons are near. Again the bound is 36. If
neither belongs to an essential triangle, both have chordless
links and sterile neighbors, giving at most nine near H and
no nonsterile far dirty H, an even smaller bound.

Finally, if the component has size two and the two other
heptagons are isolated, both isolated heptagons are P-free
by the Möbius check. Thus at least 46 P–H edges are required.
If k of those two heptagons belong to essential triangles,
at most `9-k` H are near and at most `4k` far nonsterile
dirty H exist (inactive isolated B have sterile neighbors).
Then P–H is at most `3(9+3k)<=45`, contradiction. These
cases exhaust adjacency. The independent heptagon result
therefore closes the four-heptagon case.

All finite claims are checked with exact Python; surface
arguments are written proofs, not Lean-verified.
