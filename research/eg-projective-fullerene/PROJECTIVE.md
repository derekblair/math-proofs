# Projective fullerenes have an 8-cycle or a 16-cycle

**Theorem.** Every finite, simple, connected, cubic graph polyhedrally
and cellularly embedded in the projective plane with only pentagonal
and hexagonal faces contains a simple cycle of length 8 or 16. There
is no order, representativity beyond polyhedrality, or edge-width
hypothesis. This addresses only the stated class of maps, not the
unrestricted Erdős–Gyárfás conjecture.

Let D be the geometric dual. We use a simplicial triangulation
model: the polyhedral face-intersection axiom gives a simple dual,
and cubicity gives triangles. A triple of faces cannot give two
triangles on the same triple of dual vertices: the three pairwise
common primal edges would then all have the same two endpoints,
contrary to simplicity. Thus D is a simplicial triangulation.
Its vertices have degree 5 or 6. In what follows, P and H denote
its degree-5 and degree-6 vertices.

Assume there is no 8- or 16-cycle. Two adjacent pentagonal faces
give a simple 8-cycle by the disk gluing lemma in PROOF.md, so
P is independent. Euler gives exactly six P vertices: the sum of
(6-degree) over a closed triangulation is 6 times its Euler
characteristic. Thus there are exactly 30 P–H edges.

## Topological localization

Every nonfacial triangle of D is essential, meaning that its
embedded loop is noncontractible. To see this, lift the triangulation
to the orientation double cover, the sphere. The lift is still
simplicial: each edge and face has two copies, and choosing a lift
of one vertex determines uniquely the copy of an incident edge
or face. The lifted triangulation is connected, simple, and
maximal planar. Its geometric dual is a 3-connected cubic
spherical graph (the dual of a simple sphere triangulation on at
least four vertices is polyhedral). Its faces are lifts of
pentagons and hexagons, hence it is a spherical fullerene.

We use the spherical fullerene theorem of [Qi and Zhang](https://doi.org/10.1007/s10910-006-9185-7),
which gives cyclic edge-connectivity 5. A contractible nonfacial
dual triangle would lift to a nonfacial simple triangle on the
sphere. Each of its two closed triangular disks has connected
triangle-adjacency graph, since paths through the disk interior
can be taken transverse to edges and avoid vertices. Each such
component of the spherical primal graph has exactly three edges
leaving it. If it were a tree on n primal vertices, cubicity
would give 3 = 3n - 2(n-1), so n = 1, making the bounding dual
triangle facial. Neither side is therefore acyclic. This cyclic
3-edge cut contradicts the theorem.

If D has no essential triangle, every triangle is facial and
the general four-face closure in PROOF.md gives a contradiction.
Otherwise fix an essential triangle C. Two essential simple loops
in the projective plane cannot be disjoint, since their mod-two
intersection number is one (or cut along one to obtain a disk).
Consequently every nonfacial triangle of D shares a vertex with C.

Call a dual vertex near if it lies in the closed neighborhood
N[C], and far otherwise. Any triangle through a far vertex avoids
C, since the far vertex has no neighbors in C. Thus every
triangle through a far vertex is facial, and its cyclic link has
no chords. Each far H has at most three H neighbors: four
suffice by the six-seat lemma in PROOF.md for an induced
triangle-plus-leaf of four H, which gives a simple 16-cycle.
Independence of P implies each H has at most three P neighbors,
so the link of a far H alternates three H and three P.

## The far-to-near capacity

Suppose a far H vertex v has an H neighbor w. The two neighbors
of w in the link cycle of v are P and are common neighbors of
v and w. There can be no other common neighbor: that would give
a nonfacial triangle through v. If w had a third P neighbor,
it would be different from and nonadjacent to v, and the third
P neighbor of v is nonadjacent to w. These two P vertices are
distinct and nonadjacent to each other. They form with v,w
an induced P-H-H-P path, giving a simple 16-cycle by the disk
gluing lemma. Hence every such w has exactly two P neighbors,
and cannot be far. The same two P vertices must flank v in
the six-cycle link of w, because they lie on the two faces of
the dual edge vw. There is at most one link seat with those
two distinct cyclic neighbors, even if w's link has chords.
So any near H vertex supports at most one far H neighbor.

## Counting the neighborhood of C

For an outer vertex x outside C let r_x count its neighbors in
C, and let t_x count the facial triangles incident to x having
two vertices in C. Each of the three edges of C is incident
to two distinct triangular faces, both with their third vertex
outside C, so the sum of t_x is six. If r_x is 1 or 2, then
t_x is at most r_x-1, by simpliciality. If r_x is 3, then
t_x is at most two: all three facial incidences would form a
3-cycle of link edges inside the link cycle of x of degree
at least five. Thus t_x ≤ r_x-1 for each x in N(C) outside
C. The sum of r_x counts edges from C to outside, at most 12
because each vertex of C already has two of its at most six
neighbors on C. Therefore N(C) outside C has at most 12-6=6
vertices and N[C] has at most nine vertices.

## Defect contradiction

For H let its pentagon defect be three minus its number of P
neighbors, which is nonnegative by independence and the
six-cycle link. Writing h for the total number of H vertices,
the total defect is 3h-30. There are at least h-9 far H.
Each has three H neighbors. By the far-to-near capacity these
neighbors are distinct across all far H, and each has exactly
two P neighbors, hence contributes defect one. It follows that
3h-30 is at least 3(h-9)=3h-27, a contradiction.

The proof uses no enumeration of fullerenes. `check.py`
independently checks the finite link facts and arithmetic;
the embedding/topology and cited spherical theorem are not
Lean-verified.
