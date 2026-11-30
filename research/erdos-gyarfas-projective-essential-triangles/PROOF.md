# Dyadic cycles in cyclically four-edge-connected 5/6/7 projective cubic maps

**Theorem.** Let G be a finite, connected, simple, cyclically four-edge-connected cubic graph of girth at least five, polyhedrally cellularly embedded in the real projective plane, with every face of length five, six or seven. Then G contains a simple cycle of length 8, 16 or 32, with no lower bound on the edge-width. More precisely, if there is no C8 or C16, then G has at most 46 vertices and its embedded graph has edge-width at most 8.

Here cyclically four-edge-connected means that deleting fewer than four edges cannot separate two subgraphs each containing a cycle. Polyhedral means simple facial boundaries and intersections of distinct closed faces only in an empty set, a single vertex or a single edge. Edge-width means the length of a shortest noncontractible cycle in the primal embedded graph.

**Corollary.** For a finite connected simple cyclically four-edge-connected cubic graph polyhedrally cellularly embedded in the real projective plane with every face of length at most seven, the dyadic cycle can be chosen of length 4, 8, 16 or 32. In fact, in the absence of C4 the graph has girth at least five. Otherwise a triangle has an edge boundary of size three, and its nonempty complement has at least two vertices unless the whole graph is K4. As in Section 1, a side of size at least two with this boundary cannot be a forest. Cyclic four-edge-connectivity therefore precludes triangles except in K4, which already has C4. Simplicity of facial boundaries now gives the required range 5 through 7.

## 1. Every nonfacial dual triangle is essential

The dual is a simple triangular cellular map. Primal simplicity of facial boundaries precludes a dual loop; polyhedrality precludes parallel dual edges. At a cubic vertex the three face sectors have distinct faces by facial-boundary simplicity, so every dual face is a triangle. Two different dual facial triangles cannot have the same vertices: by simple duality they would share all three edges, those edges would have both face incidences accounted for, and the three vertex links then force their degrees to be two. This contradicts the dual degree range five to seven. We can thus work with the dual triangulation as an embedded simplicial complex.

A contractible dual triangle bounds a disk in the projective plane. If it is nonfacial, the disk contains at least two dual triangles, hence at least two primal vertices on that side. Its complementary side is a Möbius band and cannot consist of a single simplicial triangle; hence it also contains at least two primal vertices. The only primal edges crossing the separating triangle are the three edges dual to its sides. In fact each of the three edges separates the sides locally, and all other primal edges remain on their own side. For either side with v≥2 primal vertices, cubicity gives 2e=3v−3 for the number e of internal edges. If the side were a forest, 2e≤2v−2, implying v≤1. Both sides therefore contain cycles, violating cyclic four-edge-connectivity. Thus every nonfacial triangle is essential.

Any two essential simple curves in the projective plane meet: the complement of an essential simple closed curve there is an open disk. Since dual edges are embedded, any two essential dual triangles share at least one dual vertex.

## 2. Six triangular faces save six neighbor slots

Suppose G contains no C8 or C16. The previous [clean-dual wheel theorem](../erdos-gyarfas-clean-dual-wheels/PROOF.md) gives

    5n+70 ≤ 20 D5 + 34 D6,

where D5 and D6 count pentagons and hexagons whose dual vertices are in a nonfacial triangle. If there were no nonfacial dual triangle, this would contradict n>0. Fix one essential dual triangle Q. Every dirty vertex belongs to an essential triangle and lies either in Q or at a dual neighbor of Q: the triangle containing it must meet Q, and vertices of such a triangle are pairwise adjacent.

Write d_i for the three dual degrees in Q; each vertex in Q contributes at most w(d_i) to the charge budget, where w(5)=20, w(6)=34 and w(7)=0. The total number of slots for neighbors outside Q, counting multiplicity, is S=Σ_i(d_i−2). For each external neighbor v, let t(v) be the number of its neighbors in Q. Six distinct incidences of triangular faces along the three edges of Q specify six external third-vertex occurrences. They are all external because Q is not a face. A vertex with t=1 supplies none, a vertex with t=2 supplies at most one, and a vertex with t=3 supplies at most two. For the last statement, if it supplied all three then the three faces would form the actual simplicial cone on Q, a disk bounded by Q, contrary to essentiality. Therefore at least six slots are repeats:

    6 ≤ Σ_v (t(v)−1) = S − #{external neighbors of Q}.

Each external neighbor contributes at most 34, even if it is dirty. It follows that

    20 D5 + 34 D6 ≤ Σ_i (w(d_i)+34(d_i−2)) − 6·34 ≤ 510−204 = 306.

The local terms are 122, 170 and 170 for degrees 5, 6 and 7 respectively. As n is even, 5n+70≤306 implies n≤46.

## 3. The low-width range

Choose one of the two primal endpoints independently on each of the three edges crossed by Q. In each of the three distinct primal faces that Q traverses, join the two chosen endpoints by a shortest arc on its boundary. The resulting walk is homotopic to Q. To see the homotopy, replace each within-face portion of Q between its two edge-crossing points by the route via these chosen endpoints and the selected boundary arc inside that facial disk. At each crossing the two new half-edge traversals cancel. The remaining closed primal edge walk is therefore essential.

For any face of size 5, 6 or 7 and any two distinct boundary edges, the sum of the four endpoint-pair distances along the face boundary is at most 11. Normalize the first boundary edge to 0–1 and write the second as k–(k+1 mod d). The finite arithmetic check is provided in Lean and Python, independently. Among eight endpoint assignments for the three edges, each pair of endpoints for a given face occurs exactly twice, so the sum of all eight walk lengths is at most 66. At least one walk has length at most 8. Splitting a repeated-vertex closed walk into loops and proceeding inductively yields a simple essential cycle of length no larger, since the projective plane has fundamental group C2 and an essential loop cannot decompose entirely into null loops (also [Culus, Lemma 3.3](https://arxiv.org/abs/2610.26403)). Consequently the primal edge-width is at most 8.

## 4. Known small-order result and exact scope

By Theorem 5.1(3) of [Towards a more structured search for Erdős–Gyárfás counter-examples](https://arxiv.org/abs/2609.28594), the Erdős–Gyárfás conjecture holds for every cubic graph of order at most 48. Apply that result in the n≤46 branch. Ordinary girth excludes length 4, and n≤46 excludes length 64 or higher; with 8 and 16 excluded, the supplied length must be 32. We did not re-run or formalize the published SAT search. The n≤46 and width≤8 reductions are independent of that external result.

[Culus's projective result](https://arxiv.org/abs/2610.26403) uses face-width at least three and edge-width at least 48 and gives a contractible cycle. The scoped theorem above has no width requirement, goes down to the low-width residual, and does not claim contractibility for the cycle of length 32. It imposes cyclic four-edge-connectivity, girth at least five and face lengths from 5 through 7. It does not settle the full projective-plane question or the general conjecture. No priority claim for the complete theorem.

Ordinary Lean checks the charge reduction including the six-slot discount (given the displayed incidence counts), the local distance table and the averaging inequality. The topological and graph interfaces are proved in prose; the full theorem is not formalized in Lean.
