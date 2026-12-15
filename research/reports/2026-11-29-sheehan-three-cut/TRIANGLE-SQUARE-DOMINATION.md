# A one-quadrilateral extension of cycle-plus-triangles; two quadrilaterals can defeat even weak domination

December 7, 2026. Restricted Sheehan theorem using two classical results, and sharp failure of its domination premise at two squares. No claim to priority or to the unrestricted conjecture.

## Theorem

Suppose a graph contains a red Hamilton cycle H, and its non-H edges include a spanning disjoint union of triangles and one quadrilateral Q. For EACH prescribed vertex d of Q there is a red-independent set S containing d, choosing exactly one vertex from each triangle and exactly two from Q, such that every vertex outside S has a blue neighbor in S. In particular the graph has a second Hamilton cycle. The assertion still holds when the blue graph induced by Q merely has minimum degree two, or when any other blue edges are added.

Proof. Remove d from the red cyclic order and connect its predecessor p to its successor q, giving a red Hamilton cycle on 3m+3 vertices (m the number of triangles). Regard the three remaining vertices of Q as an artificial triangle, keeping all m original triangles. The resulting auxiliary cycle-plus-triangles graph is 3-colorable by Fleischner–Stiebitz's theorem. This theorem applies to the multigraph union when a shortcut edge coincides with an artificial triangle edge; the same conclusion can also be obtained from its usual simple formulation by treating parallel edges as a single adjacency. Since p,q are now adjacent, their colors differ. Take their missing third color and let S be that color class together with d. Every original red adjacency outside d is still present in the auxiliary graph, and neither red neighbor of d has the chosen color. Thus S is red-independent in the original graph.

Every partition triangle contributed precisely one vertex to the color class. In Q, the selected d and the chosen member of the artificial triangle constitute two vertices; each unselected square vertex has a blue neighbor among these two, because a four-vertex minimum-degree-two graph has at most one other unselected vertex. Every unselected original triangle vertex likewise has a blue neighbor in S. Hence S is strongly blue-dominating outside itself, in particular weakly blue-dominating at every red neighbor of S. Thomassen's nonempty red-independent weakly green-dominating lemma gives a second Hamilton cycle.

With no quadrilateral, simply take any color class from the original cycle-plus-triangles graph. The one-quad theorem does not assume a bound on the number of triangles. It does not require strong domination of vertices in S themselves. The theorem's dependencies are explicit: Fleischner–Stiebitz (1991/1992), see their published cycle-plus-triangles theorem and Sachs's elementary proof https://www.gerad.ca/en/papers/G-94-02; the multigraph formulation is stated in https://egres.elte.hu/tr/egres-16-12.pdf. Thomassen's weak sufficient condition is stated exactly as Lemma 14 of Jooken–Zamfirescu, https://arxiv.org/html/2606.02279v1. This is a written reduction, not a new formalization of those classical theorems.

## Two quadrilaterals are enough to invalidate the domination route

Use red cyclic order 0,…,16 and blue cycles

    (16,11,14,9), (3,6,8,1), (2,4,10), (15,13,0), (12,7,5).

They are edge-disjoint, spanning, and form a simple quartic graph with five complementary components. Exactly 3,570 nonempty red-independent vertex subsets exist; not one is even weakly blue-dominating. This is a sharp failure of the condition "at most one exceptional four-cycle" for the sufficient domination approach, not a counterexample to Sheehan. It has 672 distinct undirected Hamilton cycles, including the explicit alternate

    0,1,2,3,4,5,6,8,7,12,13,14,9,10,11,16,15.

The exact independent replay enumerates all 2^17 vertex subsets, checks the red independent and weak domination conditions, then separately enumerates Hamilton paths closing at 0 with reversal symmetry broken by first step < final step. Every nontrivial shore (both sides at least 2 vertices) has edge cut at least six; {0,1} attains six. All 680 vertex triples can be removed without disconnecting the graph. In particular this graph lies beyond the already resolved at-most-three complementary-cycle and 3-vertex-cut regimes.

TriangleSquareDomination.lean kernel-checks the local missing-color and rainbow facts, the literal nonempty cycle-independent-mask count and their weak-domination failure using a recursive path-mask enumeration. Its axiom reports use only standard propext and Quot.sound (color lemmas), no sorry or native_decide. The completeness of the path-mask generator follows by splitting a path's independent sets according to whether vertex 0 is absent (shift an arbitrary length n−1 path mask by one) or present (force vertex 1 absent and shift length n−2 by two); filter masks containing both cyclic endpoints or the empty set. Reference replay uses a different brute mask enumeration. The general reduction is not end-to-end Lean. Tested the shortcut method by actual 3-color backtracking on 600 generated valid red/blue graphs, each of the four prescribed square vertices, 2,400 successful explicit witnesses. Neon exact authenticated interactive TUI returned a provider quota error; no fallback model or completed peer review. No full-conjecture resolution or solved-total increment.
