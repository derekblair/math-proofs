# Topological-order DP for bipartite uniquely restricted matching

**Status:** written algorithm and exact finite checks; independent review, Lean verification and priority assessment pending.

## Theorem

Given an n-vertex bipartite graph H=(L,R;E) with treewidth k, maximum cardinality uniquely restricted matching is computable in deterministic time 2^{O(k log(k+2))} n. The same bound holds for the Grundy total domination number of an arbitrary graph of treewidth k. The treewidth bound here is for the original graph; no claim is made for unrestricted nonbipartite uniquely restricted matching.

## Proof

A matching M is uniquely restricted if and only if it has no alternating cycle: the symmetric difference of two distinct perfect matchings on the saturated vertices decomposes into alternating cycles, and toggling any such cycle gives a different matching on the same vertices. On saturated vertices orient M edges from L to R and all other edges from R to L. Every directed cycle alternates, and every alternating cycle can be traversed in the directed orientation. Thus unique restriction is exactly existence of a topological ordering of this orientation.

Take a rooted nice tree decomposition of H with empty leaves and root, including introduce-edge nodes (each edge introduced exactly once, before either endpoint is forgotten). At each bag B store for each vertex a target saturation bit s and a bit m indicating whether it already has a selected incident edge in the processed subtree; require m <= s. Store a linear order of exactly the vertices with s=1 in B. The score is the maximum number of selected edges in the subtree consistent with these bits and extendible to a topological order of all saturated vertices processed there. Outside the bag all target-saturated vertices must already have exactly one selected edge; unsaturated vertices have none. Only processed edges between target-saturated vertices impose orientation constraints.

* Empty leaf: one empty signature, score 0.
* Introduce vertex: choose its saturation bit, set m=0; if saturated insert it at every possible position in the bag order. The new vertex has no edges processed in the child, so an extension realizing the new order exists.
* Introduce edge lr, l in L, r in R: if either endpoint has s=0, ignore the edge. Otherwise, selecting it requires both m=0 and l preceding r, and sets both m=1 and adds one to the score. Not selecting it requires r preceding l. These are exactly the two directed-orientation choices; the order of the endpoints is already fixed in every witness.
* Forget vertex: require m=s, then discard its flags and remove it from the order. All incident edges have been introduced.
* Join: children must agree on s and the bag order. For every vertex add m bits, rejecting overflow; add scores (the processed edge sets are disjoint). To see sufficiency, choose child topological orders with the common bag restriction. Split both orders at the shared saturated bag vertices. Concatenate the corresponding interior blocks of the two orders, preserving each child order, interspersed with the common anchors. There are no arcs between the disjoint child interiors by the separator property. Hence the merged order witnesses precisely the union. Conversely restriction of any witness gives compatible child states.

Inductively these transitions compute exactly the stated optimum. The empty root has all vertices forgotten and all saturation requirements satisfied. Recover a maximum matching by storing argmax transitions.

A bag of size b <= k+1 has at most 3^b b! signatures: each vertex is unsaturated, saturated with no selected edge yet, or saturated with one, and the saturated subset has at most b! possible orders. Even testing all pairs at a join costs 2^{O(k log(k+2))}; other transitions cost polynomial in k per signature. A width-O(k) approximation can be obtained in 2^{O(k)} n time (Korhonen 2021), and a normalized edge-nice decomposition has O(kn) nodes for a graph of treewidth k (at most kn edges). This proves the bound on the usual word-RAM model. If a decomposition is supplied, approximation is unnecessary.

## Transfer to Grundy total domination

For an arbitrary finite simple graph G, take the bipartite double cover H with left and right copies of each vertex, edge l_u r_v precisely when u and v are adjacent in G. A legal open-neighborhood sequence u_1,...,u_t chooses distinct fresh witnesses v_1,...,v_t. Match l_{u_i} to r_{v_i}. If i<j then u_i is not adjacent to v_j, by freshness. A nonmatching arc r_{v_j} -> l_{u_i} thus requires i>j. Ordering matched pairs by increasing index, left then right within each pair, topologically orders the matching orientation. Conversely in any topological ordering of a uniquely restricted matching, the order of the left endpoints provides a legal sequence: any nonmatching edge l_{u_i}r_{v_j} forces l_{u_j} before r_{v_j} before l_{u_i}, so j precedes i. Its matched right endpoint is therefore fresh when its left endpoint is chosen. The optima coincide (isolated vertices are simply never chosen). Graphs without isolated vertices can extend a legal sequence to a total dominating sequence, so the conventional maximum also coincides. Lifting every bag of a width-k decomposition of G to contain both copies gives a decomposition of H of width <=2k+1. The same argument with diagonal edges added to the double cover also applies to ordinary closed-neighborhood Grundy domination. No assertion about the other Grundy variants is made.

## Prior art and scope

- Chaudhary, Sau and Zehavi, *A Parameterized Perspective on Uniquely Restricted Matchings*, arXiv:2508.12004v1 (2025), Theorem 3 gives a quadratic exponent in treewidth for arbitrary graphs; §1.3 asks about subquadratic exponent. The present result addresses the bipartite restriction only. https://arxiv.org/html/2508.12004v1
- Scheffler, *On the Parameterized Complexity of Grundy Domination and Zero Forcing Problems*, arXiv:2508.18104v5, 13 Nov 2026, Corollary 36 gives 2^{O(k^2)} n for Grundy total domination and other variants (JCSS 164, 103875). https://arxiv.org/html/2508.18104v5
- Bonamy, Kowalik, Nederlof, Pilipczuk, Socała and Wrochna, *On Directed Feedback Vertex Set parameterized by treewidth*, arXiv:1707.01470, uses the standard permutation-signature DP for a fixed directed graph. Our use combines that order interface with local matching and saturation decisions. https://arxiv.org/abs/1707.01470
- Baste, Rautenbach and Sau, *Uniquely restricted matchings and edge colorings*, arXiv:1611.06815, WG 2017, discusses alternating-cycle characterization, approximation and coloring. https://arxiv.org/html/1611.06815
- Korhonen, *A Single-Exponential Time 2-Approximation Algorithm for Treewidth*, FOCS 2021, https://arxiv.org/abs/2104.07463 .

The live search located no explicit earlier statement of the combined bound, but this is an elementary adaptation of known techniques; priority is not established. The unrestricted general-graph URM question and single-exponential treewidth dependence remain open here.

## Exact verification

Run python verify.py. Exhaustive bipartite graphs on shore sizes 1x1, 2x2, 2x3 and 3x3, plus 100 seeded 4x4 graphs. The path and nontrivial joins are checked against an independent direct integer-mask neighborhood-union recurrence. The expected result is 694 graph/path DP cases and 1,468 joins. The verifier builds a special family of valid decompositions; the general arbitrary-decomposition guarantee is the written induction above, not a finite-test inference.
