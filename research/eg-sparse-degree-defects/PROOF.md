# Allowing nearly girth-many degree defects in the expander window

Fix a≥0 and a maximum degree Δ≥3. There are constants C,C'>0 depending only on a,Δ such that the following holds for sufficiently large n. Suppose a finite simple graph G of order n has edge expansion at least (log₂ n)^(-a), girth g≥C(log₂ log₂ n)^2, and at most

    q ≤ g − C' log₂ log₂ n

vertices of degree below three. Then G has every even simple cycle length in some interval [L,2L], with the same location bounds as POLYLOG-BOUND.md. In particular every fixed q≤(1−η)g, η>0, is allowed for large enough n; a single exceptional vertex is allowed. Vertex expansion at the same scale also suffices. This does not settle Ducoffe–Dumitru's [Conjecture 4.1](https://arxiv.org/html/2609.28594v1) for general graphs; the bounded maximum degree, expansion and girth hypotheses remain.

## Persistence of core, density, and even-cycle supply

Put p=log₂ n. Edge expansion and Δ give diameter O(p^(a+1)) exactly as before. For large n G cannot be a tree: a centroid has each branch at most n/2 and some branch of size at least (n−1)/Δ, with exactly one boundary edge, contradicting the assumed expansion. A BFS fundamental cycle now gives g=O(p^(a+1)), so q≤g is polylogarithmic. Since the total degree is at least 3(n−q), the mean degree is at least 3−o(1). One can repeatedly remove vertices of degree at most one without decreasing mean degree while it is >2, obtaining a nonempty core of minimum degree two and mean degree >5/2 for large n. The Alon–Hoory–Linial [irregular Moore bound](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf), applied to that core, then gives the sharper original bound g=O(p). (The core has girth at least g.) This avoids assuming a min-degree-three Moore bound for the defective graph.

Retain the same buffers r₀,r₁ and the same K=polylog(n) budget of even switch gadgets as in POLYLOG-BOUND.md. If G is nonbipartite, choose the short odd BFS gadget first. Select K+q even cycles, not just K, always requiring all selected cycles to be pairwise at distance >2r₁+2 (and that far from the odd cycle if present). All forbidden neighborhoods still have polylogarithmic size. After each deletion and expansion pruning, we retain n−polylog(n) vertices and at least (3/2)n−polylog(n) edges: the q degree defects incurred only O(q) initial loss in the lower bound, and each deleted vertex costs at most Δ edges. Thus the same BFS rank/overlap argument supplies an even cycle of length O(p^(a+1)) at each step. Their radius-r₁ vertex neighborhoods are mutually disjoint. Each defect can contaminate at most one even cycle neighborhood. Discard those contaminated cycles; at least K remain. Discarded cycles need not be deleted for actual later routing, which only uses the chosen gadgets. Each retained even cycle can realize its assigned exact shift offset as before; all its off-cycle escape trees up to depth r₁ have no defect vertices.

## The odd gadget needs only two good roots

An odd gadget, when needed, need not have any prescribed shift or terminal separation: any two distinct good roots with full escapes suffice, because the two arcs of an odd cycle have opposite parity. Let ℓ be the odd cycle length. Define bad roots by short off-cycle returns precisely as in POLYLOG-BOUND.md. The same witness union (min degree two regardless of the original defects) and Moore absorption give b≤C₁ ℓ log₂ p/g bad roots, with fixed C₁; here g≥C(log₂ p)^2 with C large enough that all parameters in the original terminal estimate work.

For each good vertex x of the odd cycle, consider its prospective off-cycle radius-r₁ neighborhood: include x and every vertex reachable by a path from x of length at most r₁ whose other vertices are off the cycle. These neighborhoods are pairwise disjoint. An off-cycle common vertex would give an off-cycle path between the distinct roots of length ≤2r₁ (take the first intersection of witnessing paths), contradicting goodness; no neighborhood includes any other cycle vertex by definition. Therefore each degree defect, whether on or off this odd cycle, can disqualify at most one good root. We still have at least ℓ−b−q prospective roots with no defect. For large n, using ℓ≥g and the nonnegative coefficient,

    ℓ−b−q ≥ (1−C₁ log₂(p)/g) ℓ−q ≥ g−C₁ log₂(p)−q.

Choosing C'>C₁+2 ensures at least two such roots. Select any distinct two. Their binary escape stems exist with the same full depth: every vertex in each prospective neighborhood has degree at least three, and at depth <r₁ all nonbacktracking forward neighbors can be reached inside the neighborhood unless they recur or hit the cycle. The girth and the good-root definition exclude these failures as in the original terminal proof. One off-cycle edge at the root and two arbitrary forward choices later give the requisite full binary tree.

## Routing and interval

The buffer proof only needs the selected terminal escape trees to be full and pairwise disjoint; no graph-wide minimum degree is used there. Expansion pruning, the size of the shadow, and short connecting paths continue unchanged. Every even switch still realizes its required increment. If the graph is nonbipartite, the two odd-gadget arcs permit exact parity correction using the current prefix closure. If bipartite, there is no parity gadget. The binary switches and overlapping prefixes now give the same interval and bounds as POLYLOG-BOUND.md.

The deterministic rational cut algorithm remains applicable if its larger girth constant is used and the switch supply is augmented by q extra searches. This note claims a written analytic extension, not a Lean verification or a universal conjecture proof.
