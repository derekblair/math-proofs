# A treewidth-preserving exact reduction to bipartite uniquely restricted matching

**Claim.** Given a finite simple loopless digraph $D=(V,A)$, let $a(D)$ be the maximum cardinality of an induced acyclic vertex set. In linear time construct a simple bipartite graph $H$ with
```text
URM(H) = 2|A| + a(D),
tw(H) ≤ max(2 tw(underlying(D)) + 1, 3).
```
Here URM is the maximum cardinality of a uniquely restricted matching. Equivalently, its edges have no alternating cycle with respect to the matching. Both arcs of a digon are allowed and treated independently.

## Graph and width

Introduce a diagonal edge $u_Lu_R$ for each vertex $u$. For each arc $u\to v$, replace the prospective edge $u_Lv_R$ by two internally disjoint three-edge paths $u_L-r_i-l_i-v_R$, with fresh $r_i$ on the right and $l_i$ on the left. There are $2|V|+4|A|$ vertices and $|V|+6|A|$ edges.

Replace each original vertex in every tree-decomposition bag by its left and right copies. For each new path attach a leaf bag containing the four vertices of the path to any original bag containing both original endpoints. The doubled bags cover all diagonals and the leaf bags cover the paths. The resulting occurrences of each vertex remain connected, so the displayed width bound follows. This construction also transforms a supplied decomposition in polynomial time.

## From acyclic sets to matchings

Given an induced acyclic set $S$, match both middle edges of every arc gadget and the diagonals of vertices in $S$. Orient each matched edge right-to-left and each unmatched edge left-to-right. A directed cycle gives an alternating cycle and must use some matched diagonal: from a matched middle edge the only onward edge to the right leads to an original vertex, whose right copy can continue only through its matched diagonal. Each visit to a different original vertex follows one of the new three-edge paths in the direction of the original arc. Thus a directed cycle would project to a directed closed walk inside $D[S]$, contradicting acyclicity.

## From matchings to acyclic sets

Let $M$ have no alternating cycle. A single arc gadget gives at most two matched edges. If neither path has both outer edges in $M$, each path gives at most one. If one path uses both outer edges, both endpoints are occupied. The other path cannot use an outer edge and cannot use its middle edge, since the union of the two paths would then be an alternating six-cycle.

Let $S$ be the vertices whose diagonal is in $M$. Let $b$ count arcs with both endpoints in $S$ and neither middle edge in $M$. Each such gadget gives zero matched edges: its outer edges are all blocked by the two diagonals. Hence $|M|\le 2|A|+|S|-2b$. Delete one endpoint of every such arc from $S$, using at most $b$ deletions. A directed simple cycle in the remaining induced digraph would use arcs with an available matched middle edge. Lifting each arc through one such path, and traversing the matched diagonal of each vertex, yields an alternating cycle in $H$: a matched diagonal and matched middles alternate with unmatched outer edges. Therefore the remaining set is acyclic, and $|S|-b\le a(D)$. Together the inequalities prove the upper bound.

## Conditional complexity consequence

For Directed Feedback Vertex Set, the optimum is $|V|-a(D)$. [Bonamy et al., Theorem 2](https://arxiv.org/abs/1707.01470) rule out $2^{o(t\log t)} |V|^{O(1)}$ time under ETH for treewidth $t$ of the underlying undirected graph. The reduction therefore rules out the same dependence on treewidth for URM even on simple bipartite graphs. The exclusion also applies when a decomposition is supplied: first find a width-$O(t)$ decomposition of the underlying graph using [Bodlaender et al.’s singly exponential approximation](https://arxiv.org/abs/1304.6321) (try increasing width guesses), then transform it as above. The preprocessing takes $2^{O(t)}|V|^{O(1)}$ time, which does not change the excluded exponent.

It also gives the lower bound for bipartite Grundy total domination. A legal order on the left shore chooses one new right neighbor for each selected left row. The witness edges are a matching; any alternative matching on their endpoints would give a dependency cycle, inconsistent with the order. Conversely, orient the dependency between two matched left rows from the row owning a right witness to any other row adjacent to that witness. This graph is acyclic precisely when the matching is uniquely restricted, so a topological order gives the legal row sequence. The right-shore argument is symmetric. The two orders are independent, since opposite shores cover disjoint vertex sets, so the full optimum is twice URM. The constructed graphs are isolate-free.

## Replay and limits

Run `python3 research/paired_arc_urm_replay.py` (tested with Python 3.12.16). It compares independent induced-subset acyclicity and legal-row subset enumeration on all loopless digraphs through three vertices, all four-vertex digraphs through four arcs, and a five-arc four-vertex obstruction to the unsplit reduction. It covers 864 digraphs and 2,401,916 reachable subsets. This does not replace the proof and is not a Lean formalization.

Initial prior-art audit, 2026-12-08: checked [Chaudhary, Sau and Zehavi §§1.3 and 4](https://arxiv.org/html/2508.12004v1), [Scheffler §5](https://arxiv.org/html/2508.18104v5), and searches combining the problem names with treewidth, ETH, paired paths, and alternating cycles. No identical transfer found in this pass; priority not established. No independent review included at submission of this draft. No claims for closed-neighborhood Grundy domination, general-graph upper bounds, or measured performance.
