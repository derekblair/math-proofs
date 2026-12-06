# A finite reduction for balance at bounded Hasse vertex integrity

The exact pairwise count test in the main paper is not a solution of the $1/3$–$2/3$ conjecture. The following separate structural observation gives a restricted result.

Fix a set $S$ of $s$ anchors whose deletion leaves Hasse components of size at most $b$. Treat each component as a small directed graph with directed incidence to the $s$ individually named anchors. If two distinct components have the same type, there is an automorphism of the whole Hasse digraph swapping them by their type isomorphism, fixing every other vertex. Taking reachability gives an order automorphism. Choose corresponding vertices $x,y$ in the two copies. The automorphism exchanges them, so they are incomparable (otherwise the strict order would contain both orientations), and precomposition of each linear extension with the automorphism bijects the two orders of $x,y$. Thus their balance is exactly $1/2$. Lean checks this last bijection and the exact factor of two for finite position-map extensions, not the component-type implementation.

In particular every sufficiently large poset of any fixed Hasse vertex integrity has an exactly balanced pair. One coarse threshold after fixing $s,b$ is
$$
s+\sum_{j=1}^{b}j\,3^{\binom{j}{2}+sj}.
$$
Indeed a labelled component of size $j$ has at most three directed adjacency states for each vertex pair and each vertex–anchor incidence. This counts more templates than needed, but suffices by pigeonhole. A finite check of duplicate-free component types therefore suffices for any fixed integrity bound, although this finite list need not be easy to check for larger bounds.

## Integrity at most three

Here do the small complete check independently. It suffices to consider the following cases with $s+b\le3$, padding bounds to equality:
- $s=0,b=3$: connected Hasse components have five possible unlabelled types, namely the singleton, the two-vertex chain, the three-vertex chain, and the two orientations of the three-vertex fork. Without repetition there are at most 12 vertices.
- $s=1,b=2$: singletons have three incidence states with the anchor. An oriented residual edge has five choices, no anchor incidence or one directed incident cover at one endpoint. It cannot have both endpoints adjacent to the anchor because a Hasse triangle is impossible. Without repetition there are at most $1+3+2\cdot5=14$ vertices.
- $s=2,b=1$: singletons have at most nine incidence types. Include all three choices for the anchor-to-anchor arc before rejecting cyclic or noncover presentations.
- If all vertices are anchors and $s\le3$, that poset already occurs in the $s=0,b=3$ list.

The replay checks all subsets of distinct types, forming the actual labelled Hasse representatives. It tests all possible anchor arcs in the last case and filters to genuine Hasse diagrams. Exact integer prefix and suffix ideal counts measure each orientation by summing the contributions of steps that insert its first endpoint before the second. All nonchain representatives have a balance between $1/3$ and $2/3$, and the worst optimal balance is exactly $1/3$. Counts of Hasse-valid representatives are 32, 256, and 256 respectively (515 nonchains in total). This is also compatible with [Gupta's exhaustive computation through 14 elements](https://arxiv.org/abs/2607.23926), but does not depend on reproducing that much larger enumeration.

This gives a written-plus-exact-computational proof for vertex integrity at most three and an exact-half result for sufficiently large size at each fixed integrity. It does not establish the unrestricted conjecture, certify literature priority, or have a full Lean proof of the finite enumeration. The catalogue and recent [general lower-bound improvement](https://arxiv.org/abs/2609.30888) remain separate.
