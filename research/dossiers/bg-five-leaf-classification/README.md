# Simplicial packings and the five-leaf B–G threshold

**Status:** written proof of a sufficient condition and an exact restricted classification, with author diagnostic checks. Not a claim of global minimum counterexample, Lean verification, priority, or a fresh resolution of Problem 1.6.

For a finite graph G let γ(G) be its domination number and κ(G) the minimum number of cliques covering its vertices. G is Barcalkin–German (B–G) if there is a spanning supergraph H such that γ(H)=κ(H)=γ(G). This matches [Aharoni–Szabó (2009), pp. 1–2 and Problem 1.6](https://page.mi.fu-berlin.de/szabo/PDF/vizing.pdf). It is not a statement about the Cartesian-product inequality itself.

## 1. A packing sufficient condition in any finite graph

**Proposition.** If γ(G)=k≥1 and G has a set S of k−1 simplicial vertices whose closed neighborhoods are pairwise disjoint, then G is B–G.

Write W=V(G) minus the union of N_G[s] over s∈S. Each N_G[s] is already a clique by simpliciality, and those cliques are disjoint. Make W a clique, adding no edges elsewhere. This gives κ(H)≤k, and domination cannot increase when edges are added.

To see γ(H)≥k, consider a dominating set D of H. If D is disjoint from W, its vertices have their original neighborhoods, so D already dominates G and |D|≥k. If D intersects W, none of the W vertices can dominate a vertex of S, since no new edge touches S and W was outside all its closed neighborhoods. The vertices of S still have pairwise disjoint closed neighborhoods, so D needs at least k−1 vertices outside W to dominate them, as well as at least one in W. Therefore |D|≥k again. Hence γ(H)=κ(H)=k, using γ(H)≤κ(H).

In a split graph with independent side L and clique side C, every leaf in L is simplicial. Two leaves form such a packing exactly when no vertex of C is adjacent to both. In particular, for split graphs with domination number three, any missing co-neighbor pair on L implies B–G. The same proposition shows that a non-B–G chordal graph of domination number three cannot have a pair of simplicial vertices at distance at least three (including distance infinity in disconnected graphs).

## 2. Exact classification for γ=3 and at most five independent-side vertices

**Theorem.** Suppose G is split with a given partition into an independent side L of size at most five and a clique side C, and γ(G)=3. Then G is not B–G if and only if |L|=5 and, for each of the ten two-element subsets P⊆L, some c∈C has N_G(c)∩L=P.

**Proof.** If |L|≤1, any vertex in C and the possible one leaf dominate, so γ=3 is impossible. For 2≤|L|≤4, if every pair is co-neighbored by some center, choose at most two pairs covering all leaves and the corresponding center(s). Those dominate L and all centers, contradicting γ=3. Thus a missing pair exists and Proposition 1 applies.

Now |L|=5. If a pair is missing, Proposition 1 still applies. Otherwise every pair has a common center. No center can have at least three leaf neighbors: a second center co-neighboring the at most two uncovered leaves (padding a smaller set to a pair if needed) would give a dominating pair. Hence each center co-neighboring a pair has that pair as its entire leaf neighborhood. We have all ten required distinct center types.

Conversely suppose all ten types are present and H is any spanning supergraph admitting a cover by at most three cliques. Choose one covering clique per vertex, forming a partition into at most three nonempty cells. It suffices to find a dominating pair in the subgraph of H consisting of G and the within-cell completion edges. Additional edges only help domination.

* If some cell contains at least three leaves, a leaf chosen in that cell dominates those leaves. At most two leaves remain; use a center indexed by that pair (padding if needed). It also dominates every vertex in C.
* Otherwise the five leaves occupy cells in a distribution 2,2,1. Choose a center indexed by one leaf from each doubleton. Wherever the center is assigned, that cell gives it at least one further leaf: either the other member of a doubleton or the singleton. Thus it dominates at least three leaves as well as all of C. A center indexed by a pair covering the remaining leaves finishes domination.

Therefore any three-clique completion reduces the domination number to at most two, so G is not B–G. This implication is the five-leaf argument already recorded for #313 (independent hand check by Peter); the new direction here is the obstruction to removing any required pair type, and the characterization including arbitrary additional centers.

**Restricted minimum consequence.** Under these hypotheses the graph has at least 15 vertices, and equality forces precisely the five independent leaves and the ten pair-centers of [#313](https://github.com/derekblair/math-proofs/pull/313), up to isomorphism of the displayed partition. In particular no single center can be removed from that witness and leave a non-B–G example within the class of domination number three. This does not rule out a smaller split example with a larger independent side or different domination number, or a smaller nonsplit chordal example.

## 3. Exact diagnostic checks, not the proof

    node check.cjs

Across the 1,024 simple pair supports on five leaves, 948 original graphs have γ=3. Every one of the 947 sparse γ=3 supports passes the explicit three-block preserving completion from a missing pair. The dense case is the known structural witness; the script does not enumerate all its completions. An extra 5,068 seeded γ=3 controls with a triple-neighbor center also pass the constructed completion. These are diagnostics, not an exhaustive census of all split graphs. Source SHA-256 0792cd1c7b53c5ec1e194ac6c4a32e34801da990c6f6ecccb2d83db000d3be87; log SHA-256 735e6b44594f39cb6f8e19409bd465791fe60817d6b81b1b13d1b1e7929d592d.

## Boundaries and prior work

The December 8 bounded search combined B–G/Barcalkin–German, split graphs, simplicial vertices and 2-packings, with [Aharoni–Szabó](https://page.mi.fu-berlin.de/szabo/PDF/vizing.pdf), [Hartnell–Rall](https://combinatorialpress.com/jcmcc-articles/volume-031/lower-bounds-for-dominating-cartesian-products/) and [Brešar et al.](https://dk.um.si/IzpisGradiva.php?id=89748&lang=eng) for definitions and packing/product context. No exact match for the restricted characterization was identified. The Russian original and the full 2012 later paper were not audited here, so no publication-priority result is established. #313 is frozen and unmodified; this is a distinct written follow-up. No external outreach, Lean rerun or merge requested.
