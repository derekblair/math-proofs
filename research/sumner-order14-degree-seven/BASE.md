# Conditional order-14 Sumner extension at opposite degree seven

## Statement

Let T be an oriented tree on 14 vertices with an outward leaf x at parent p, so p→x. Let H=T−x and assume that this chosen H is 24-unavoidable. Suppose p has exactly seven in-neighbors in H. In T−p, call a component outward or inward according to its attaching arc at p, and write s for the total order of the outward forest. Then T is 26-unavoidable in the following cases, as well as their reversals.

- All orientations and shapes when 1≤s≤4.
- s=5 when every outward component has order at most three, or the outward forest consists of x and an order-four tree other than a pure in-star or out-star.
- s=6 when the outward components other than x have order at most three, form one non-pure-star order-four component with one singleton, or form one non-antidirected order-five path.

This covers 1,622 of the 1,705 orientation-isomorphism classes up to global reversal with an eligible opposite-degree-seven parent, under the stated premise. This count describes the scope of the extension. Other existing theorems may already settle some trees in the class.

## Bad roots and the seat budget

Suppose a 26-vertex tournament G avoids T. Removing any two host vertices leaves a copy of H. If v is the image of p, every out-neighbor of v is in the copy or the embedding extends via x. At most five vertices in the copy can be out-neighbors of v, because seven vertices are prescribed in-neighbors and p itself is also used. Thus the original argument of PR #219 gives the bad-root set B={v:d⁺(v)≤5}. Every pair in G has a common out-neighbor in B. Applying this property inside B gives b=|B|≥7, all internal out-degrees at least three, and b≤11 by the degree sum. Let X=G−B. Each vertex of B has at most two out-neighbors in X, and the total number of exception arcs B→X is at most 5b−b(b−1)/2. For b=7,8,9,10,11 this gives 14,12,9,5,0 respectively. Each vertex of B therefore has at least 14 in-neighbors in X.

Use the exact small universal orders 1,2,4,6,8 at tree orders 1–5, as justified by primary sources in the prior proof. For order six use Ai–Lian's all-orders bound of 13. Embed a forest in decreasing order of component size whenever these seat counts suffice. A required orientation between each branch root and p holds automatically if the entire branch lies on the corresponding neighbor side.

## Cases s≤4

When s≤3, embed p and its outward forest into B, using the universal order-four bound at most six. When s=4 and b≥8, use the universal order-five bound of eight. The inward forest has seven components and total order 13−s. Its largest-first greedy embedding fits inside any 14-vertex subtournament by the displayed thresholds. The replay checks even the weaker assumption of at least seven components, giving 19,12,7,4 size partitions for s=1,2,3,4.

When s=4 and b=7, B is 3-regular. Every out-neighborhood induces a directed 3-cycle, because for any u in the out-neighborhood of v, the pair {u,v} has a common out-neighbor in B. Fix vertex 0, its three out-neighbors and their cyclic orientation. There are 12 unfixed arcs. The checked exhaustive replay finds six admissible assignments. For each it embeds all ten rooted outward patterns on five vertices other than the wholly outward star. The patterns comprise the two orientations of a size-two branch plus two singletons, and all orientations of a three-vertex path rooted at its center or an end plus one singleton. These exhaust because x is a singleton. The embedding is free to choose p's image, and its inward forest still fits in the 14 available X vertices directed toward that image.

For the excluded wholly outward star, if there is a B→X arc, use its tail as p, its head and the tail's three out-neighbors in B as the four out-leaves. Place the inward forest in X in-neighbors. If there is no such arc, choose p in X with internal in-degree at least nine, by the mean on 19 vertices. The nine-vertex inward forest with seven branches fits in nine by the same greedy thresholds. Place all four out-leaves in B.

An independent degree-constrained generation finds 2,640 labeled regular tournaments on seven vertices and 240 satisfying the pair property. That agrees with the six normalized assignments times 20 possible vertex-0 neighborhoods times two orientations of their cycles.

## Selected cases s=5 and s=6

Every forest on five vertices with a singleton and other components of order at most three embeds in every five-vertex tournament. A component of order three uses the four-seat guarantee first, and the remaining at most two vertices then fit. Smaller components are immediate. Every order-four tree other than a pure star also fits in five. For a path, extend to a non-antidirected order-five path. For a mixed star, some vertex has out-degree two or three in any five-vertex tournament: if all out-degrees were 0,1,4, at most one could be four and the sum could not reach ten. A non-antidirected order-five path itself is five-unavoidable by Havet–Thomassé. These give every five-vertex forest guarantee used below.

For s=5, if some v in B has total out-degree five, put p at v and embed the outward forest in its five actual out-neighbors. The inward forest has seven components with total size eight, and fits in the X in-neighbors of v. Otherwise all bad roots have degree at most four, so b≤9 and there are at most 7,4,0 exception arcs over the three possible b. A tournament of order m has at least m−2k+1 vertices of in-degree at least k, when this is positive: the lower in-degree vertices induce a tournament of order at most 2k−1. Apply k=8 in X. There are at least 4,3,2 candidates and one of them sends arcs to at least 6,7,9 vertices of B respectively, by the exception budget. Put p there. Its eight X in-neighbors host the inward forest, which has one edge and six singleton components. The chosen B out-neighbors suffice for the outward forest.

For s=6 all seven inward components are singleton. Apply the same count with k=7 in X. For b=8,9,10,11 there is a candidate p with at least six actual B out-neighbors by the exception budget. Reserve one for x and embed the remaining five outward vertices into five. For b=7, there are at least six high-in-degree candidates. Exclude a possible sink of X, leaving at least five candidates. One misses at most two vertices of B since there are at most 14 exception arcs. Place x at one of its X out-neighbors, the remaining outward forest in five B out-neighbors, and the incoming leaves at X in-neighbors. The five-vertex guarantee applies to the three stated types of residual outward forest.

## Replay and scope

Run `node check.js` with Node.js. It checks the forest thresholds, the normalized seven-host embedding tests, the independent labeled host census, and all numerical seat bounds. It independently constructs rooted oriented trees by signed child multisets and then removes isomorphism and reversal duplicates by re-rooting. The six case counts by s are 1,022,213,132,100,70,85. Their sum is 1,622 and the number of canonical unrooted keys is also 1,622. The first four are cross-checked by a separate multiset dynamic program. Without the outgoing shape conditions the counts are 1,022,213,132,100,78,160, with 1,705 distinct keys. The 83 remaining cases in this degree class have a pure order-four star branch or an order-five branch outside the non-antidirected path class.

The same parent p cannot be covered by the earlier opposite-degree-eight gate, and a different parent of degree at least nine cannot coexist with degree at least eight in a 14-vertex tree by the degree excess sum. This does not rule out overlap with other known sufficient conditions. The chosen order-13 H guarantee remains an explicit premise. The original Mat source and certificates are still unverified here. No full order-14 conclusion, priority claim or Lean verification follows.

[Pinned PR #219 predecessor](https://github.com/derekblair/math-proofs/blob/ed8c9488e6ed5348af9fcbfa3b4a6778bccc98d0/research/sumner-order14-root-domination/PROOF.md). [Ai–Lian uniform bound](https://arxiv.org/html/2608.11667v1). [Havet–Thomassé oriented Hamiltonian paths](https://doi.org/10.1006/jctb.1999.1945). [Mat index and original-source locator](https://aixiv.online/abs/2611.03355).
