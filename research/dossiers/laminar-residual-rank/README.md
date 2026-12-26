# Exact worst-case rank under laminar residual supports

December 8, 2026. Written theoretical note. No language-model evaluation, speed measurement, Lean certificate, or priority claim.

## Abstract model

There are I competing items and a focal item t, each with a known nonnegative score. Unresolved pools have given nonnegative rational masses and given nonempty supports of items. Each pool's mass can be split into arbitrary nonnegative amounts over its support. The score of an item is its known score plus all mass assigned to it. For a fixed deterministic tie order, compute the maximum attainable rank of t over all allocations. A guaranteed top-k membership test compares this maximum with k.

One motivation is summing completed aliases and disjoint unresolved prefix mass in a constrained generative decoder. Pool supports then contain the items reachable through each prefix. The residual allocation model is deliberately information-limited: it does not claim the conditional probabilities of a fixed neural model can be independently chosen, and it does not apply to overlapping prefix masses or indivisible pools.

**Result.** If the supports form a laminar family and their inclusion tree is supplied, the worst rank is computable in O((I+P) log(I+1)) rational operations and comparisons and O(I+P) slots, where P counts support nodes after coalescing duplicates (plus a possible virtual root). This excludes reading and constructing or checking the support tree, estimating prefix probabilities, and rational bit cost. The degenerate I=0 case returns rank one directly.

## Reduce to satisfying quota thresholds

All pools supported only on t must remain there. From any other pool containing t, move any mass given to t to an eligible rival. The focal score cannot rise and no rival's score falls; hence a worst allocation exists that gives t only its forced mass. Removing t preserves laminarity. Equal supports can be combined by adding their budgets. Add singleton rival leaves and, when needed, a virtual zero-mass root. The reduced job is to maximize the number of rivals that meet their required increments over their known scores.

For the tie-adverse convention the required increment is simply the positive part of the focal score minus known score. For fixed ties, use a pair (d,f): d is that nonnegative deficit, and f=1 exactly if equality loses for that rival and its known score has not already exceeded the focal score. All pool budgets are (b,0). Order pairs lexicographically and add/subtract componentwise; do not clamp their second coordinates independently.

This represents demands d+fε for a common arbitrarily small positive ε. For a specified rival subset, fractional allocation feasibility is exactly the capacitated Hall test: for every subcollection of rivals its demand sum cannot exceed the total mass of pools touching it. This follows from max-flow/min-cut for the corresponding pool-to-item network. If the rational-part slack is zero, a positive sum of flags makes strict feasibility impossible; all strictly positive rational slacks permit one common sufficiently small ε because only finitely many inequalities occur. Thus lexicographic feasibility is exactly feasibility with the original mixture of weak and strict inequalities. Unused pool mass can be assigned arbitrarily afterward, because raising competitor scores cannot reduce the focal worst-case rank.

## Laminar tree algorithm

For node v, let C_v(j) be the least extra mass that would have to arrive from outside v, freely assignable inside v, to satisfy at least j rivals in its subtree. Use numeric masses or the ordered pairs above. At a singleton leaf, the only nonzero-cardinality cost is its demand less local mass, truncated below at zero.

At an internal node, before spending its local budget, min-plus convolve the children’s cumulative cost curves. If child curves have nondecreasing consecutive increments, the optimum for j is the sum of the j cheapest increments across all child lists. Break equal-cost ties by taking earlier increments of the same child first, which guarantees the selected increments in each list are a prefix. The local budget b_v can be allocated anywhere inside v, so the new curve is this pre-budget cumulative cost minus b_v, truncated below at zero. The formula is exact: child supplies cannot move to siblings, while outside and local budget both can be freely apportioned among children. The truncation changes the cheapest prefix of increments to zero, decreases at most the next increment and leaves the rest unchanged. This preserves nondecreasing increments, closing the induction.

Maintain a meldable min-heap of positive increments and count zero increments separately. At each node meld child heaps and sum zero counts, then spend the local budget on the smallest positive keys. Each fully paid key is removed and increments the zero count. If the budget runs out at a positive key, decrease that minimum key by the remaining budget. The root's zero count is the maximum number of rivals that can outrank t. Across the tree there is at most one partial decrease per node, one meld per edge, and at most one full deletion per rival; binomial heaps give the stated operation bound. The same argument works over lexicographic pairs because they form a totally ordered additive group.

## Hand checks and scope

- A focal score of 0.6 and two rivals with known scores zero share one unit of residual mass. Each rival can individually get ahead, but the two demands together exceed the shared budget. Worst rank is two, not three.
- Focal score one, two zero-score rivals, and one unit of shared mass: if both rivals lose ties, the smallest marginal is (1,1), too costly for the budget (1,0), so worst rank is one. If one rival wins ties, its (1,0) demand is feasible, and worst rank is two.
- Known deficits 3 and 4 with local singleton budgets 2 and 1 yield margins [1,3]; an extra unit at their parent produces [0,3]. Adding three higher in the tree produces [0,0], confirming the two-step clipping logic.

Arbitrary nonlaminar supports recover the familiar lower-quota packing obstruction. For instance give each element of a 3-set packing instance a pool of one unit, supported on the triples containing it; the target has score 11/4 and no such pools. Two intersecting triples have access to at most five units in total and cannot both reach 11/4, while a disjoint family can receive three units apiece. This is a transfer of the standard lower-quota phenomenon, not a new general hardness claim.

## Prior art and verification

[Latte](https://arxiv.org/html/2605.06331v1) and [mGENRE](https://arxiv.org/abs/2103.12528) supply relevant multi-path aggregation precedents. [Arulselvan et al.](https://arxiv.org/abs/1412.0325) establish closely related lower-quota assignment hardness. [Hierarchical resource allocation](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2019.26) is overlapping literature to audit before making any priority claim. The December 8 lookup did not establish novelty of the exact recurrence.

Independent ordinary written checks supported the recurrence and the fixed-tie reasoning. Separately generated synthetic evidence compared every cardinality cost against subset enumeration on 1,800 rational-budget laminar trees (111,600 rival subsets), with no mismatches. This note contains the proof and hand checks only, not the reviewer implementation; no deployed check, model run, formal replay, or benchmark.
