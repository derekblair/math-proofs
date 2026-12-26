# The complete deficit-17 bridge at order 28 and host 53

Every oriented tree on 28 vertices with a leaf whose parent has at least eleven incident arcs opposite that leaf edge embeds in every tournament on 53 vertices. With the [verified n≥29 theorem](https://github.com/derekblair/math-proofs/tree/620088ccc70bea7da3ac19f6784c1ed7d5baff73/research/sumner-deficit17-complete-from-29), this gives the restricted deficit-17 cutoff at every n≥28. The new order-28 bridge combines written proofs and exact finite computations. Fresh independent replays rechecked the finite evidence.

## Complete signed shape join

Normalize a qualifying p to have eleven inward root-attached jobs, one reserved outgoing singleton, and e+t=15 extra vertices. Positive inward sector: the [same-order inward-forest replacement](POSITIVE-REPLACEMENT.md)
reduces every e≥1 centered-packing case to the already complete
deficit-16 theorem at order 28: replace the D=11+e inward branch
vertices by D incoming leaves, embed that tree, and rebuild the forest
inside their exact common compatible pool. The [high-inward proof and
arithmetic](../sumner-deficit17-order28-high-inward/PROOF.md) handle
the five nonpacking size partitions and the lone B16. No lower-order
marked predecessor is needed for this simpler proof. The earlier
[1,519,614-word positive transfer](../sumner-deficit17-positive-five-down/proof.md),
[305,388-word structural replay](../sumner-deficit17-order28-structural-positive/PROOF.md)
and [2,364 host-53 high-q tail words](../sumner-deficit17-finite-high-inward-and-structural-tail/README.md)
remain independent alternative evidence, described in [INCOMING-JOIN.md](INCOMING-JOIN.md).

For e=0, [ZERO-INWARD.md](ZERO-INWARD.md) proves every ordinary outward arm with the original right inequalities and sharp smaller left branch caps. Its only possible left overflows have (order, depth) equal to (14,1), (13,2), (12,3), or (13,1). The branch orientations still outside sharp caps yield exactly 646 order-28 rooted literals, which all pass in 7,444 model checks in the bundled cold replay. The remaining old stable grouped misses descend analytically except 246 groups of total weight 5,239,950, all checked with stronger actual host-53 witnesses in 1,712 comparisons. The full 12,536-word stable literal remainder passes afresh at order28 and host53 with 1,021,654 comparisons. These three pure-outward finite suites exhaust the old directed and grouped cases.

## Exact size of the family

The modified signed marked-word canonicalizer `signed-census.js` considers the exceptional skeletons at five below stability. It groups labeled internal skeletons by exact degree-colored tree keys and checks both arc orientations and all compatible leaf count splits, then takes exact signed tree-isomorphism keys including reversal. It also independently reproduces the prior order-29 result. The raw strict coefficient is 23,724,665,731. Remove 6,064 infeasible slot words, 1,466 overlaps with the deficit-16 family, and 3,538 repeated strict reversal/marking words. This leaves 23,724,654,663 newly strict classes. Add the 5,536,583,808 order-28 deficit-16 classes to obtain **29,261,238,471** qualifying classes. This count follows the exact coverage join and need not be treated
as a rooted-literal count. The independent Python census uses
multiset coefficients and labelled tree edge subsets instead of the JS
degree-colored Prüfer traversal.

## Replay and boundaries

Run `sh replay.sh path/to/extracted-stable-source` after regenerating
the stable group and literal rosters from the
[verified stable archive](../sumner-deficit17-stable-zero-excess/README.md).
All JavaScript source imports require the pinned SHA-256 before evaluation.
`sh rebuild-overflow-caps.sh` independently regenerates the two small
remaining branch rosters from the audited branch solver.

No claim for n≤27 in this cutoff, unrestricted Sumner, historical
priority, or complete Lean verification. Existing Lean capacity lemmas
do not check the entire embedding theorem.
