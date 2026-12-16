# A matching-support proof of the sharp C8-free strong-clique bound

Let G be a finite simple graph with no cycle of length eight, and let H be a strong clique of edges of G: every two edges share an endpoint or have a G-edge between their endpoints. If the maximum degree of G is at most Δ, and Δ ≥ 7, then |H| ≤ 7Δ−21. A K7 with Δ−6 private leaves at each core vertex attains equality. This proves the Δ ≥ 7 range of the C8 case of [Cames van Batenburg–Kang–Pirot, Conjecture 7](https://arxiv.org/abs/1903.06087).

This alternative proof uses an exact, solver-free finite search. The structural matching-number bound is verified in Lean in [C8MatchingBound.lean](C8MatchingBound.lean); the edge count below combines a mathematical reduction and executable checks and is not yet end-to-end Lean. It has independently been audited. Reproduce the finite part with `bash matching-support/replay.sh` from this dossier (C++17 and Python 3.10+, no third-party Python packages).

## Reduction

Fix a maximum H-matching of size k with support S. Every H-edge meets S, since a disjoint edge would enlarge the matching. The matching theorem gives k ≤ 7. If k = 7, the same theorem supplies a seven-vertex cover of H inducing a K7 in G. The sum of degrees at these seven vertices counts their 21 internal edges twice and bounds the number of H-edges by 7Δ−21, whether or not the internal edges belong to H.

If both ends of a matched edge have H-neighbors outside S, the two outside neighbor sets are the same singleton: distinct neighbors would replace the matched edge with two disjoint edges. Choose as primary the end with more outside H-neighbors. After accounting for the at most kΔ edges incident to primaries, at most k outside edges and binom(k,2) internal edges remain. The resulting bound covers k ≤ 3 for Δ ≥ 7, k = 4 for Δ ≥ 11, and k = 5 for Δ ≥ 18.

## Finite support graphs and vertices outside the support

For each k = 4,5,6, choose one bridge per pair of matched edges and erase the remaining G-edges. The existing skeleton generator lists the resulting minimal graphs up to matched-pair relabeling and endpoint flips. Their degree is automatically at most k. Generate every completion to an ambient G[S] by adding absent edges unless they would close a simple eight-cycle. Relabel only to deduplicate the output, not to prune prefixes of the search. This yields 2,637, 471, and 14 types, respectively.

For each such graph B, enumerate the possible ambient contact masks A of a single outside vertex. A mask cannot contain the ends of a six-edge simple path in B. Let P(A) be the set of vertices in A whose exterior spoke is strong to every original matched edge in the graph formed by B and that vertex. Then its nonempty true H-mask T is a subset of P(A). Vertices with no H-edge are irrelevant. A support-edge can belong to H only if it is strong to every original matched edge. Compute the maximum number Z of mutually strong edges among those support-edge candidates by exact clique search.

At D0 = max(7, maximum degree in B), take nonnegative integer weights λ with sum at most 7. If λ(A) ≥ |P(A)| on each relevant mask, then the outside edge count is at most the total weighted remaining ambient degree budget. So it suffices at D0 to check Z + sum over x of λ(x)(D0 − degree_B(x)) ≤ 7D0−21; the slope is at most 7. Binary weights, with at most one weight doubled, certify all k = 6 cases, and all but 168 and 5 of the k = 4 and 5 cases.

For those 173 cases, two masks may coexist only if putting both outside vertices onto B does not create an eight-cycle. The actual finite set of mask types lies in some maximal clique for this compatibility test. A self-incompatible mask occurs at most once and can add at most max(0, |P(A)|−λ(A)) to a weighted bound. Rechecking the inequality for each maximal clique leaves 141 k = 4 cases and three k = 5 cases.

## Exact residual check

For each remaining case and each uncovered degree, enumerate multisets of true nonempty H-masks T contained in their corresponding P(A). Enforce ambient degree budgets, mask compatibility and singletons, and forbid exterior H-spokes to opposite matched endpoints from different outside vertices. For a pair of such spokes, if neither shared endpoints nor a bridge already in the support or contact masks can make them strong, their exterior bridge is forced. Include all forced exterior bridges. Discard a branch if the induced necessary subgraph exceeds the degree cap or has an eight-cycle. Upper bound the number of internal H-edges by the exact clique number among support edges compatible with all exterior spokes. No case reaches 7Δ−20: the replay exhausts 564 (k = 4) and 33 (k = 5) case/degree combinations.

Together with the matching theorem and elementary large-degree estimates, the checked census proves the asserted inequality over the full stated range. It does not address degrees below seven or assert priority.
