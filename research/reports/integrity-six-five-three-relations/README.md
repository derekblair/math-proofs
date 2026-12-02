# All five-anchor shapes with three strict comparabilities

**Theorem, without an order cap.** Suppose a five-element anchor subset of a finite poset induces exactly three strict comparable pairs, and deleting the anchors leaves no undirected Hasse edges. Then the poset has a 1/3–2/3 balanced pair.

If the anchors contain a three-chain, that chain uses all three comparisons. Otherwise their comparability graph is bipartite and has three edges. It is a forest. If the nontrivial part is connected, it is the star on four vertices or the four-vertex path. Otherwise it is a fork disjoint from an edge; three disjoint edges would require six anchors. For each graph, the height-two orientation is determined up to reversal. This yields exactly four types up to duality: a three-chain with two isolates, a star, a fence, and a fork with a disjoint edge.

## Middle signatures: the same-endpoints reduction

For each outside vertex let its signature be the anchors strictly below it and strictly above it. Outside comparisons factor through anchors, since there are no residual Hasse edges, and equal full signatures give twins. Remove isolated outsiders (this preserves old pair probabilities), and assume there is no balanced pair. In that case the strong-majority order, defined by orientation probability exceeding 2/3, is a strict total order extending the poset. The [five-anchor cutoff proof](../integrity-six-five-antichain-full/README.md) bounds minimal and maximal outsiders with nonempty anchor signatures by 17 in total and ten on either side. The smaller of the two sides has size at most eight. Those arguments depend only on anchor factorization, not incomparability of the anchors.

For a middle vertex x, write Dₓ and Uₓ for its nonempty anchor predecessor and successor sets. In the strong-majority order define its endpoint group to be the pair (last anchor in Dₓ, first anchor in Uₓ). Suppose x and y share this group with x before y in the strong-majority order. Both vertices occur after the whole union of their predecessor supports and before the whole union of their successor supports in that order.

Look at an actual linear extension with x before y. If both positions can be swapped, it gives a distinct extension with y before x. Moving x later can only be blocked when some anchor in Uₓ minus Uᵧ is before y in the actual extension; moving y earlier can only be blocked when some anchor in Dᵧ minus Dₓ is after x. For the former, follow the first anchor in a saturated path from x to a blocking successor. A shared successor anchor could not be before y, so that first anchor is exclusive to x. For the latter, follow the last anchor in a path from a blocking predecessor to y and use the dual reasoning. The [Lean swap lemma](TwoSidedAnchors.lean) verifies the anchor-factorized rank exchange using both directions.

Because more than two-thirds of extensions have x before y, fewer than one-third have y before x. Swapping injects the unblocked extensions from the former into the latter, so strictly more than one-third of all extensions must be blocked in the former. But each possible exclusive blocking anchor is a less-than-one-third event: its orientation with x or y would oppose the strong-majority order at their common endpoints. Therefore the sum of the sizes of Uₓ minus Uᵧ and Dᵧ minus Dₓ is at least two. Without knowing which vertex comes first, the maximum of the two directed sums must be at least two. This is a sound pairwise filter within any one endpoint group.

Enumerate possible strong-majority orders on the five anchors (any linear extension of their induced order), then keep only middle-signature sets satisfying the displayed pairwise constraint in each group for at least one such order. The [small independent brute-force checker](audit_frontier.py) exhausts every subset of feasible middle signatures, checks all anchor orders, and verifies exactly the chosen representatives up to simultaneous anchor automorphisms. The catalogue reduces star cases to 19 middle-set orbits, chain to 8, fence to 25, and disjoint fork-and-edge to 10. At most four middle outsiders survive for any type; the normalized order is at most 26.

## Exact terminal proof

For each certified middle-set representative, run both possible smaller-side directions and every smaller side size zero through eight. The previously established [outer compatibility and very-good-pair filter](../integrity-six-five-two-relations/README.md) safely discards some support families; emitted cases are a complete over-enumeration of possible counterexamples. The [GMP chamber evaluator](evaluate.cpp) expands each middle interval into two signed monomials at common degree; it uses exact dyadic screening followed by exhaustive full-GMP comparisons of incomparable anchor pairs when the screen fails.

A separate [literal ideal recurrence](literal.cpp) treats every remaining case, including any case with all anchor probabilities outside the interval. It counts all linear extensions by deleting minima and imposes one extra predecessor for candidate pair orientations. Each full count, and each threefold count in the inclusive interval test, fits in 128 unsigned bits since the order is at most 26. The exact saved witnesses are reproduced against the original unresolved row stream through an ordered reconciliation, count and digest check. The [independent Python samples](audit_samples.py) separately reproduce chamber totals and orientations and check literal witnesses at fixed strides of each full output.

| Anchor shape | Retained rows | Anchor pass | Literal pass | Unresolved |
|---|---:|---:|---:|---:|
| Star | 17,652,039 | 17,646,767 | 5,272 | 0 |
| Three-chain | 840,116 | 837,676 | 2,440 | 0 |
| Fence | 8,100,084 | 7,195,982 | 904,102 | 0 |
| Fork plus edge | 1,625,802 | 1,612,363 | 13,439 | 0 |
| Total | 28,218,041 | 27,292,788 | 925,253 | 0 |

Run bash verify.sh from the pinned Lean project on 64-bit Linux with C++17, Python 3 and GMP. The output digests permit complete reproduction without committing the large witness streams. Lean checks the two-sided rank-swap/anchor-factorization invariant and finite cardinal rare-blocker inequality. The complete Hasse reductions and terminal C++/Python search are not end-to-end Lean theorems. Along with the previous results this covers all five-anchor singleton-residual cases with at most three strict anchor comparisons, not all five-anchor shapes or the unrestricted 1/3–2/3 conjecture. No publication priority is claimed.
