# Full five-incomparable-anchor split, with no input size bound

**Theorem.** Let a finite poset have five pairwise incomparable elements whose deletion leaves an edgeless undirected Hasse graph. Then it has a pair whose orientation probability in a uniform random linear extension belongs to the closed interval [1/3, 2/3]. There is no input order bound. This is the five-antichain, residual-singleton split of vertex integrity six, not the conjecture for all posets or even all vertex-integrity-six posets.

An exact structural reduction says that a counterexample with no isolated outsiders has at most **22 elements**, and at most **eight** vertices on its smaller signature side. A complete, directly replayable census covers all smaller signature side sizes zero through eight without using an external small-order dataset. The simpler census deliberately over-enumerates and is not cut-pruned by order 22.

## From Hasse structure to supports

Call the anchors A. Every outside vertex adjacent to no anchor is isolated, because the residual Hasse graph has no edges. Removing such vertices does not change the distribution on old extensions: each fixed extension has the same number of possible insertions. Each other outside vertex lies strictly below a nonempty set S of anchors, or strictly above such a set, but not both: the anchors are incomparable. Say that these are lower vertices L and upper vertices U. Each lower vertex is minimal, each upper vertex maximal, and any lower-to-upper comparison factors through an anchor in their intersecting supports. There are no other outside comparisons. These facts follow by taking saturated cover paths, which cannot visit two distinct anchors. On each side repeated supports give twins, and swapping twins gives probability exactly one half. Thus under the counterexample assumption each side is a family, not a multiset.

## Strong-majority order and a swapping lemma

Assume there is no balanced pair. Write x ≺ y if more than two-thirds of extensions have x before y. This orients every pair. If x ≺ y and y ≺ z, then the two events intersect in more than one-third of extensions, so x before z occurs in more than one-third, hence more than two-thirds by the counterexample assumption. Thus ≺ is a strict total order. It respects comparabilities.

A minimum l precedes a maximum u in ≺. Indeed swapping l and u in an extension that has u before l is always valid: l moves earlier and u moves later. The swap is an injection into extensions with l before u. That orientation therefore has probability at least one half and, in a counterexample, more than two-thirds. In particular the entire lower family comes before the entire upper family in ≺.

For two lower vertices l ≺ l', put D = S(l) minus S(l'). Consider an extension with l before l'. The swap moves l' earlier, which is always safe. If moving l later would violate a precedence, there must be a successor of l between l and l'. That successor is either an anchor or lies over an anchor a in S(l), so some such a is in the interval. It cannot be in S(l'), since the extension would then put l' before a. Thus any extension for which no member of D occurs before l' is swappable. The reverse orientation has probability less than one-third, so the total probability of blocked extensions with l before l' is more than one-third (subtract the cardinality of the reverse orientation using the injection). Consequently:

> If every differing anchor in D is after l' in the strong-majority order, then D has at least two members.

For if D is empty there is no blocking, and if D = {a}, all blocked extensions have a before l', an event of probability less than one-third. The dual statement holds for upper vertices upon reversing all orders. The swap arguments allow all implied outside comparisons, not just cover edges.

## Six cut cases

Label the anchors a₁, …, a₅ in the ≺ order. Choose q in 0,…,5 equal to the number of anchors before the last lower vertex in ≺; use q = 0 if there are no lower vertices. The upper vertices come after every lower vertex. For a lower support S, let c(S) = min(q, min(S)−1), where min(S) uses those indices. The actual number of anchors before this lower vertex is at most c(S). In one c-group, any two supports have all their elements after the first c anchors, and the later lower vertex is before every member of the two supports in ≺. Therefore their oriented support difference has size at least two by the preceding swap lemma. In particular the maximum of the two directed differences is at least two.

For c < q all supports in that group have first anchor a_(c+1). Delete the common anchor. This preserves directed differences and gives a family of subsets of the remaining 4−c labels, including the empty subset. For c = q, the supports are nonempty subsets of the final 5−q labels. Let f(r) and g(r) be maximum sizes of such families on r labels with empty subset respectively disallowed or allowed. A semantically complete clique enumeration on the at most 32 supports gives:

| r | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| f(r) upper bound | 0 | 1 | 1 | 2 | 3 | 6 |
| g(r) upper bound | 1 | 1 | 2 | 2 | 4 | 6 |

In [MajorityCuts.lean](MajorityCuts.lean), the completeness of the clique enumerator for every pairwise-compatible sublist is proved, then the finite bound table is checked by kernel evaluation. To see why a family is covered, list its distinct masks in increasing order. The resulting list is a sublist of the whole mask range, and the clique predicate is symmetric. The bound on lower vertices is T(q) = f(5−q) + sum of g(4−c) for c = 0,…,q−1. The order-dual upper bound is T(5−q): every upper vertex has at least q anchors before it originally, so at most 5−q anchors before it after reversal. The exact table is:

| q | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| T(q) | 6 | 7 | 8 | 9 | 10 | 10 |
| T(5−q) | 10 | 10 | 9 | 8 | 7 | 6 |
| Total bound | 16 | 17 | 17 | 17 | 17 | 16 |

This proves |L|+|U| ≤ 17 and min(|L|,|U|) ≤ 8. Both final inequalities are checked in Lean.

## Exact terminal census

By duality put the smaller side first. For two distinct lower supports S,T, the difference of their strict upper sets contains the anchors in S minus T and exactly the upper outsiders with support meeting S and avoiding T. If the anchor difference has two or more elements, it is not a chain. If it has one element a, all remaining elements of this difference are above a, and this difference is a chain exactly when at most one of those upper outsiders occurs. If the anchor difference is empty so is the whole difference. The dual reasoning treats upper pairs. When both directed differences for a same-side pair are chains, the pair satisfies the very-good-pair criterion of [Zaguia, Definition 5 and Theorem 2](https://arxiv.org/abs/1610.00809) and the input is already proved balanced.

The generator builds each possible first support family with k ≤ 8 up to simultaneous relabeling of the five anchors. It only prunes pairs that cannot avoid the very-good criterion even with all opposing supports available. Given each first family, it walks all cliques of the exact opposite compatibility graph of size at least k, pruning only when even including all remaining possible support vertices cannot rescue a fragile first-family pair. It checks the actual remainder when emitting each row. The branch with k = 0 enumerates all surviving one-sided instances, including the five-anchor antichain itself. See the [exact arithmetic report](../integrity-six-five-antichain-mid/README.md) for the 120 chamber integrals, GMP factorial basis, exact dyadic certificates and independent ideal-DP audits.

| Smaller side k | Retained rows | No balanced anchor pair |
|---:|---:|---:|
| 0 | 4,002 | 0 |
| 1 | 20,005 | 0 |
| 2 | 65,286 | 0 |
| 3 | 150,342 | 0 |
| 4 | 229,048 | 0 |
| 5 | 290,226 | 0 |
| 6 | 555,650 | 0 |
| 7 | 2,079,088 | 0 |
| 8 | 13,507,737 | 0 |
| Total | 16,901,384 | 0 |

This excludes every counterexample, including the one-sided cases. No larger census is required. [verify.sh](verify.sh) runs both Lean files and the exact replay from the existing pinned Lean project, with C++17, GMP and 64-bit Linux. On k ≤ 5 both the full GMP evaluator and dyadic evaluator are checked; prior full GMP runs on k = 6,7,8 independently match the same histograms.

## Verification and provenance

Interactive Gemini 4 Neon XHigh first proposed a 22-element reduction using signature differences. The present proof was independently reconstructed with one shared lower/upper cut, kernel-checked clique bounds, and a fresh end-to-end normalized census that closes the resulting finite problem. Lean checks the swap invariants on rank functions, exact finite-event intersection and blocker inequalities, completeness of the finite support-clique bounds, and final cut arithmetic. It does not check the cover-graph normalization or C++ census as an end-to-end Lean theorem. The full conjecture, comparable-anchor shapes and other residual splits are outside this report. We found no matching result in the primary literature searched; publication priority is not claimed.
