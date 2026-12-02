# The 1/3–2/3 conjecture for Hasse-graph vertex cover at most five

**Theorem.** Every finite nonchain poset whose undirected Hasse graph has a vertex cover of size at most five has a 1/3–2/3 balanced pair. There is no bound on the original number of elements. The proof is computer-assisted; it does not settle the unrestricted conjecture or every vertex-integrity-six split.

## From a vertex cover to a finite certificate

For a poset with at least five elements enlarge any cover of size at most five to a set of exactly five anchors. Every Hasse edge has an endpoint in the anchor set. Thus outside vertices are singleton residual components and all their comparisons factor through the anchors. Discard isolated outsiders without changing the distribution on old linear extensions; duplicate anchor signatures already provide a balanced pair by swapping twins. The small cases with fewer than five elements use [the exact Lean-checked forward relation enumeration](SmallForwardOrders.lean): after fixing a linear extension for labelling, a strict relation is a transitive subset of the forward pairs. The checker enumerates all permutations and tests the two inclusive integer thirds inequalities on every nonchain relation of orders zero through four.

For the remaining posets, let the strong-majority order compare orientations having probability exceeding two-thirds, under the assumption that no balanced pair exists. It is transitive and total. The [extreme-side cut proof](../integrity-six-five-antichain-full/README.md) shows that the total number of minimal and maximal outsiders with one-sided signatures is at most seventeen, at most ten on either side, with the smaller side at most eight. Minimal and maximal are always relative to the whole poset; middle outsiders have both a predecessor anchor and a successor anchor.

The [middle-endpoint restriction](../integrity-six-five-three-relations/README.md) follows from the two-sided rank swap. When two distinct middle signatures share last predecessor and first successor anchors in the strong-majority order, their directed exclusive blocker counts cannot both be at most one. The [common-cut proof](../integrity-six-five-four-relations/README.md) keeps the same one possible anchor-majority order for this middle restriction and the extreme-side groups. These reductions use only anchor factorization, so apply to every order on five anchors.

Independently checking the middle-mask catalogues over all shape classes leaves at most ten middle outsiders. Hence any counterexample after isolate removal would have order at most 5 + 17 + 10 = 32. More importantly the proof exhausts all actual normalized types. Merely proving a bound without enumerating those types would not suffice for the theorem.

## All 39 anchor shapes, up to duality

The shape classifier labels five anchors by a linear extension and encodes their strict pair relation by a subset of the ten ascending pairs. A candidate must satisfy transitivity on each increasing triple. Exhaustive [independent shape enumeration](audit_shapes.py) gives counts 1, 1, 2, 4, 6, 6, 7, 5, 4, 2, 1 for zero through ten strict pairs, respectively; that is 39 representatives up to relabeling and duality.

| Strict anchor pairs | Dual-orbit shapes | Certificate |
|---|---:|---|
| 0 | 1 | [Antichain](../integrity-six-five-antichain-full/README.md) |
| 1 | 1 | [One comparison](../integrity-six-five-one-relation/README.md) |
| 2 | 2 | [Two comparisons](../integrity-six-five-two-relations/README.md) |
| 3 | 4 | [Three comparisons](../integrity-six-five-three-relations/README.md) |
| 4 | 6 | [Four comparisons](../integrity-six-five-four-relations/README.md) |
| 5 | 6 | [Five comparisons](../integrity-six-five-five-relations/README.md) |
| 6 | 7 | [Six comparisons](../integrity-six-five-six-relations/README.md) |
| 7 through 10 | 12 | This report |

[HighShapeCatalogue.lean](HighShapeCatalogue.lean) checks the last twelve orbits in the Lean kernel. Independent Python checks the exact middle-mask orbit sets for each high-comparison shape. For both choices of smaller side, the shared generator applies the common-cut test, the very-good-pair filter and the optimistic partial-witness guard, and enumerates every surviving normalized candidate. The factorial-basis chamber evaluator uses exact GMP counts and rigorously outward dyadic comparisons. The independent literal verification checks each unresolved-to-anchor case by counting minimum-deletion paths in the order ideal lattice, with one extra precedence constraint for the trial orientation. The bounds for 32 vertices and threefold products fit in unsigned 128 bits. Input and witness rows are matched exactly and independent Python audits both kinds of computation.

## Exact results for the last twelve shapes

| Shape | Retained rows | Anchor pass | Literal balanced pass | Chains excluded |
|---|---:|---:|---:|---:|
| s13 | 7,668,368 | 7,499,804 | 168,564 | 0 |
| s14 | 2,900,642 | 2,252,894 | 647,748 | 0 |
| s15 | 9,698,204 | 6,578,273 | 3,119,931 | 0 |
| s16 | 6,709,646 | 6,588,664 | 120,982 | 0 |
| s17 | 27,542,726 | 23,638,391 | 3,904,335 | 0 |
| s18 | 5,092,987 | 3,064,220 | 2,028,767 | 0 |
| s19 | 4,713,736 | 2,730,978 | 1,982,758 | 0 |
| s20 | 4,880,552 | 4,261,397 | 619,155 | 0 |
| s21 | 5,284,394 | 4,672,772 | 611,622 | 0 |
| s22 | 1,384,334 | 916,549 | 467,785 | 0 |
| s23 | 1,284,715 | 825,428 | 459,287 | 0 |
| s24 | 512,770 | 0 | 512,674 | 96 |
| Total | 77,673,074 | 63,029,370 | 14,643,608 | 96 |

Every nonchain terminal case is certified: 77,672,978 rows, counting duplicate normalized inputs when present. Exactly 96 rows are total orders, all with chain-shaped anchors in s24. These are classified separately: the literal checker verifies total comparability in the predecessor closure and independently confirms exactly one linear extension. Python rechecks every chain exclusion rather than sampling them.

The raw witness streams are not checked in. [verify.sh](verify.sh) reconstructs and cross-checks all runs, including the finite Lean catalogues, and verifies digests of the exact receipts. The proof uses exact reproducible searches; dividing lines between the Lean-checked invariants, finite catalogues, and the complete terminal C++ search are explicit. The full theorem is not formally checked end to end in Lean, and no first-publication priority is claimed.
