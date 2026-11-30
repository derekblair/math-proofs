# All five-anchor shapes with six strict comparisons

**Theorem.** Every finite poset with five anchors inducing exactly six strict comparisons and whose deletion leaves no edges in the undirected Hasse graph contains a 1/3–2/3 balanced pair. There is no input order cap.

Label the five anchors in a linear extension. Their strict relation is a subset of ten forward pairs, and can be checked for transitivity on the ten increasing triples. [SixShapeCatalogue.lean](SixShapeCatalogue.lean) kernel-checks that every transitive six-pair encoding belongs to one of these seven shapes or its dual. The [independent enumerator](audit_shapes.py) checks both completeness and inequivalence.

| Code | Strict anchor pairs |
|---|---|
| s06 | 01, 02, 03, 04, 12, 13 |
| s07 | 01, 02, 03, 04, 12, 32 |
| s08 | 01, 02, 03, 04, 12, 34 |
| s09 | 01, 02, 03, 12, 13, 23 |
| s10 | 01, 02, 03, 12, 13, 42 |
| s11 | 01, 02, 03, 12, 42, 43 |
| s12 | 01, 02, 03, 41, 42, 43 |

The [shared structural reduction](../integrity-six-five-four-relations/README.md) couples a single candidate anchor-majority order and a shared cut for minimal and maximal outside vertices, together with the [middle signature endpoint constraint](../integrity-six-five-three-relations/README.md). Removing isolates preserves old orientation probabilities. Repeated signatures give twins immediately. In a normalized counterexample the smaller extreme side has size at most eight and the combined extreme families have at most seventeen outsiders.

The [independent middle mask check](audit_frontier.py) enumerates all allowed distinct signature subsets and checks their canonical catalogues. Even s12, with 21 possible middle types, has at most nine middle outsiders in a surviving mask; the loose normalized order bound is 31. The census runs both orientations of the smaller side at every size zero through eight. The same very-good-pair filter and optimistic pruning are used as in the [verified preceding proof](../integrity-six-five-five-relations/README.md).

The factorial-basis evaluator computes all relevant anchor probabilities exactly with GMP. Remaining rows use the distinct literal recurrence on order ideals, with candidate precedence inserted and integer thirds checked. A 31-element factorial and threefold products fit in unsigned 128-bit arithmetic. Every unresolved-to-anchor input and literal output is matched in order, including duplicated normalized inputs when both sides have equal sizes.

| Shape | Retained rows | Anchor pass | Exact literal pass |
|---|---:|---:|---:|
| s06 | 10,188,735 | 9,371,143 | 817,592 |
| s07 | 10,042,665 | 8,870,644 | 1,172,021 |
| s08 | 3,077,146 | 2,787,763 | 289,383 |
| s09 | 429,398 | 347,120 | 82,278 |
| s10 | 6,148,459 | 5,303,850 | 844,609 |
| s11 | 26,017,778 | 18,706,628 | 7,311,150 |
| s12 | 71,107,638 | 70,582,059 | 525,579 |

There are zero unresolved rows after the literal recurrence. Independent Python checks recompute chamber totals and orientation values and a deterministic sample of the literal witnesses. Run [verify.sh](verify.sh) from the pinned Lean project to rebuild the shared exact code, run the exhaustive shape and orbit audits, and reproduce digests for all exact receipts. Lean checks the finite catalogue and cut preservation; the complete Hasse reduction and terminal C++ census are not fully formalized in Lean. No claim of publication priority is made.
