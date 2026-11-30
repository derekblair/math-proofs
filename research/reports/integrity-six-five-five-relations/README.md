# Five anchors with exactly five strict comparisons

**Theorem, without an input order cap.** Let a finite poset contain five anchors inducing exactly five strict comparisons. If deleting those anchors leaves no edges in the undirected Hasse graph, the poset has a balanced pair for the 1/3–2/3 conjecture.

## Exhaustive anchor classification

A linear extension of the five anchors encodes their strict relation as a subset of ten forward ordered pairs. The transitivity condition is checked on every increasing triple. [FiveShapeCatalogue.lean](FiveShapeCatalogue.lean) checks in the kernel that every transitive five-pair code is isomorphic to one of the six representatives below or its order dual. A separate Python enumeration checks that the six forms are inequivalent and exhaustive.

| Code | Strict pairs (labels 0 through 4) |
|---|---|
| s00 | 01, 02, 03, 04, 12 |
| s01 | 01, 02, 03, 12, 13 |
| s02 | 01, 02, 03, 12, 32 |
| s03 | 01, 02, 03, 12, 42 |
| s04 | 01, 02, 03, 12, 43 |
| s05 | 01, 02, 03, 41, 42 |

## Complete normalized reduction

The [common-cut proof](../integrity-six-five-four-relations/README.md) already applies to arbitrary anchor orders. Under the counterexample assumption, each middle outsider (with both predecessor and successor anchors) has a unique full signature, and its allowed endpoint-group neighbors must pass the rare-blocker condition in at least one common anchor-majority order. That same order and a cut q must also satisfy compatible outer-support groups simultaneously. The combined outer family has size at most seventeen, at most ten on either side, and a smaller side of size at most eight.

Our [independent middle-mask checker](audit_frontier.py) exhausts all subsets of the allowable distinct middle types and all linear orders of the five anchors respecting the induced order. It computes the exact orbits of masks passing the endpoint filter and compares them to the tabulated masks for each shape. There are at most seven middle outsiders in this normalized range, so the loose order bound is 29. Duplicate normalized encodings can occur when both outer sides have equal size; coverage and the witness check do not rely on uniqueness across such rows.

The batched generator builds all available first and second families for both directions and smaller-side sizes zero through eight. For every candidate it intersects the possible common anchor-order and cut choices, safely dropping a branch only when no choice remains. It also uses the conservative very-good-pair filter and the optimistic partial-witness guard from the preceding proofs. The same exact generator is used in batch and single-profile modes. The Lean catalogue checks the finite anchor encodings and proves the intersection preservation rule; the full poset normalization uses the preceding written proofs. An additional 432 strata agree exactly with isolated profile processes; see batch-audit.txt.

## Exact terminal replay

The chamber evaluator uses GMP factorial-basis counts with signed interval expansion for middle outsiders. Its dyadic screen is exact and is followed by full exact GMP when needed. If no incomparable anchor pair balances, the independent literal ideal recurrence inserts a precedence constraint for each eligible candidate pair and counts minimum-deletion paths. The literal evaluator can skip the already-tested anchor pairs and any directly or transitively comparable pair. All relevant 29-element factorial bounds and threefold orientation counts fit in unsigned 128-bit arithmetic.

| Shape | Retained rows | Anchor pass | Exact literal pass | Unresolved |
|---|---:|---:|---:|---:|
| s00 | 23,565,119 | 23,105,327 | 459,792 | 0 |
| s01 | 1,143,968 | 1,014,945 | 129,023 | 0 |
| s02 | 1,122,170 | 1,096,946 | 25,224 | 0 |
| s03 | 9,256,912 | 5,969,180 | 3,287,732 | 0 |
| s04 | 3,648,178 | 3,005,521 | 642,657 | 0 |
| s05 | 30,790,203 | 29,721,658 | 1,068,545 | 0 |
| Total | 69,526,550 | 63,913,577 | 5,612,973 | 0 |

The generated input rows and literal output witness rows are reconciled exactly in order. Independent Python computations audit chamber totals and orientations and recompute 1,392 literal witness counts across all six shapes. Run [verify.sh](verify.sh) from the pinned Lean project to rebuild all sources, reproduce the exact final reports, and compare their digests without committing the raw witness streams. The complete terminal census is not formally verified in Lean. With the earlier reports, this closes all twenty dual-orbit shapes with at most five comparisons. It does not settle all five-anchor shapes or the unrestricted conjecture; no publication priority is claimed.
