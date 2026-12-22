# PR #198 · Uniquely restricted matchings on clique expressions

**PARTIAL.** The paper proves a recovery theorem and a finite count identity. The draft's parameterized algorithms and lower bounds remain outside the kernel results. This review starts at clean `a2ad0c1be590` and merges master `0129199622de`. It checks the mathematical scope of the statements, without assessing priority.

[Paper](preprints/urm-clique-width/paper.pdf) · [TeX](preprints/urm-clique-width/paper.tex) · [Report and sources](research/reports/2026-11-29-urm-clique-width/) · [Axiom audit](research/reports/2026-11-29-urm-clique-width/Audit.lean)

## Claim map

| Draft claim | Kernel statement and remaining obligations |
|---|---|
| [README](research/reports/2026-11-29-urm-clique-width/README.md) §§1–2, one open port per label | `URMCliquePorts.twin_ports` swaps mates under a twin hypothesis. `ports_card_le` bounds a supplied finite crossing set. New `URMPortEncoding.outside` derives the twin premise by induction on a context of sibling unions, renamings and joins. `port` and `unique_bounded` specialize to a unique perfect matching on the active universe. |
| Canonical annotation and exact counting | New `partial_pairing` gives a partial bijection of child labels. `decode` proves agreement of internal edges from equal records. `encode_injective` and `count_codes` preserve the cardinality of a supplied finite family. The binary skeleton carries membership proofs for a supplied family of labeled cuts. For unique matchings, each such cut needs a valid ancestor context. `count_active` tags codes by the covered set, preserving the count across sets given restricted trees. Extraction from raw syntax, a local transition language with a converse and a counting recurrence remain open. |
| §3, fixed bridge verifier | `no_lone_disagreement_cut` excludes a lone crossing on the disagreement set. New `hereditary_sound` proves the closed-set test implies uniqueness directly. `unique_of_ranked_bridges` separately suffices under the ranked path exclusion hypothesis. Neither supplies Kotzig's converse or an MSO compiler. |
| §4, FPT by clique-width or rank-width | No type construction, decomposition algorithm, optimization, histogram, prefix counting, rank/unrank, uniform sampling or bit-time theorem. Vertex charging alone does not establish these claims. |
| §5 and [weighted report](research/reports/2026-11-29-urm-clique-width/WEIGHTED-URM-CLIQUE-WIDTH.md) | `URMWeightedSelector.acyclic_iff_sync` and `assignmentEquivClique` handle eligible assignments and their abstract block arcs. Missing are the bipartite matching correspondence, linear expression size, ceiling and purity, known-optimum fallback, strict weights, poset variants and W[1]/#W[1] transfers. |
| §6 and [fast algorithm](research/reports/2026-11-29-urm-clique-width/FAST-CLIQUE-WIDTH.md) | `URMHubThreshold.hubRoute`, `joinLive_iff_finite` and `routeProfiles` cover common witnesses, nonempty complete joins and path expansion. New `connectivity_iff` requires both local edge simulations and a retraction. It does not construct them for membership chains, lexicographic thresholds or selected deletions. The extrema recurrences, Kruskal compression, signed rank cancellation, optimizer, explicit exponent and ETH lower bound remain written arguments. |
| §7 and [weight boundary](research/reports/2026-11-29-urm-clique-width/URM-EXPRESSION-WEIGHT-BOUNDARY.md) | New `URMExpressionWeights.annotation_exists` uses disjoint injective endpoint maps and a default. `annotation_unique` gives agreement only on covered vertices. `objective_decomposition` reindexes integer sums assuming the weight split. Missing are disjoint-high hardness, Gaussian recognition, rectangle construction, role-aware optimization and its runtime. |

## Local evidence

All 11 Python and 3 JavaScript programs passed. These finite experiments exercise the constructions, without proving the asymptotic claims.

| Fixtures | Observed results |
|---|---|
| Two port grammars | 183 expressions, 16,976 candidates, 864 URMs and 450 expressions, 11,703 matchings, 2,583 URMs |
| Forest reference, hub sparsifier, fixed matching | 4,113 graphs, 10,000 gluings, 49,744 threshold comparisons on 6,218 bounded cases, 221 fixed matchings on 40 parses with 2,174 symbolic merges |
| Weighted, fallback, strict, independent support, linear expression | 126 inputs with 72,015 matchings, 4,128 target cases, 4,152 fallback cases, 132 strict histograms, 4,096 supports, 255 expressions |
| Gaussian and roles | 216 positive and 89 corrupted fixtures, 175 tagged instances |
| Private highs and strict three-color | 4,096 graphs, 277,016 high selections, 103,663 low extensions including 39,573 repeated coordinates, 86 brute checks, 1,010 strict cases and 14 fallback cases |

## Build and replay

Lean 4.35.0 compiled all five original modules, the new port encoding and the audit into an empty output directory with `--trust=0 -DwarningAsError=true -j2`. All nine cached dependency checkouts matched the manifest revisions with clean tracked files. The local run used their compiled libraries directly. [check.sh](research/reports/2026-11-29-urm-clique-width/check.sh) gives the corresponding Lake environment procedure for a populated checkout.

| Module | Declarations | Theorem declarations including generated results |
|---|---:|---:|
| URMCliquePorts | 15 | 8 |
| URMPortEncoding | 93 | 28 |
| URMBridgeVerifier | 11 | 9 |
| URMWeightedSelector | 54 | 21 |
| URMExpressionWeights | 3 | 3 |
| URMHubThreshold | 8 | 7 |
| Total | 184 | 76 |

The audit traversed all 184 declarations. The axiom union was exactly `propext`, `Classical.choice` and `Quot.sound`. The seven Lean sources contain no `sorry`, `admit`, `native_decide`, unsafe declarations or new axioms. Kernel replay with `leanchecker -v` passed individually on each fresh module and the audit against their imports. A separate attempt to replay the entire dependency closure with `leanchecker --fresh -v Audit` timed out after 900 seconds. No full dependency replay is claimed.

Paper PDF · 3 pages · SHA-256 `dfbed6d6010e75518cf2bf3ff5ab4e78ee71110967eff2af87e9e47559a05e00`
