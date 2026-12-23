# PR #198 · Uniquely restricted matchings on clique expressions

**PARTIAL.** The paper proves recovery, a finite count identity and a relational acceptance theorem. The second formalization tranche starts at clean `f3516b3dadfd` with current master already included. It adds executable checks for individual relabelings and unions. The draft's parameterized algorithms and lower bounds remain outside the kernel results. The successor tranche starts at clean `94de0ee0f57a`, already containing current master at fetch. The predecessor review starts at clean `a2ad0c1be590` and merges master `0129199622de`. It checks the mathematical scope of the statements, without assessing priority.

[Paper](preprints/urm-clique-width/paper.pdf) · [TeX](preprints/urm-clique-width/paper.tex) · [Report and sources](research/reports/2026-11-29-urm-clique-width/) · [Axiom audit](research/reports/2026-11-29-urm-clique-width/Audit.lean)

## Claim map

| Draft claim | Kernel statement and remaining obligations |
|---|---|
| [README](research/reports/2026-11-29-urm-clique-width/README.md) §§1–2, one open port per label | `URMCliquePorts.twin_ports` swaps mates under a twin hypothesis. `ports_card_le` bounds a supplied finite crossing set. New `URMPortEncoding.outside` derives the twin premise by induction on a context of sibling unions, renamings and joins. `port` and `unique_bounded` specialize to a unique perfect matching on the active universe. |
| Canonical annotation and exact counting | New `partial_pairing` gives a partial bijection of child labels. `decode` proves agreement of internal edges from equal records. `encode_injective` and `count_codes` preserve the cardinality of a supplied finite family. The binary skeleton carries membership proofs for a supplied family of labeled cuts. For unique matchings, each such cut needs a valid ancestor context. `count_active` tags codes by the covered set, preserving the count across sets given restricted trees. The successor derives the restricted trees from raw terms and proves a relational converse below. The counting recurrence remains open. |
| §3, fixed bridge verifier | `no_lone_disagreement_cut` excludes a lone crossing on the disagreement set. New `hereditary_sound` proves the closed-set test implies uniqueness directly. `unique_of_ranked_bridges` separately suffices under the ranked path exclusion hypothesis. `UniqueMate.restrict` extends competitors by the original matching off a closed set. Kotzig bridge existence and the MSO compiler remain open. |
| §4, FPT by clique-width or rank-width | No type construction, decomposition algorithm, optimization, histogram, prefix counting, rank/unrank, uniform sampling or bit-time theorem. Vertex charging alone does not establish these claims. |
| §5 and [weighted report](research/reports/2026-11-29-urm-clique-width/WEIGHTED-URM-CLIQUE-WIDTH.md) | `URMWeightedSelector.acyclic_iff_sync` and `assignmentEquivClique` handle eligible assignments and their abstract block arcs. Missing are the bipartite matching correspondence, linear expression size, ceiling and purity, known-optimum fallback, strict weights, poset variants and W[1]/#W[1] transfers. |
| §6 and [fast algorithm](research/reports/2026-11-29-urm-clique-width/FAST-CLIQUE-WIDTH.md) | `URMHubThreshold.hubRoute`, `joinLive_iff_finite` and `routeProfiles` cover common witnesses, nonempty complete joins and path expansion. New `connectivity_iff` requires both local edge simulations and a retraction. It does not construct them for membership chains, lexicographic thresholds or selected deletions. The extrema recurrences, Kruskal compression, signed rank cancellation, optimizer, explicit exponent and ETH lower bound remain written arguments. |
| §7 and [weight boundary](research/reports/2026-11-29-urm-clique-width/URM-EXPRESSION-WEIGHT-BOUNDARY.md) | New `URMExpressionWeights.annotation_exists` uses disjoint injective endpoint maps and a default. `annotation_unique` gives agreement only on covered vertices. `objective_decomposition` reindexes integer sums assuming the weight split. Missing are disjoint-high hardness, Gaussian recognition, rectangle construction, role-aware optimization and its runtime. |

## Successor proof boundary

* [URMTerm](research/reports/2026-11-29-urm-clique-width/URMTerm.lean) defines raw vertex, union, rename and join syntax. Validity checks disjoint supports. `Term.extract` noncomputably constructs child contexts for a restriction along an embedding. `Term.tree` specializes to any covered subset of the support, including the empty set. Joins allow arbitrary label relations. The port theorem assumes symmetry of the resulting graph.
* [URMRun](research/reports/2026-11-29-urm-clique-width/URMRun.lean) checks a relation witness on the unary-suppressed skeleton. Each fork checks free endpoints, port injectivity, partial bijectivity and exact record equality. `cross_iff` recovers the crossing bits. `run_functional` derives single-valuedness, and `realize` constructs the perfect mate map from a symmetric loopless total run contained in the final graph. `run_encode` supplies the reverse direction for bounded matchings.
* `accepted_iff` and `accepted_bijective` use a global test over binary relations (`Only`). This establishes a semantic bijection for each covered set. The relational skeleton still suppresses unary nodes. The separate finite transitions below have not been composed into a verified raw-term evaluator. The global test has not been replaced by the MSO₁ bridge formula.
* [URMRestriction](research/reports/2026-11-29-urm-clique-width/URMRestriction.lean) proves closed-subset uniqueness and specializes the earlier hereditary soundness result to the mate-map interface.

## Executable transitions

[URMTransitions](research/reports/2026-11-29-urm-clique-width/URMTransitions.lean) represents occupied labels by a finite set. Failure is distinct from successful empty output. The code needs decidable equality of labels. The specification `Tracks` requires both exact coverage and injectivity on open vertices.

* `rename_spec` equates success at each output with tracking after relabeling. The cardinality test detects exactly the collisions on occupied labels.
* `legal_spec` checks both projections against the child states and enforces a partial bijection. `residual` identifies the surviving labels on one side.
* `fork_spec` assumes disjoint supports, a common label map, tracked children, an involution and its exact crossing record. It proves success at each output iff that output tracks the union. Neither record correctness nor final graph adjacency follows from the local tests.

## Third tranche at 94e47400e118

Master 0129199622de was already included. The [paper supplement](research/reports/2026-11-29-urm-clique-width/RECORDS.md)
gives the invariant and round-trip argument for a [Python reference decoder](research/reports/2026-11-29-urm-clique-width/urm_records.py).
It reads the covered set and one label relation per union in postorder.
It stores explicit vertices, checks the final edges at the root and leaves
uniqueness to a separate test. The published TeX and PDF are unchanged.
The Lean evaluator and proof of record correctness remain open.

The [extended replay](research/reports/2026-11-29-urm-clique-width/port-grammar-replay.py)
checks reconstruction on all 16,976 generated states, including open ones,
and compares the uniqueness-filtered output against ordinary matchings
on all 183 expressions. Independently, all 69,632 combinations of covered
sets and two-label relation streams on three fixed terms gave 13 successful
decodings before uniqueness filtering. Each re-encoded exactly and the
multiplicities agreed with the endpoint generator. Eleven invalid inputs
were rejected and a delayed join succeeded.

No Lean build, expanded audit or kernel replay ran in the third tranche.
At the first disk check 104,232,424 KiB were available, below the predecessor's
100 GiB stop threshold (104,857,600 KiB). No Lean files changed. The build
results below refer to earlier revisions.

## Local evidence

All 11 Python and 3 JavaScript programs passed again in this tranche. These finite experiments exercise the constructions, without proving the asymptotic claims.

| Fixtures | Observed results |
|---|---|
| Two port grammars | 183 expressions, 16,976 candidates, 864 URMs and 450 expressions, 11,703 matchings, 2,583 URMs |
| Forest reference, hub sparsifier, fixed matching | 4,113 graphs, 10,000 gluings, 49,744 threshold comparisons on 6,218 bounded cases, 221 fixed matchings on 40 parses with 2,174 symbolic merges |
| Weighted, fallback, strict, independent support, linear expression | 126 inputs with 72,015 matchings, 4,128 target cases, 4,152 fallback cases, 132 strict histograms, 4,096 supports, 255 expressions |
| Gaussian and roles | 216 positive and 89 corrupted fixtures, 175 tagged instances |
| Private highs and strict three-color | 4,096 graphs, 277,016 high selections, 103,663 low extensions including 39,573 repeated coordinates, 86 brute checks, 1,010 strict cases and 14 fallback cases |

## Build and replay

Lean 4.35.0 compiled all ten proof modules into an initially empty output directory with `--trust=0 -DwarningAsError=true -j2`. The predecessor checked nine cached dependency revisions against the manifest. The local run used their compiled libraries directly. [check.sh](research/reports/2026-11-29-urm-clique-width/check.sh) gives the corresponding Lake environment procedure for a populated checkout.

The preceding tranche added four named theorems in URMTransitions. The expanded audit and replay did not run. Free space fell rapidly toward the build floor. When the lock became available again, the precautionary 110 GB guard exited before the audit with 109.27 GB free. No updated declaration total or axiom union is claimed. The eleven Lean sources passed a scoped scan for proof placeholders, native decision shortcuts, unsafe declarations and new axioms. Run the updated check script to complete the audit and replay when disk headroom permits.

### Historical evidence at f3516b3dadfd

The following counts and replay cover only the nine predecessor modules.

| Module | Declarations | Theorem declarations including generated results |
|---|---:|---:|
| URMCliquePorts | 15 | 8 |
| URMPortEncoding | 93 | 28 |
| URMBridgeVerifier | 11 | 9 |
| URMWeightedSelector | 54 | 21 |
| URMExpressionWeights | 3 | 3 |
| URMHubThreshold | 8 | 7 |
| URMTerm | 96 | 51 |
| URMRun | 52 | 28 |
| URMRestriction | 5 | 3 |
| Total | 337 | 158 |

The predecessor audit traversed all 337 declarations. The axiom union was exactly `propext`, `Classical.choice` and `Quot.sound`. The ten Lean sources contain no `sorry`, `admit`, `native_decide`, unsafe declarations or new axioms. Kernel replay with `leanchecker -v` passed individually on each fresh module and the audit against their imports. The predecessor’s separate attempt to replay the entire dependency closure with `leanchecker --fresh -v Audit` timed out after 900 seconds. No full dependency replay is claimed.

Paper PDF · 5 pages · SHA-256 `96199181b383ac8f27627db90a3f818d62af0dbfaedb3858c9e656b58dc50584`
