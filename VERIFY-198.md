# PR #198 · Uniquely restricted matchings on clique expressions

**PARTIAL.** The sixth tranche starts at `7242ba636f75`, including master `0129199622de`. It adds direct validation on arbitrary active sets and streams, an exhaustive histogram with exact multiplicities and a finite rejection-sampling identity. Soundness of the local grammar alone and parameterized bit time remain open. No priority assessment is made.

[Paper](preprints/urm-clique-width/paper.pdf) · [TeX](preprints/urm-clique-width/paper.tex) · [Report and sources](research/reports/2026-11-29-urm-clique-width/) · [Axiom audit](research/reports/2026-11-29-urm-clique-width/Audit.lean)

## Claim map

| Draft claim | Kernel statement and remaining obligations |
|---|---|
| [README](research/reports/2026-11-29-urm-clique-width/README.md) §§1–2, one open port per label | `URMCliquePorts.twin_ports` swaps mates under a twin hypothesis. `ports_card_le` bounds a supplied finite crossing set. New `URMPortEncoding.outside` derives the twin premise by induction on a context of sibling unions, renamings and joins. `port` and `unique_bounded` specialize to a unique perfect matching on the active universe. |
| Canonical annotation and exact counting | New `partial_pairing` gives a partial bijection of child labels. `decode` proves agreement of internal edges from equal records. `encode_injective` and `count_codes` preserve the cardinality of a supplied finite family. The binary skeleton carries membership proofs for a supplied family of labeled cuts. For unique matchings, each such cut needs a valid ancestor context. `count_active` tags codes by the covered set, preserving the count across sets given restricted trees. The successor derives the restricted trees from raw terms and proves a relational converse below. A generic histogram recurrence is now proved. The sixth tranche instantiates it for exhaustive global validation. The bounded local grammar instance remains open. |
| §3, fixed bridge verifier | `no_lone_disagreement_cut` excludes a lone crossing on the disagreement set. New `hereditary_sound` proves the closed-set test implies uniqueness directly. `unique_of_ranked_bridges` separately suffices under the ranked path exclusion hypothesis. `UniqueMate.restrict` extends competitors by the original matching off a closed set. `bridges_of_unique` now supplies necessity. `channels_unique` compiles a set-only version on two supplied join channels. |
| §4, FPT by clique-width or rank-width | The bounded translation, exhaustive census and finite-state histogram are separate. Missing are a proof for arbitrary grammar derivations, a bounded local URM histogram, decomposition, efficient prefix counting and rank/unrank, an end-to-end random-bit sampler and the FPT bit-time theorem. Vertex charging alone does not establish these claims. |
| §5 and [weighted report](research/reports/2026-11-29-urm-clique-width/WEIGHTED-URM-CLIQUE-WIDTH.md) | `URMWeightedSelector.acyclic_iff_sync` and `assignmentEquivClique` handle eligible assignments and their abstract block arcs. Missing are the bipartite matching correspondence, linear expression size, ceiling and purity, known-optimum fallback, strict weights, poset variants and W[1]/#W[1] transfers. |
| §6 and [fast algorithm](research/reports/2026-11-29-urm-clique-width/FAST-CLIQUE-WIDTH.md) | `URMHubThreshold.hubRoute`, `joinLive_iff_finite` and `routeProfiles` cover common witnesses, nonempty complete joins and path expansion. New `connectivity_iff` requires both local edge simulations and a retraction. It does not construct them for membership chains, lexicographic thresholds or selected deletions. The extrema recurrences, Kruskal compression, signed rank cancellation, optimizer, explicit exponent and ETH lower bound remain written arguments. |
| §7 and [weight boundary](research/reports/2026-11-29-urm-clique-width/URM-EXPRESSION-WEIGHT-BOUNDARY.md) | New `URMExpressionWeights.annotation_exists` uses disjoint injective endpoint maps and a default. `annotation_unique` gives agreement only on covered vertices. `objective_decomposition` reindexes integer sums assuming the weight split. Missing are disjoint-high hardness, Gaussian recognition, rectangle construction, role-aware optimization and its runtime. |

## Successor proof boundary

* [URMTerm](research/reports/2026-11-29-urm-clique-width/URMTerm.lean) defines raw vertex, union, rename and join syntax. Validity checks disjoint supports. `Term.extract` noncomputably constructs child contexts for a restriction along an embedding. `Term.tree` specializes to any covered subset of the support, including the empty set. Joins allow arbitrary label relations. The port theorem assumes symmetry of the resulting graph.
* [URMRun](research/reports/2026-11-29-urm-clique-width/URMRun.lean) checks a relation witness on the unary-suppressed skeleton. Each fork checks free endpoints, port injectivity, partial bijectivity and exact record equality. `cross_iff` recovers the crossing bits. `run_functional` derives single-valuedness, and `realize` constructs the perfect mate map from a symmetric loopless total run contained in the final graph. `run_encode` supplies the reverse direction for bounded matchings.
* `accepted_iff` and `accepted_bijective` use a global test over binary relations (`Only`). This establishes a semantic bijection for each covered set. The relational skeleton still suppresses unary nodes. The fourth tranche treats raw terms and the monadic bridge test separately from this skeleton.
* [URMRestriction](research/reports/2026-11-29-urm-clique-width/URMRestriction.lean) proves closed-subset uniqueness and specializes the earlier hereditary soundness result to the mate-map interface.

## Executable transitions

[URMTransitions](research/reports/2026-11-29-urm-clique-width/URMTransitions.lean) represents occupied labels by a finite set. Failure is distinct from successful empty output. The code needs decidable equality of labels. The specification `Tracks` requires both exact coverage and injectivity on open vertices.

* `rename_spec` equates success at each output with tracking after relabeling. The cardinality test detects exactly the collisions on occupied labels.
* `legal_spec` checks both projections against the child states and enforces a partial bijection. `residual` identifies the surviving labels on one side.
* `fork_spec` assumes disjoint supports, a common label map, tracked children, an involution and its exact crossing record. It proves success at each output iff that output tracks the union. Neither record correctness nor final graph adjacency follows from the local tests.

## Sixth tranche at 7242ba636f75

* [URMValidate](research/reports/2026-11-29-urm-clique-width/URMValidate.lean) proves `readMate_encode` and `validate_spec` on any subset of a valid support with decidable symmetric final graph. The validator reads one function from the endpoint table, tests involution, absence of loops, adjacency and the hereditary sentence on the subtype, then compares the complete regenerated stream. It needs no enumeration of mate functions. It still enumerates subsets for the sentence. Acceptance together with the decoded function is equivalent to unique matching and exact encoding, even on malformed inputs.
* [URMStreamCount](research/reports/2026-11-29-urm-clique-width/URMStreamCount.lean) proves `tape_count` for valid full terms. The true bin of a Boolean choice plan over all covered sets and all fixed-length record vectors counts each URM passing any Boolean filter once. A false sentinel contributes nothing to that bin. The inverse maps read and write whole tapes. This includes arbitrary prefix filters. The plan uses an exhaustive list and global validation. No theorem identifies its derivations with local fork and rename choices.
* [URMDraw](research/reports/2026-11-29-urm-clique-width/URMDraw.lean) proves `ticket`, `rejected` and `transcripts` for any indexing equivalence, including `indexing` for the filtered census. With n tickets fitting in b bits, each outcome has exactly (2^b − n)^r transcripts with r preceding rejected blocks. The theorem counts finite transcripts. Independence, almost-sure termination, expected bit cost and efficient expression-order indexing remain outside the result.
* Still needed are a local derivation correspondence without re-encoding, finite-state active-set tests coupled to that grammar, their histogram multiplicities and the remaining algorithmic, weighted and hardness obligations in the claim map.

## Fifth tranche at dcdb9fb6b137

* [URMEndpoints](research/reports/2026-11-29-urm-clique-width/URMEndpoints.lean) proves `endpoints_spec` for an arbitrary unused suffix. The decoder retains inactive loops, excludes already paired endpoints and connects the remaining label tables in both directions. Its guarantee concerns the stream of a safe involution on a valid term. Malformed input requires validation.
* [URMDecorate](research/reports/2026-11-29-urm-clique-width/URMDecorate.lean) reads the covered set and stream directly. `translate_spec` proves exact graph and nonloop mate channels on the support, term validity, label invariants and suffix preservation. The palette is the base label times three bits. `decorated_test` composes the translation with the bridge automaton for a supplied tracked perfect matching on the full universe. Neither theorem derives a matching from arbitrary choices passing local checks.
* [URMCensus](research/reports/2026-11-29-urm-clique-width/URMCensus.lean) enumerates dependent pairs of covered sets and functions. Given a valid full term and decidable symmetric copy of its graph, `census_spec` identifies exactly the URMs. `census_count` allows any Boolean filter and `prefix_count` fixes a covered set and postorder prefix. `census_opt` characterizes the maximum natural score by all its upper bounds. `indexing` and `one_ticket` give an ordered equivalence and one preimage per filtered matching under a supplied total order. These are exhaustive results. The order need not be the expression order and there is no random-bit generator.
* Remaining composition work includes enforcing adjacency, totality and uniqueness on the active subset for arbitrary generated streams, proving their multiplicities and instantiating the histogram. The decomposition, bit-cost, weighted and hardness gaps in the claim map remain.

## Fourth tranche at a7802733f40b

The following modules are in the [report directory](research/reports/2026-11-29-urm-clique-width/).

* `URMEvaluator` computes a supported label table and the exact crossing record of a candidate involution, allowing fixed points for inactive vertices. `evaluate_sound`, `evaluate_complete` and `URMRecords.evaluate_safe` characterize successful runs by tracking at each node.
* `URMRecords.stream_agree` recovers internal pairs even for open subterms by splitting a postorder stream at term-determined offsets. `reconstruct` proves singleton output for an encoded, closed candidate on a valid full-support term. The Lean search enumerates functions. The endpoint decoder in the Python supplement is a different implementation.
* `URMKotzig.bridges_of_unique` converts mate functions to unordered edge sets, uses [the treewidth proof](lean/MathProofs/URMTreewidth/Kotzig.lean) on each closed subset and takes the reachable side after deleting a matched bridge. `URMBipartite` gives a separate stronger leaf conclusion in the bipartite case. `URMSentence` defines a scoped monadic formula with a mate function. `URMFinite.test_bridges` verifies exhaustive evaluation by finite subset enumeration.
* `URMGraph` derives tracking from context port injectivity. `URMAccept.accept_spec` checks all-active streams. `URMActive.acceptedOn_spec` covers any finite subset of a valid term's support. Given a decidable copy of symmetric final adjacency, a subtype function is returned exactly when it is the unique perfect matching on that subset and its extension has the given stream. This checks adjacency at the root.
* `URMCompiler.compile_spec` constructs finite automata by products, complementation and powerset projection. Validity lets two independent child markings combine. `URMBridgeQuery` forbids sets separating two crossing sources or two crossing targets. `URMLinks.channels_unique` realizes the marked-edge predicates with two label sets and a truth value per atom. It assumes full support, a finite palette, symmetric graph adjacency and a second decoded relation already equal to a perfect mate graph. The construction uses classical instances for propositional relations. It proves finite-state recognition without an extracted running time.
* `URMHistogram.Plan.aggregate` proves the generic finite-state recurrence against any natural terminal payoff. `closed_count` counts successful empty outputs with multiplicity. A derivation need not pass the graph test. At this revision both the bounded translation and the language correspondence were open.

## Third tranche at 94e47400e118

Master 0129199622de was already included. The [paper supplement](research/reports/2026-11-29-urm-clique-width/RECORDS.md)
gives the invariant and round-trip argument for a [Python reference decoder](research/reports/2026-11-29-urm-clique-width/urm_records.py).
It reads the covered set and one label relation per union in postorder.
It stores explicit vertices, checks the final edges at the root and leaves
uniqueness to a separate test. That tranche left the TeX and PDF unchanged.
The raw evaluator and record proof were open at that revision.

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
100 GiB stop threshold (104,857,600 KiB). No Lean files changed. That restriction was superseded by a decimal disk guard in the fourth tranche.

## Local evidence

All 11 Python and 3 JavaScript programs passed in the fourth tranche. These finite experiments exercise the constructions, without proving the asymptotic claims.

| Fixtures | Observed results |
|---|---|
| Two port grammars | 183 expressions, 16,976 candidates, 864 URMs and 450 expressions, 11,703 matchings, 2,583 URMs |
| Forest reference, hub sparsifier, fixed matching | 4,113 graphs, 10,000 gluings, 49,744 threshold comparisons on 6,218 bounded cases, 221 fixed matchings on 40 parses with 2,174 symbolic merges |
| Weighted, fallback, strict, independent support, linear expression | 126 inputs with 72,015 matchings, 4,128 target cases, 4,152 fallback cases, 132 strict histograms, 4,096 supports, 255 expressions |
| Gaussian and roles | 216 positive and 89 corrupted fixtures, 175 tagged instances |
| Private highs and strict three-color | 4,096 graphs, 277,016 high selections, 103,663 low extensions including 39,573 repeated coordinates, 86 brute checks, 1,010 strict cases and 14 fallback cases |

## Build and replay

Lean 4.35.0 rebuilt the three new modules and Audit in private scratch with `--trust=0 -DwarningAsError=true -j2`, reusing the unchanged predecessor imports. Individual `leanchecker -v` replay covered those four outputs. The [check script](research/reports/2026-11-29-urm-clique-width/check.sh) gives the larger report-wide procedure. No full dependency replay is claimed.

The expanded audit covers **1,225 declarations and 742 theorem declarations** including generated results across 31 modules. The three new modules add 46 and 31 respectively. The axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`. The scoped scan found no proof placeholders, native decision shortcuts, unsafe declarations or new axioms.

| Module | Declarations | Theorem declarations |
|---|---:|---:|
| URMCliquePorts | 15 | 8 |
| URMPortEncoding | 93 | 28 |
| URMTerm | 96 | 51 |
| URMCompiler | 128 | 54 |
| URMRun | 52 | 28 |
| URMBridgeVerifier | 11 | 9 |
| URMRestriction | 5 | 3 |
| MathProofs.URMTreewidth.Basic | 47 | 39 |
| MathProofs.URMTreewidth.Kotzig | 164 | 143 |
| URMKotzig | 2 | 2 |
| URMBridgeQuery | 17 | 9 |
| URMLinks | 32 | 22 |
| URMBipartite | 5 | 5 |
| URMSentence | 101 | 43 |
| URMFinite | 63 | 55 |
| URMTransitions | 11 | 7 |
| URMEvaluator | 59 | 41 |
| URMGraph | 5 | 5 |
| URMRecords | 27 | 20 |
| URMAccept | 6 | 5 |
| URMActive | 12 | 10 |
| URMHistogram | 78 | 35 |
| URMExpressionWeights | 3 | 3 |
| URMHubThreshold | 8 | 7 |
| URMWeightedSelector | 54 | 21 |
| URMDecorate | 30 | 16 |
| URMEndpoints | 31 | 22 |
| URMCensus | 24 | 20 |
| URMValidate | 11 | 8 |
| URMStreamCount | 19 | 9 |
| URMDraw | 16 | 14 |
| Total | 1,225 | 742 |

Paper PDF · 10 pages · SHA-256 `9e7966f27dd1f43e71b2daaf820fc6ca4016b320f5befb96d5f8510b1156fb31`
