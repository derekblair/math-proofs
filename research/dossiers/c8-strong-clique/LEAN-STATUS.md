# Scoped Lean verification

ComponentCaps.lean was checked on Lean 4.34.1 (Lean commit
5045d0056413266e57c625dcd7c365b10e377c52), via lean --stdin
from an independent review session. Its four checked theorems
certify superadditivity of the component index bounds through
index seven, complete enumeration of ordered positive
compositions, and the exceptional splits of indices 5, 6, 7
used in DEGREE10.md. The axiom output is included.

The graph-level sources of the component caps, the subsequent
graph deductions and finite C++ predicates, and the full
strong-clique theorem have not been checked in Lean.

GreedyDistinctNeighbors.lean was checked on the same pinned
Lean version via lean --stdin. It proves the generic greedy
choice theorem used by the cyclic subdivision replays:
given a list of duplicate-free candidate rows, with at least
i+1 entries in zero-indexed row i, choose one from each row
with no repeated choice. Its axiom log is included. This
abstract theorem does not verify that a graph's candidate
sets satisfy the tested lower bounds.

## Exclusive spokes and C8 construction

[ExclusiveSpokes.lean](ExclusiveSpokes.lean) isolates the strong-clique
bridge implication, constructs the simple eight-cycle from three
exclusive H-spokes on each side, and independently lifts cyclic
adjacency on eight distinct vertices to Mathlib's
`SimpleGraph.Walk.IsCycle` of length 8. The byte-identical source
was replayed by Lean 4.34.1 on the pinned Mathlib build; see
[axiom and version log](ExclusiveSpokes-axioms.log). It assumes the
distinct, exclusive spoke witnesses, and does not formalize how
the finite census or counting arguments produce those witnesses.
It does not establish the full strong-clique theorem.

## Matching skeleton finite certificates

[SkeletonTransitionChecks.lean](SkeletonTransitionChecks.lean) verifies
43 explicit transition certificates with kernel reduction. The certificate
row records a rejection witness (degree or an explicit eight-cycle) or
a pair-preserving relabeling to a next-stage representative. The pinned
Lean replay passed; see [axioms](SkeletonTransitionChecks-axioms.log).
The Boolean checks are not yet tied to a proved generic completeness
lemma for ambient graphs, and the total strong-clique proof remains open
in Lean.

[Typed certificates and extension coverage](SkeletonTypedChecks.lean)
go beyond the Boolean checks. The kernel proves generic certificate
soundness and proves completion coverage for the explicit transition
states. The translation from an ambient matching to all quotient
stages is not yet formalized.

[Hairy7Rigid.lean](Hairy7Rigid.lean) checks that an explicit hairy-K7
scaffold in a C8-free graph forces every strong-clique edge to meet
its core, with no ambient degree hypothesis. [CoverPigeonhole.lean](CoverPigeonhole.lean)
checks the matching bound once a core cover is known. See the
[exact source and axiom log](MatchingSeven-lean-axioms.log). The full
ambient scaffold existence and the complete strong-clique bound
are not yet kernel theorems.

[SkeletonStageChecks.lean](SkeletonStageChecks.lean) ties each
certificate to its actual predecessor representative with the new
matching pair appended, covers all prescribed branches through
the six transitions, and verifies the singleton final bank.
The abstract extension completeness and representative stage
theorems replayed on pinned Lean; see [axioms and digest](SkeletonStageChecks-axioms.log).
It still needs the ambient graph encoding and equality under
pair-preserving permutations to be formalized across stages.

## Complete Lean matching-number bound

[C8MatchingBound.lean](C8MatchingBound.lean) closes the previously
missing ambient-to-skeleton induction. Its theorem
`C8Skeleton.actual_scaffold` extracts a hairy K7 from seven
disjoint edges of a strong clique in a C8-free graph, with the
seven spokes in the strong clique. The proof uses adjacency-bit
clipping, checked pair relabelings, and actual ambient bridge
choices across all six stages. The theorem
`C8Skeleton.no_strong_matching_eight` combines this with the
unbounded-degree core cover and pigeonhole lemmas. It excludes
eight disjoint edges in every finite C8-free strong clique.
The inputs use only actual graph adjacency, not a preexisting
scaffold or a conditional certificate. This standalone file is
[byte-verified on the pinned Lean build](C8MatchingBound-axioms.log).
The end-to-end sharp edge bound is still not formalized.

## Sharp edge count for seven disjoint strong-clique edges

The same standalone file now proves
`C8Skeleton.card_edges_le_of_matching_seven`. Given seven actual disjoint
H-edges, a C8-free ambient G, the strong-clique condition, and an ambient
degree cap Δ ≥ 6, it proves `H.edgeFinset.card ≤ 7 * Δ - 21`.
The proof extracts a K7 cover. It counts at most 21 H-edges inside
and at most 7(Δ−6) going outside. No assumption that the K7 edges
belong to H is required. The exact combined source replayed with
only the standard axioms. The sharp full-range theorem for strong
cliques with a smaller maximum matching is still not verified in Lean.

## Degree-six counterexample is fully verified

[C8DegreeSixWitness.lean](C8DegreeSixWitness.lean) gives a concrete
13-vertex graph of maximum degree exactly six with 23 edges.
It proves the strong condition for every edge pair and excludes
an actual Mathlib closed walk that is a simple cycle of length eight.
Degree, card, strong adjacency and the cycle proof are kernel-checked
on the pinned toolchain; see the [axiom log](C8DegreeSixWitness-axioms.log).
This verifies the lower bound and the counterexample to 21. The
degree-six upper bound of 23 is a separate audited exact replay.

## Sharp upper bound when the maximum strong-clique matching has at most three edges

[C8MaximumMatchingCount.lean](C8MaximumMatchingCount.lean) uses
actual finite graph edges throughout. It constructs a maximum
matching, indexes its disjoint endpoints, and derives the support
cover and opposite-end uniqueness by augmentation. It proves
the general bound kΔ + binom(k,2) + k for maximum matching size k.
At k ≤ 3 and Δ ≥ 7 it gives the sharp upper bound 7Δ−21.
The ordered representatives are an embedding of ordinary
edge matchings: opposite orientations of the same edge are not
vertex-disjoint and cannot both be used. The exact source
[replayed on the pinned toolchain](C8MaximumMatchingCount-axioms.log).
This does not prove the sharp bound in the intermediate matching
sizes 4, 5 and 6, or the three-matching refinement at Δ = 6.

## Degree-six small matching and the ambient chart interface

The actual maximum matching theorem now also gives the degree-six bound of 23 when the maximum matching has at most three edges. If one matched endpoint has no outside H-neighbor, choose it as secondary to save one in the count; otherwise every support endpoint has at most one outside H-neighbor and the complete support plus its exterior edges contributes at most 21. See `C8MaxMatching.degree_six_small_matching_bound` in [C8MaximumMatchingCount.lean](C8MaximumMatchingCount.lean).

[C8MatchingBound.lean](C8MatchingBound.lean) now constructs a realized matching skeleton for sizes four through six. It proves soundness of the generic completion certificate: each step branches on absence/presence of an ambient support edge, optionally cutting its presence by an explicit C8. Once the list contains every edge not already in the skeleton, a checked certificate covers the exact ambient adjacency up to the given isomorphism. The full 3,122-chart certificate corpus and the subsequent degree/packing checks are not yet kernel-replayed. The upper bounds still are not end-to-end Lean theorems.

## Exact matching-six ambient atlas and weighted incidence

The entire fourteen-chart ambient atlas for six disjoint H-edges is now kernel-verified. `C8Skeleton.support6Case0` through `support6Case2` check every binary completion of the three skeleton seeds, cutting present branches only by verified C8 witnesses and relabeling leaves by verified adjacency and matched-pair isomorphisms. `C8Skeleton.support6_atlas` applies these certificates to the actual exact induced ambient adjacency in a C8-free graph. This closes chart coverage, not the edge-count bound for matching size six.

[C8ActualWeightedIncidence.lean](C8ActualWeightedIncidence.lean) proves the graph-level weighted incidence inequality. It splits actual H-edges into support and exterior edges, bounds ambient exterior degree by the cap less inside degree, and converts a valid column weighting and base degree bound to the full (7Δ-21) upper estimate. Per-chart checks for the inside and outside hypotheses remain to be formalized. Matching sizes four and five still need their atlas replay.

## Complete degree-six and larger-degree upper estimates when the maximum matching has six edges

[C8MatchingSixCount.lean](C8MatchingSixCount.lean) proves `C8Skeleton.matching_six_bounds` from actual graphs and an actual indexed maximum matching of size six. At Δ = 6 the bound is 23; at every Δ ≥ 7 the bound is 7Δ−21. The checked proof normalizes the realized chart, preserves both matched pairs and support, and checks 63 explicit length-six paths. Joining the actual exterior vertex to their ends excludes all unweighted exterior spokes. It bounds the interior count by candidate strong edges and applies the graph-level incidence inequality. The [composed replay](matching-support/replay-six-lean.sh) uses the exact published sources on the pinned toolchain; [axiom log](C8MatchingSixCount-axioms.log). Separate module compilation was not tested. The graph bounds for maximum matching sizes four and five remain outside the end-to-end Lean result.

## Generic weighted-port and candidate-interior arguments

[C8GenericPorts.lean](C8GenericPorts.lean) generalizes the matching-six chart argument to arbitrary matching size k. It lifts explicit one-exterior-vertex C8 witnesses, forces every H-spoke to a permitted weighted root, and bounds the actual interior edge count by strong candidates. It does not assume anything about how the per-chart path certificate was obtained. The [composed replay](matching-support/replay-generic-ports-lean.sh) passed with the pinned toolchain; [exact digest and axiom log](C8GenericPorts-axioms.log). Separate module compilation has not been tested. Application to the matching-size-four and five atlases remains in progress.

## Matching-five proof components

[C8HairyFive.lean](C8HairyFive.lean) proves the full geometric bound (5Δ-9) for the exact hairy-K5 support configuration. An actual strong H-spoke at an exterior leaf forces all four other core contacts, ruling out a second such edge by explicit eight-cycles. The resulting bound suffices at Δ ≥ 6 for this chart. It does not settle other matching-five charts.

[C8ShardedAtlas.lean](C8ShardedAtlas.lean) permits opaque kernel proofs of small numeric certificate pieces and composes them via graph include/skip rules. The [pilot](C8MatchingFiveAtlasPilot.lean) verifies seed 18: an actual completion of that one five-edge matching skeleton is certified against the 471-chart list. It does not verify the other eighteen seeds or establish the size-five upper bound. The [two exact stdin recipes](matching-support/replay-five-pilot-lean.sh) passed on pinned Lean; [log](C8MatchingFivePilot-axioms.log). Separate module builds were not tested.

## The exact numerical profile and the small-degree witnesses

[Exact degree profile](EXACT-DEGREE-PROFILE.md) includes every nonnegative degree. [C8SmallDegreeWitnesses.lean](C8SmallDegreeWitnesses.lean) verifies actual degree caps 3, 4, 5 and strong-clique sizes 10, 14, 19, with an actual Mathlib simple-eight-cycle exclusion at each cap. These Lean proofs establish attainment; the upper bounds at these caps use independent exact replay, not an end-to-end Lean proof. Degree six attainment is verified separately. The [simpler matching-five proof](MATCHING5-GEOMETRY.md) removes its exact packing fallback for caps at least six, but its full Lean assembly remains incomplete.

## Generic contact masks and size-five geometric cuts

[C8ActualContactMask.lean](C8ActualContactMask.lean) verifies the exterior degree cap, the stricter inside degree for each active support root, the bridge requirement to a matched pair, and the obstruction to a pair of contacts on a checked C8. [C8MatchingFiveGeometry.lean](C8MatchingFiveGeometry.lean) proves that a five-edge support path excludes simultaneous singleton spokes at its nonadjacent ends, and the four-exterior construction produces a simple eight-cycle. These are actual graph theorems, not yet bound to their numbered atlas rows. [Replay log](C8MatchingFiveCuts-axioms.log).

## All nineteen matching-five atlas seeds and generic checked bounds

The numeric atlas modules for seeds [0](C8MatchingFiveAtlasSeed0.lean), [1–3](C8MatchingFiveAtlasSeeds1To3.lean), [4–10](C8MatchingFiveAtlasSeeds4To10.lean), [11–17](C8MatchingFiveAtlasSeeds11To17.lean) and [18](C8MatchingFiveAtlasPilot.lean) now cover the complete 471-chart bank. Each seed proof was checked in Lean. [C8MatchingFiveAtlasCore.lean](C8MatchingFiveAtlasCore.lean) separately checks dispatch on the nineteen seeds and exact normalization of the actual induced ambient graph from certificates. The [replay script](matching-support/replay-five-atlas-parts-lean.sh) has the six independently verified modes; [exact log](C8MatchingFiveAtlasParts-axioms.log). The full [aggregate atlas](C8MatchingFiveAtlas.lean) passed one composed Lean replay, including `normalized_support5` for any actual five disjoint strong-clique edges in a C8-free host. The returned embedding preserves the ten chosen endpoints, ambient adjacency and all five matching pairs. The [aggregate replay log](C8MatchingFiveAtlas-axioms.log) records the exact input digest and axioms. This normalizes the support graph; it is not the complete size-five counting theorem. Separate import-module compilation was not tested.

[C8PointwiseChartBounds.lean](C8PointwiseChartBounds.lean) converts valid binary chart certificates to the two actual graph upper bounds without assuming maximality beyond support coverage. [C8SingletonCharge.lean](C8SingletonCharge.lean) adds the nonzero deficit charged at most once per exterior type. The numerical port certificates and these lemmas have not yet been assembled into a full matching-five upper theorem.

## Matching-five numerical bound certificates

[First pointwise shard](C8MatchingFivePointwise2To31.lean) and [second pointwise shard](C8MatchingFivePointwise31To101.lean) check 96 binary certificates against the exact atlas rows and provide a dispatcher on indices 2–100. Indices 31, 54, and 94 are explicitly routed to the exception list, not counted among the 96. [Two-exterior cycle transport](C8TwoOutsideCycle.lean) gives a kernel-checked connection from numerical forbidden contact pairs to actual cycle exclusion. The two-exterior bridge result has no axioms. [Replay log](C8MatchingFivePointwiseParts-axioms.log) records the three exact composed inputs. Four further shards cover indices 101–470. Across the six independent composed replays, all 457 ordinary charts now have kernel-checked numerical bounds, with standard axioms only. The [aggregate dispatcher](C8MatchingFivePointwise.lean) now also passes in a single composed kernel replay. It returns a checked bound certificate for every ordinary chart or routes the index to the exact 14-chart exception list. [Actual cap-sensitive masks and a fixed dual](C8MatchingFiveContactDualPilot.lean) additionally prove the bound of 23 at cap six for exceptional chart 464. This verifies the generic contact-census and dual-to-edge-count step; it does not close all exceptional branches or the complete matching-five counting theorem.

[Exception dual table, part A](C8MatchingFiveDualA.lean) verifies 71 cap-specific cases, covering charts 1, 94, 105, 248, and 258 at every cap from six to seventeen, plus chart 295 at every cap in that range except seven. Each chart uses one verified mask bank at cap seventeen, then an actual smaller-cap degree filter. The new [axiom log](C8MatchingFiveDualA-axioms.log) includes the concrete graph upper bounds. Other exception charts and aggregate matching-five counting are not yet verified.

[Exception dual table, part B](C8MatchingFiveDualB.lean) covers the other 58 fixed duals, so all 129 direct dual cases now pass Lean. [Two further exception charts](C8MatchingFiveRows31And54.lean) bind the forced bridge and zero-spoke-row arguments to actual graphs, proving all 22 cases at caps seven through seventeen. [Replay log](C8MatchingFiveDualBAndGeometry-axioms.log). Of the 168 exceptional chart/cap pairs, 151 are now checked in Lean; the final 17 and the aggregate counting theorem remain open in Lean.

[The charged cap-seven chart](C8MatchingFiveCharge295.lean) has a Lean-verified upper bound of 25 for actual graphs, stronger than the needed 28. [The hairy chart adapter](C8MatchingFiveHairyChart.lean) identifies chart 0 with the five-leaf clique geometry and proves the corresponding upper bound at all caps from six, covering 12 exceptional cases in the finite range. [Exact replay and axioms](C8MatchingFiveChargeAndHairy-axioms.log). Four exceptional chart/cap routes and final assembly remain: chart 467 at caps six and seven, and the cap-six impossibilities for charts 31 and 54. No complete matching-five theorem is claimed yet.

[The last two feasible exceptional cases](C8MatchingFiveChart467.lean) at caps six and seven now pass Lean using exact contact masks and the actual four-exterior cycle cut. This verifies every feasible exceptional chart/cap bound separately. The remaining two infeasible cap routes and top-level assembly have not yet completed a composed kernel replay. [Exact replay log](C8MatchingFiveChart467-axioms.log).

## Matching-four paired-stock simplification

[The paired-stock proof](MATCHING4-PAIRED-STOCK.md) replaces size-four packing with a direct opposite-endpoint rule in 12,968 of 13,004 cap/chart cases. An elementary hairy-core proof and 32 small compatibility checks cover the last cases without searching outsider multiplicities. [Generic pairing incidence](C8OppositePairStocks.lean) independently passed Lean; the actual chart transport and complete matching-four upper theorem are not yet Lean-verified. [Clean exact replay](matching-support/k4-simplified-replay.log).

## Complete matching-five count in Lean

[C8MatchingFiveCount.lean](C8MatchingFiveCount.lean) now proves the two actual upper bounds for an indexed maximum matching of size five. The no-eight-cycle hypothesis is stated on actual walks, the degree cap on the host graph, and the conclusion on the actual edge finset of the strong clique. Its proof checks all ordinary and exceptional charts, the cap-six impossibilities, and the larger-degree elementary bound. [A single composed replay passed](C8MatchingFiveCount-axioms.log) with only standard axioms. For caps at least six, matching size four is now the only remaining Lean counting branch; the separate upper bounds at caps three to five are still paper and exact replay. Independent import-by-import builds were not tested.
