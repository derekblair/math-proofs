# Exact degree-six optimum: 23, not 21

A C8-free finite simple graph with maximum degree at most 6 has at most 23 edges in a strong clique, and 23 is attained. In particular, the C8 case of [Cames van Batenburg–Kang–Pirot, Conjecture 7](https://arxiv.org/html/1903.06087) is false at Δ = 6, where its proposed bound is 21. For Δ ≥ 7 its proposed bound [does hold and is sharp](DEGREE7-MATCHING-SUPPORT.md). The upper bound at six has a paper reduction and an independently audited exact replay; it is not a full Lean theorem. The 23-edge counterexample is fully [verified in Lean](C8DegreeSixWitness.lean).

## Construction

Take disjoint independent sets A of size 3 and X of size 4, and a two-vertex clique W. Join every A vertex to every W and X vertex. At each W vertex attach two private leaves. The graph has 13 vertices, maximum degree 6, and 23 edges: 6 from A to W, 12 from A to X, one in W and four private spokes. This is the a = 3 member of the family [already recorded in the companion dossier](https://github.com/derekblair/math-proofs/blob/722b7898d4e812a1d4fffd4cb067db024b0390fd/research/dossiers/strong-clique-cckp-lemma43-corrected/candidates/F_k/CANDIDATE_F.md), not a new priority claim for the construction.

Any two A-incident edges either meet, or one A endpoint is adjacent to the non-A endpoint of the other. Any W-incident edge is strong to every A-incident edge because W joins A, and two W-incident edges are strong because W is a clique. No leaf is on a cycle. Cycles avoiding W have length at most 6, since they alternate between A and X. A cycle meeting both A and W uses at most two X vertices: each X lies in an A–X–A gap on the cycle, and at least one of the at most three gaps contains W instead. Its length is therefore at most 3 + 2 + 2 = 7. Cycles avoiding A lie in W after leaves are discarded and do not exist.

At degree 7 the same family gives at least three distinct extremal graphs with 28 strong edges. In general use independent A of size a, a clique W of size b = 8−2a, independent X of size 7−b, complete A–W and A–X joins, and 8−a−b private leaves per W vertex. For a = 1,2,3 the maximum matching numbers are 7,6,5 respectively: A ∪ W covers every edge, and its vertices have distinct mates in X and in the leaves. The same cycle-gap argument bounds every cycle by 7. Only the first is hairy K7; this does not classify all extremizers.

## Upper bound

Take a maximum matching of a strong clique H. There are at most seven matching edges by [the Lean matching theorem](C8MatchingBound.lean). With seven, the sharp edge-count theorem in that source already gives at most 21. With at most two, the elementary bound kΔ + binom(k,2) + k from the [matching-support proof](DEGREE7-MATCHING-SUPPORT.md) gives at most 15.

With three, the elementary bound is 24. Equality would require each primary endpoint to have H-degree 6, and each secondary endpoint to have an outside H-neighbor. For each of the three matched pairs, the outside neighbor sets at its two endpoints must then be the same singleton, by matching augmentation. Each primary must have all five other support vertices as H-neighbors to reach degree 6. Since equality also requires all three secondary-secondary H-edges, the six support vertices induce K6 in H. They cover H and each has at most one edge leaving the support, so |H| ≤ 15 + 6 = 21, contradicting equality at 24.

For k = 4,5,6 run the same exhaustive support census as for the degree-seven proof. An ambient support graph with a row degree above 6 is infeasible. Apply the integer weight bound at fixed degree 6, checking against 23. In unresolved support graphs, branch over the maximal cliques of compatible exterior mask types and allow one deficit charge for each self-incompatible mask. The following confirms the full partitions:

| Matching size | Total support graphs | Degree-infeasible | Initial dual pass | Unresolved support graphs | Compatible mask cliques in unresolved graphs | Exact residual cases |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 2,637 | 181 | 2,377 | 79 | 2,633 | 29 |
| 5 | 471 | 144 | 325 | 2 | 192 | 1 |
| 6 | 14 | 10 | 4 | 0 | 0 | 0 |

In each residual case take the exact support-only upper bound Z, and enumerate nonempty true masks T contained in their ambient allowed masks, with all multiplicities permitted by the remaining ambient degree. For each selected multiset form the graph of the support, all its prescribed ambient contacts, and the exterior bridges forced by pairs of true spokes. If it has degree above 6 or an eight-cycle, no realization is possible. Otherwise only a total of at least 24−Z true exterior spokes could refute the bound. The search stops if the remaining degree budget cannot attain this many; it otherwise exhausts finite multiplicity choices. This check does not use a solver or extra matching constraints. All 30 cases fail, so the sharp degree-six optimum is 23.

Run `bash matching-support/replay.sh --degree-six` with C++17 and Python 3.10+. The [replay log](matching-support/degree6-replay.log) records the chart and residual counts.
