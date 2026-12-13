# Matchings in strong cliques and even cycles

[Paper](../../preprints/strong-clique-matching/paper.pdf) · [Source](../../preprints/strong-clique-matching/paper.tex) · [Verification](../../VERIFY-153.md) · [Umbrella](../MathProofs/StrongCliqueMatching.lean)

```lean
import MathProofs.StrongCliqueMatching

#check CCKP43.cckp_lemma43_cycle
#check CCKP43.cckp_lemma43_mathlib
#check CCKP43.cckp_lemma43_subgraph_encard
#check CCKP43.sharp_matching_bound
```

## Which theorem to use

All theorems are in `CCKP43`. The host is a simple graph on an arbitrary type. For `k ≥ 3`, any ordinary matching with at least `2 * k` edges at pairwise distance at most two in the host line graph forces a simple cycle of exactly `2 * k` edges. Chords are allowed.

| Input | Result in [Main.lean](../MathProofs/StrongCliqueMatching/Main.lean) |
| --- | --- |
| A finite matching of graph edges with `G.lineGraph.edist ≤ 2` and `2 * k ≤ M.card` | `cckp_lemma43_cycle` constructs an existential witness `p : G.Walk u u` satisfying `p.IsCycle ∧ p.length = 2 * k`. |
| `IsMatchingSet G M`, `IsStrongCliqueSet G M` and `M.card = 2 * k` | `cckp_lemma43` gives the exact-size version. |
| A host without such a cycle, a finite strong clique `C` and an ordinary matching `M ⊆ C` | `cckp_lemma43_mathlib` gives `M.card ≤ 2 * k - 1` with the metric and vertex-disjointness hypotheses spelled out. `cckp_lemma43_card_le` uses the local predicates. |
| A host without a `2 * k`-cycle, a strong clique `C : Set (Sym2 V)`, `S : G.Subgraph`, `S.IsMatching`, `S.edgeSet ⊆ C` | `cckp_lemma43_subgraph_encard` bounds `S.edgeSet.encard` by the cast of `2 * k - 1`. This implies finiteness without a finiteness assumption on `C` or `S`. The finite filter version is `cckp_lemma43_subgraph`. |

## Proof map

The labels in the source refer to [the corrected proof, version 2](../../research/dossiers/strong-clique-cckp-lemma43-corrected/proof/CORRECTED_PROOF_v2.md). The new paper groups its fifteen steps by their role in the argument.

| Paper | File and main declarations | Argument |
| --- | --- | --- |
| §1 | [Basic](../MathProofs/StrongCliqueMatching/Basic.lean) · `strongAdj_iff_lineGraph_edist_le_two`, `isMatchingSet_of_subgraph_isMatching`, `exists_subgraph_isMatching_of_isMatchingSet` | Bridge the endpoint and line-graph formulations and both matching conventions. `list_to_isCycle` and `glue_path_cycle` convert simple vertex lists to Mathlib cycles. |
| §2 | [Special](../MathProofs/StrongCliqueMatching/Special.lean) · `IsXMPath`, `IsXSpecial`, `obs41_a`, `obs41_b` | The last mate is unused. Characterize failure at length two and supply the special paths, six-cycle and triangle. |
| §2 | [PathLemma](../MathProofs/StrongCliqueMatching/PathLemma.lean) · `lem_path1`, `xmPath_failure_cases` | Strong induction, including prepending a vertex whose mate starts the shorter path. The only possible failure lengths are 1, 2 and 3. |
| §§3–4 | [Transversals](../MathProofs/StrongCliqueMatching/Transversals.lean) · `IsTransversal`, `claim44_transversal_indep`, `claim45_transversal_no_P3` | Remove the center's matching edge. For any valid transversal, an edge on the chosen side or a two-edge path on the mate side forces the cycle. |
| §4 | [Cycle](../MathProofs/StrongCliqueMatching/Cycle.lean) · `claim46_edge_primes`, `claim46_transversal_indep` | With at least three representatives, a single edge among the mates suffices. Handle the three-edge remainder when `k = 3` explicitly. |
| §5 | [Cycle](../MathProofs/StrongCliqueMatching/Cycle.lean) · `exists_large_transversal` and [AlternatingPath](../MathProofs/StrongCliqueMatching/AlternatingPath.lean) · `redei_hamiltonian_path`, `bipartite_matching_cycle` | Pick a center hitting `k` edges. The two independent sides force a semicomplete relation. An insertion order yields a path that closes through the center. |
| §5 | [Sharpness](../MathProofs/StrongCliqueMatching/Sharpness.lean) · `hairyK_tight`, `sharp_matching_bound`, `k2_counterexample` | A clique with a private leaf at each vertex attains the maximum. A graph on eight vertices disproves the extension to `k = 2`. |
| §6 | [ChoiceExample](../MathProofs/StrongCliqueMatching/ChoiceExample.lean) · `ChoiceExample.strongMatching`, `atZero`, `atThree` | In the twelve-vertex example the two maximum choices at vertex 3 disagree on independence. |

The result covers matchings **inside** strong cliques. It does not give a maximum-degree bound on the whole clique. The [earlier standalone library](../../research/dossiers/strong-clique-cckp-lemma43-lean/) and the [draft dossier](../../research/dossiers/strong-clique-cckp-lemma43-corrected/) remain historical sources.
