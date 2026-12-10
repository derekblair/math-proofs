# Erdős–Gyárfás in diameter four: one or two exceptional degrees (PR #140)

**[PROVED]** `radius_three` in [DiameterFour/RadiusThree.lean](../MathProofs/ErdosGyarfas/DiameterFour/RadiusThree.lean) is kernel-checked: the radius-three theorem of the dossier, in full.

**[REDUCED]** The three headline claims are stated exactly but are not proved in Lean. [DiameterFour/Reduction.lean](../MathProofs/ErdosGyarfas/DiameterFour/Reduction.lean) proves each of them from two inputs that are not formalized:
- Ducoffe–Dumitru Theorem 5.1, parts (1) and (3), an external computer verification used as a hypothesis;
- one finite gap proposition per claim.

Every theorem here uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no `admit`, no `native_decide` and no `decide +kernel`.

## The statements

Graphs are finite simple graphs (`SimpleGraph V` with `Fintype V`). The order is `Fintype.card V`. Triangles are allowed. All definitions are in [Basic.lean](../MathProofs/ErdosGyarfas/DiameterFour/Basic.lean) and [Statements.lean](../MathProofs/ErdosGyarfas/DiameterFour/Statements.lean).

| Name | Meaning |
|---|---|
| `HasCycleOfLength G m` | `G` has a closed walk of length `m` that is a cycle in Mathlib's sense (`Walk.IsCycle`). |
| `HasDyadicCycle G` | `HasCycleOfLength G (2 ^ k)` for some `k`. |
| `DiamLE G d` | `G` is connected and all distances are at most `d`. For a nonempty vertex type this is `G.ediam ≤ d` (`diamLE_iff_ediam_le`). |
| `SingleHubTheorem` | Claim S: `DiamLE G 4`, `deg h > 3`, every other vertex cubic. Then there is a dyadic cycle, and a `C₄` or a `C₈` if the order exceeds 40. |
| `TwoDegreeFourTheorem` | Claim T: `DiamLE G 4`, `h ≠ k`, `deg h = deg k = 4`, every other vertex cubic. Then there is a dyadic cycle. |
| `MixedHubTheorem` | Claim M: `DiamLE G 4`, `deg h = 4`, `deg k = 5`, every other vertex cubic. Then there is a dyadic cycle, and a `C₄` or a `C₈` if the order exceeds 40. |
| `DucoffeDumitruOrder40` | Theorem 5.1(1) of arXiv:2609.28594v1: a nonempty graph of minimum degree at least three and order at most 40 has a dyadic cycle. |
| `DucoffeDumitruCubic48` | Theorem 5.1(3): a nonempty cubic graph of order at most 48 has a dyadic cycle. |
| `SingleHubGap` | Claim S's hypotheses, a vertex at distance four from the hub, and order 41–46. Then there is a `C₄` or a `C₈`. |
| `TwoDegreeFourGap` | Claim T's hypotheses, nonadjacent hubs, and order 42, 44, 46 or 48. Then there is a dyadic cycle. |
| `MixedHubGap` | Claim M's hypotheses and order 41, 43, 45, 47 or 49. Then there is a `C₄` or a `C₈`. |

## The theorems

| Theorem | Statement |
|---|---|
| `radius_three` | Let `G` be connected, `h` a vertex with a neighbour, every other vertex cubic, and every vertex within distance three of `h`. Then `G` has a `C₄` or a `C₈`. |
| `card_le_46_of_far` | With `DiamLE G 4`, every vertex other than `h` cubic, and a vertex at distance four from `h`, the order is at most 46. |
| `card_le_48_of_two_degree_four`, `card_even_of_two_degree_four` | Under claim T's hypotheses the order is at most 48 and even. |
| `card_le_49_of_mixed`, `card_odd_of_mixed` | Under claim M's hypotheses the order is at most 49 and odd. |
| `degree_deleteEdges_eq_three` | Under claim T's hypotheses, if the hubs are adjacent, deleting their edge leaves a cubic graph. |
| `singleHubTheorem_of` | `DucoffeDumitruOrder40 → SingleHubGap → SingleHubTheorem`. |
| `twoDegreeFourTheorem_of` | `DucoffeDumitruOrder40 → DucoffeDumitruCubic48 → TwoDegreeFourGap → TwoDegreeFourTheorem`. |
| `mixedHubTheorem_of` | `DucoffeDumitruOrder40 → MixedHubGap → MixedHubTheorem`. |

## Proof map

All modules are in `lean/MathProofs/ErdosGyarfas/DiameterFour/`. The default target builds them, through `Mathproofs.lean` and the umbrella `MathProofs/ErdosGyarfas/DiameterFour.lean`.

| Module | Role |
|---|---|
| `Basic` | The definitions above; the `C₄` and `C₈` constructors; monotonicity of cycles under supergraphs; `dist_le_dist_add_one_of_adj` and `exists_parent` (breadth-first parents). |
| `NonBacktracking` | `exists_cycle`: in a finite set where every element has exactly two neighbours under a symmetric irreflexive relation, the non-backtracking walk from an edge is periodic with period `L ≥ 3`, and `f i = f j ↔ i % L = j % L`. |
| `RadiusThree` | The radius-three proof, under the structure `Hyp`, which bundles the hypotheses with "no `C₄`, no `C₈`". The labels, the four-edge rule `Hyp.four_edge`, then Steps 1–6: `no_R2`, `no_QQ_at_paired`, `no_paired`, `no_R`, `triangle` and `P_matched`, and `false_of_hyp`. |
| `Layers` | Distance layers and balls. `card_layer_succ_le` (layer growth), `card_le_moore` (order at most `46` plus the degree excess on layer three), `card_ball_two_add_le`, `exists_far`, and the handshake identity. |
| `Statements` | The propositions above. |
| `Reduction` | The order bounds, parities, the adjacent-hub reduction, and the three implications. |

## Scope

- **External input.** Theorem 5.1 of Ducoffe–Dumitru is a SAT-modulo-symmetries computation. Neither the dossier nor this formalization replays it. It is stated for nonempty vertex sets, which the theorem's "graph of order `n`" with a minimum degree presupposes.
- **Gap cases.** The dossier settles the gap propositions by written proofs and exact C++17 enumerations:
  - S: written proofs at orders 45 and 46; 4,904 enumerated cases at orders 41–44.
  - T: written proofs at orders 46 and 48; enumerations at orders 42 and 44.
  - M: written proofs at orders 47 and 49; enumerations at orders 45, 43 and 41.

  `replay.sh` rebuilds the enumerations and checks their exact output. The enumerations and the written arguments are not formalized.
- **Dossier Lean files.** The dossier's `single-hub/Deficit.lean`, `two-degree-four/Deficit.lean` and `single-hub/RimSaturation.lean` target Lean 4.27.0. They stay outside the `lean/` package and are not used here.

The preprint is [`preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/`](../../preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/). `VERIFY-140.md` at the repository root records the build, axiom and replay evidence.
