# Erdős–Gyárfás in diameter four: one or two exceptional degrees (PR #140)

**[PROVED]** `radius_three` in [DiameterFour/RadiusThree.lean](../MathProofs/ErdosGyarfas/DiameterFour/RadiusThree.lean) is kernel-checked: the radius-three theorem of the dossier, in full.

**[PROVED]** The dossier's written gap proofs, through order bounds in [DiameterFour/Residual.lean](../MathProofs/ErdosGyarfas/DiameterFour/Residual.lean). In diameter at most four:
- with a single hub and no `C₄` and no `C₈`, the hub has eccentricity four and the order is at most 44;
- with two nonadjacent degree-four hubs and no `C₄` and no `C₈`, the order is at most 44;
- with hubs of degrees four and five and no `C₈`, the order is at most 45.

**[PROVED]** Order 44 with a single hub of eccentricity four, which the dossier settles by enumeration: with no `C₄` and no `C₈` the order is not 44, so it is at most 43. `SingleHub44.false_of_44` is in [DiameterFour/SingleHub44.lean](../MathProofs/ErdosGyarfas/DiameterFour/SingleHub44.lean), and `card_le_43_of_single_hub` is in [DiameterFour/Residual.lean](../MathProofs/ErdosGyarfas/DiameterFour/Residual.lean). The proof follows the dossier's case analysis into charts AB, AC, Cs, Cn and F. All 297 placement-and-degree rows are refuted by kernel-checked certificates.

**[PROVED]** Order 44 with two nonadjacent degree-four hubs, which the dossier settles by enumeration: with no `C₄` and no `C₈` the order is not 44, so it is at most 42. `TwoDegreeFour44.false_of_44` is in [DiameterFour/TwoDegreeFour44.lean](../MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44.lean), and `card_le_42_of_two_degree_four` is in [DiameterFour/Residual.lean](../MathProofs/ErdosGyarfas/DiameterFour/Residual.lean). The proof follows the dossier's case analysis down to five labelled charts. Their 249 rows are refuted by certificates that the kernel checks with `decide +kernel`, through the sound checker of [DiameterFour/Completion.lean](../MathProofs/ErdosGyarfas/DiameterFour/Completion.lean).

**[PROVED]** Order 43 with a single hub of eccentricity four, likewise with no `C₄` and no `C₈`. `SingleHub43.false_of_43` is in [DiameterFour/SingleHub43.lean](../MathProofs/ErdosGyarfas/DiameterFour/SingleHub43.lean), and `card_le_42_of_single_hub` strengthens the order bound to 42. Three folds are excluded by cycle arguments. One horizontal edge and one fold give 54 labelled charts, with all 3,006 placement-and-degree rows refuted by certificates. The generic slot-indexed labelling is in `SingleHub43/Labelling.lean`.

**[PROVED]** Order 42 with a single hub of eccentricity four, likewise with no `C₄` and no `C₈`. `SingleHub42.false_of_42` is in [DiameterFour/SingleHub42.lean](../MathProofs/ErdosGyarfas/DiameterFour/SingleHub42.lean), and `card_le_41_of_single_hub` strengthens the order bound to 41. The proof combines four pieces:
- `SingleHubHex42`: no far vertex lies on a `C₆` (`Residual.no_far_c6_of_42`), using one merged-tree chart with 21 rim slots and 168 kernel-checked rows;
- `SingleHubRim`: every far root is tight, has at most two rim folds, and therefore has an edge inside layer three (`Residual.horiz_three_of_42`);
- `SingleHub42F`: one edge inside layer three and two folds (`horiz₃ = 2, b₄ = 2`) yield 86 feasible charts and 3,648 kernel-checked rows, leaving only `horiz₃ = 4, b₄ = 0` (`SingleHub42F.two_horiz_of_42`);
- `SingleHub42H`: two edges inside layer three and no folds normalize under the 1,024 rooted-tree automorphisms preserving branch `C` (`SingleHub42H.Normalize`) to 29 orbit representatives with 1,400 kernel-checked rows (each of the 175 hub positions shares one hub-independent certificate across all eight odd degrees via `Completion.check_hub_degree`).

**[PROVED]** Order 41 with a single hub of eccentricity four, completing **all** gap orders `41`–`46` of Claim S unconditionally. `SingleHub41.false_of_41` is in [DiameterFour/SingleHub41.lean](../MathProofs/ErdosGyarfas/DiameterFour/SingleHub41.lean); [DiameterFour/Residual.lean](../MathProofs/ErdosGyarfas/DiameterFour/Residual.lean) derives `card_le_40_of_single_hub`, `singleHub_four_or_eight_of_gt_40`, `singleHubResidualGap41`, `singleHubResidualGap`, and `singleHubGap`. The proof uses hub-independent universal certificates (`Completion.check_ex_of_nil`, `Completion.check_one_of_nil`):
- `SingleHubHex41`: excludes a far `C₆` at order 41 via two fold orbits `(11, 12)` and `(17, 19)` in 5 certificates (33,206 nodes, 10 cut pieces, covering all 360 placement-and-degree rows);
- `SingleHub41H`: with no far `C₆`, every far root is tight with `horiz₃ = 4` and `b₄ = 1`, which normalizes to 49 feasible orbits refuted by 49 universal certificates (5,974 nodes, no cut pieces).

**[PROVED]** Order 42 with two nonadjacent degree-four hubs, completing **all** gap orders `42, 44, 46, 48` of Claim T unconditionally. `TwoDegreeFour42.false_of_42` is in [DiameterFour/TwoDegreeFour42.lean](../MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour42.lean); [DiameterFour/Residual.lean](../MathProofs/ErdosGyarfas/DiameterFour/Residual.lean) derives `card_le_40_of_two_degree_four`, `twoDegreeFour_four_or_eight_of_gt_40`, `twoDegreeFourResidualGap42`, `twoDegreeFourResidualGap`, and `twoDegreeFourGap`. Built on the shared parameterized chart engines `TreeChart` and `MergedChart`, the proof covers `t = 0` (33 orbits/charts, 5,153 nodes), `t ∈ {1, 2}` merged (`b₃ = 1`, 5 charts, 2,953 nodes), `t = 1` tree (`b₃ = 0`, 181 orbits, 21,382 nodes), and `t = 2` tree (`b₃ = 0`, 75 orbits, 8,975 nodes) — 294 orbits/charts and 38,463 certificate nodes total (1 cut piece).

**[PROVED]** Order 45 with mixed hubs of degrees four and five. `MixedHub45.false_of_45` is in [DiameterFour/MixedHub45.lean](../MathProofs/ErdosGyarfas/DiameterFour/MixedHub45.lean), and `card_le_43_of_mixed` strengthens Claim M's unconditional order bound (with no `C₄` and no `C₈`) from 45 to 43. Built on `TreeChart`, the proof excludes `b₃ = 1` at `t ∈ {1, 2, 3}` and refutes the six remaining cases (`t = 0`, `t = 1`, two `t = 2` fold types, two `t = 3` hub positions) via 6 universal hub-free certificates (10,894 nodes, 2 cut pieces).

**[PROVED]** Order 43 with mixed hubs of degrees four and five. `MixedHub43.false_of_43` is in [DiameterFour/MixedHub43.lean](../MathProofs/ErdosGyarfas/DiameterFour/MixedHub43.lean), and `card_le_41_of_mixed` strengthens Claim M's unconditional order bound (with no `C₄` and no `C₈`) from 43 to 41. Built on `TreeChart` and `MergedChart`, the proof executes a non-circular nine-step elimination across `Defs`, `Basic`, `CaseT0`, `CaseB3`, `CaseT2`, and `CaseT3`: `t = 0` (`12` charts, `1,948` nodes), `a₂ = 0` analytically, `b₃ = 1, t ∈ {2, 3}` (`5` charts + `100` orbits, `40,060` nodes, `1` cut-piece orbit), `b₃ = 0, t = 2` (`181` orbits, `16,049` nodes), forcing `dist w h = 3` at every W-root so `b₃ = 1, t = 1` and `b₃ = 0, t = 1` close analytically, and `b₃ = 0, t = 3` (`1,209` orbits, `63,206` nodes) — 1,507 orbit/chart certificates and 121,263 nodes total across 12 generated modules.

**[REDUCED]** The three headline claims are stated exactly, and **every gap order in S and T is now proved unconditionally** (`singleHubGap`, `twoDegreeFourGap`). [DiameterFour/Residual.lean](../MathProofs/ErdosGyarfas/DiameterFour/Residual.lean) proves:
- Claim S from `SingleHubSmall` alone (`singleHubTheorem_of_singleHubSmall`), or from `DucoffeDumitruOrder40` (`singleHubTheorem_of_dd`), with **no** residual gap;
- Claim T from `TwoDegreeFourSmall` and `TwoDegreeFourAdjacent` alone (`twoDegreeFourTheorem_of_small_adj`), or from `DucoffeDumitruOrder40` and `DucoffeDumitruCubic48` (`twoDegreeFourTheorem_of_dd`), with **no** residual gap;
- Claim M from `MixedHubSmall` (or `DucoffeDumitruOrder40`) together with `MixedHubResidualGap41` (order 41 only: `mixedHubTheorem_of_small_residual41`, `mixedHubTheorem_of_residual41`).

Every theorem here uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no `admit` and no `native_decide`. The certificate modules use `decide +kernel`; the kernel evaluates the checker on each certificate. Plain `decide` checks small finite facts about the charts.

## The statements

Graphs are finite simple graphs (`SimpleGraph V` with `Fintype V`). The order is `Fintype.card V`. Triangles are allowed. All definitions are in [Basic.lean](../MathProofs/ErdosGyarfas/DiameterFour/Basic.lean) and [Statements.lean](../MathProofs/ErdosGyarfas/DiameterFour/Statements.lean).

| Name | Meaning |
|---|---|
| `HasCycleOfLength G m` | `G` has a closed walk of length `m` that is a cycle in Mathlib's sense (`Walk.IsCycle`). |
| `HasCycleOfLengthThrough G v m` | `G` has such a cycle based at the vertex `v`. |
| `HasDyadicCycle G` | `HasCycleOfLength G (2 ^ k)` for some `k`. |
| `DiamLE G d` | `G` is connected and all distances are at most `d`. For a nonempty vertex type this is `G.ediam ≤ d` (`diamLE_iff_ediam_le`). |
| `SingleHubTheorem` | Claim S: `DiamLE G 4`, `deg h > 3`, every other vertex cubic. Then there is a dyadic cycle, and a `C₄` or a `C₈` if the order exceeds 40. |
| `TwoDegreeFourTheorem` | Claim T: `DiamLE G 4`, `h ≠ k`, `deg h = deg k = 4`, every other vertex cubic. Then there is a dyadic cycle. |
| `MixedHubTheorem` | Claim M: `DiamLE G 4`, `deg h = 4`, `deg k = 5`, every other vertex cubic. Then there is a dyadic cycle, and a `C₄` or a `C₈` if the order exceeds 40. |
| `DucoffeDumitruOrder40` | Theorem 5.1(1) of arXiv:2609.28594v1: a nonempty graph of minimum degree at least three and order at most 40 has a dyadic cycle. |
| `DucoffeDumitruCubic48` | Theorem 5.1(3): a nonempty cubic graph of order at most 48 has a dyadic cycle. |
| `SingleHubSmall` | Theorem 5.1(1) on claim S's graphs with a vertex at distance four from the hub: order at most 40 gives a dyadic cycle. |
| `TwoDegreeFourSmall` | Theorem 5.1(1) on claim T's graphs with nonadjacent hubs: order at most 40 gives a dyadic cycle. |
| `TwoDegreeFourAdjacent` | Theorem 5.1(3), after deleting the hub edge, on claim T's graphs with adjacent hubs: there is a dyadic cycle. |
| `MixedHubSmall` | Theorem 5.1(1) on claim M's graphs: order at most 40 gives a dyadic cycle. |
| `SingleHubGap` | Claim S's hypotheses, a vertex at distance four from the hub, and order 41–46. Then there is a `C₄` or a `C₈`. |
| `TwoDegreeFourGap` | Claim T's hypotheses, nonadjacent hubs, and order 42, 44, 46 or 48. Then there is a dyadic cycle. |
| `MixedHubGap` | Claim M's hypotheses and order 41, 43, 45, 47 or 49. Then there is a `C₄` or a `C₈`. |
| `SingleHubResidualGap` | `SingleHubGap` at orders 41–44. |
| `SingleHubResidualGap43` | `SingleHubGap` at orders 41–43. |
| `SingleHubResidualGap42` | `SingleHubGap` at orders 41–42. |
| `SingleHubResidualGap42NoFarC6` | `SingleHubGap` at orders 41–42, plus the hypothesis that at order 42 no far vertex lies on a `C₆`. It implies `SingleHubResidualGap42`. |
| `SingleHubResidualGap42Horiz` | `SingleHubGap` at orders 41–42, plus the hypotheses that at order 42 no far vertex lies on a `C₆` and every far root has an edge inside its layer three. It implies `SingleHubResidualGap42NoFarC6`. |
| `SingleHubResidualGap41` | `SingleHubGap` at order 41. It implies `SingleHubResidualGap42Horiz` (and `SingleHubResidualGap42`). |
| `TwoDegreeFourResidualGap` | `TwoDegreeFourGap` at orders 42 and 44. |
| `TwoDegreeFourResidualGap42` | `TwoDegreeFourGap` at order 42. |
| `MixedHubResidualGap` | `MixedHubGap` at orders 41, 43 and 45. |
| `MixedHubResidualGap43` | `MixedHubGap` at orders 41 and 43 (order 45 is proved in `MixedHub45`). |
| `MixedHubResidualGap41` | `MixedHubGap` at order 41 (orders 45 and 43 are proved in `MixedHub45` and `MixedHub43`). |

## The theorems

| Theorem | Statement |
|---|---|
| `radius_three` | Let `G` be connected, `h` a vertex with a neighbour, every other vertex cubic, and every vertex within distance three of `h`. Then `G` has a `C₄` or a `C₈`. |
| `card_le_46_of_far` | With `DiamLE G 4`, every vertex other than `h` cubic, and a vertex at distance four from `h`, the order is at most 46. |
| `card_le_48_of_two_degree_four`, `card_even_of_two_degree_four` | Under claim T's hypotheses the order is at most 48 and even. |
| `card_le_49_of_mixed`, `card_odd_of_mixed` | Under claim M's hypotheses the order is at most 49 and odd. |
| `degree_deleteEdges_eq_three` | Under claim T's hypotheses, if the hubs are adjacent, deleting their edge leaves a cubic graph. |
| `deficit_identity` | At a root `x` with every vertex within distance four, the vertices within distance two cubic and those at distance three of degree at least three: `n + 7 horiz₁ + 3 horiz₂ + horiz₃ + 10 b₂ + 4 b₃ + b₄ = 46 + t`, where `t` is the degree excess on layer three. |
| `SingleHubFar.card_le_44` | With `DiamLE G 4`, `deg h > 3`, every other vertex cubic, a vertex at distance four from `h`, and no `C₄` and no `C₈`, the order is at most 44. |
| `false_of_top_order` | With `DiamLE G 4`, hubs `h ≠ k` of degrees `dₕ, dₖ > 3` with `dₕ + dₖ ≤ 14`, and every other vertex cubic, the order is not `46 + (dₕ - 3) + (dₖ - 3)`. No cycle hypothesis. |
| `false_of_sub_two` | As above with `dₕ + dₖ ≤ 13` and no `C₈`: if every vertex at distance at least three from both hubs is at distance three from one of them, the order is not `44 + (dₕ - 3) + (dₖ - 3)`. |
| `false_of_mixed_47` | Under claim M's hypotheses with no `C₈`, the order is not 47. |
| `TwoDegreeFour46.false_of_46` | Under claim T's hypotheses with nonadjacent hubs, no `C₄` and no `C₈`, the order is not 46. |
| `card_le_44_of_single_hub` | Under claim S's hypotheses with no `C₄` and no `C₈`: a vertex is at distance four from the hub, and the order is at most 44. |
| `SingleHub44.false_of_44` | Under claim S's hypotheses with a vertex at distance four from the hub, no `C₄` and no `C₈`, the order is not 44. |
| `card_le_43_of_single_hub` | Under claim S's hypotheses with no `C₄` and no `C₈`: a vertex is at distance four from the hub, and the order is at most 43. |
| `SingleHub43.false_of_43` | Under the same hypotheses, the order is not 43. |
| `card_le_42_of_single_hub` | Under the same hypotheses, a vertex is at distance four from the hub and the order is at most 42. |
| `SingleHubHex42.false_of_42` | Under the same hypotheses with order 42, no layer-three vertex of a far root has two parents. |
| `Residual.no_far_c6_of_42` | Under the same hypotheses with order 42, no far vertex lies on a `C₆`. |
| `Completion.check_hub_degree` | Changing the degree target at a vertex never mentioned by a certificate preserves acceptance of that certificate. |
| `card_le_44_of_two_degree_four` | Under claim T's hypotheses with nonadjacent hubs, no `C₄` and no `C₈`, the order is at most 44. |
| `TwoDegreeFour44.false_of_44` | Under claim T's hypotheses with nonadjacent hubs, no `C₄` and no `C₈`, the order is not 44. |
| `card_le_42_of_two_degree_four` | Under claim T's hypotheses with nonadjacent hubs, no `C₄` and no `C₈`, the order is at most 42. |
| `Completion.check_sound` | A state that the certificate checker `Completion.check` accepts is consistent with no completion. A completion is a graph on `Fin n` with the target degrees, no `C₄`, no `C₈` and diameter at most four. |
| `card_le_45_of_mixed` | Under claim M's hypotheses with no `C₈`, the order is at most 45. |
| `singleHubSmall_of`, `twoDegreeFourSmall_of`, `mixedHubSmall_of` | `DucoffeDumitruOrder40` implies `SingleHubSmall`, `TwoDegreeFourSmall`, `MixedHubSmall`. |
| `twoDegreeFourAdjacent_of` | `DucoffeDumitruCubic48 → TwoDegreeFourAdjacent`. |
| `singleHubTheorem_of_small` | `SingleHubSmall → SingleHubGap → SingleHubTheorem`. |
| `twoDegreeFourTheorem_of_small` | `TwoDegreeFourSmall → TwoDegreeFourAdjacent → TwoDegreeFourGap → TwoDegreeFourTheorem`. |
| `mixedHubTheorem_of_small` | `MixedHubSmall → MixedHubGap → MixedHubTheorem`. |
| `singleHubTheorem_of` | `DucoffeDumitruOrder40 → SingleHubGap → SingleHubTheorem`. |
| `twoDegreeFourTheorem_of` | `DucoffeDumitruOrder40 → DucoffeDumitruCubic48 → TwoDegreeFourGap → TwoDegreeFourTheorem`. |
| `mixedHubTheorem_of` | `DucoffeDumitruOrder40 → MixedHubGap → MixedHubTheorem`. |
| `singleHubGap_of_residual`, `twoDegreeFourGap_of_residual`, `mixedHubGap_of_residual` | Each residual proposition implies its gap proposition. |
| `singleHubTheorem_of_small_residual` | `SingleHubSmall → SingleHubResidualGap → SingleHubTheorem`. |
| `twoDegreeFourTheorem_of_small_residual` | `TwoDegreeFourSmall → TwoDegreeFourAdjacent → TwoDegreeFourResidualGap → TwoDegreeFourTheorem`. |
| `mixedHubTheorem_of_small_residual` | `MixedHubSmall → MixedHubResidualGap → MixedHubTheorem`. |
| `singleHubTheorem_of_residual` | `DucoffeDumitruOrder40 → SingleHubResidualGap → SingleHubTheorem`. |
| `twoDegreeFourTheorem_of_residual` | `DucoffeDumitruOrder40 → DucoffeDumitruCubic48 → TwoDegreeFourResidualGap → TwoDegreeFourTheorem`. |
| `mixedHubTheorem_of_residual` | `DucoffeDumitruOrder40 → MixedHubResidualGap → MixedHubTheorem`. |
| `twoDegreeFourResidualGap_of_42` | `TwoDegreeFourResidualGap42 → TwoDegreeFourResidualGap`. |
| `twoDegreeFourTheorem_of_small_residual42` | `TwoDegreeFourSmall → TwoDegreeFourAdjacent → TwoDegreeFourResidualGap42 → TwoDegreeFourTheorem`. |
| `twoDegreeFourTheorem_of_residual42` | `DucoffeDumitruOrder40 → DucoffeDumitruCubic48 → TwoDegreeFourResidualGap42 → TwoDegreeFourTheorem`. |
| `singleHubResidualGap_of_43` | `SingleHubResidualGap43 → SingleHubResidualGap`. |
| `singleHubTheorem_of_small_residual43` | `SingleHubSmall → SingleHubResidualGap43 → SingleHubTheorem`. |
| `singleHubTheorem_of_residual43` | `DucoffeDumitruOrder40 → SingleHubResidualGap43 → SingleHubTheorem`. |
| `singleHubResidualGap_of_42` | `SingleHubResidualGap42 → SingleHubResidualGap43`. |
| `singleHubTheorem_of_small_residual42` | `SingleHubSmall → SingleHubResidualGap42 → SingleHubTheorem`. |
| `singleHubTheorem_of_residual42` | `DucoffeDumitruOrder40 → SingleHubResidualGap42 → SingleHubTheorem`. |
| `singleHubResidualGap_of_no_far_c6` | `SingleHubResidualGap42NoFarC6 → SingleHubResidualGap42`. |
| `singleHubTheorem_of_small_no_far_c6` | `SingleHubSmall → SingleHubResidualGap42NoFarC6 → SingleHubTheorem`. |
| `singleHubTheorem_of_no_far_c6` | `DucoffeDumitruOrder40 → SingleHubResidualGap42NoFarC6 → SingleHubTheorem`. |
| `horiz_three_of_42` | At order 42, every far root has an edge inside its layer three and at most two vertices of layer four with two parents. |
| `SingleHub42F.two_horiz_of_42` | At order 42, with no far `C₆`, every far root has two edges inside its layer three (`horiz₃ = 4`) and no folds (`b₄ = 0`). |
| `SingleHub42H.false_of_two_horiz_tight` | At order 42, a tight far root cannot have `horiz₃ = 4`. |
| `SingleHub42.false_of_42` | Under claim S's hypotheses with a vertex at distance four from the hub, no `C₄` and no `C₈`, the order is not 42. |
| `card_le_41_of_single_hub` | Under claim S's hypotheses with no `C₄` and no `C₈`: a vertex is at distance four from the hub and the order is at most 41. |
| `singleHubResidualGap_no_far_c6_of_horiz` | `SingleHubResidualGap42Horiz → SingleHubResidualGap42NoFarC6`. |
| `singleHubTheorem_of_small_horiz` | `SingleHubSmall → SingleHubResidualGap42Horiz → SingleHubTheorem`. |
| `singleHubTheorem_of_horiz` | `DucoffeDumitruOrder40 → SingleHubResidualGap42Horiz → SingleHubTheorem`. |
| `singleHubResidualGap_horiz_of_41` | `SingleHubResidualGap41 → SingleHubResidualGap42Horiz`. |
| `singleHubResidualGap_of_41` | `SingleHubResidualGap41 → SingleHubResidualGap42`. |
| `singleHubTheorem_of_small_residual41` | `SingleHubSmall → SingleHubResidualGap41 → SingleHubTheorem`. |
| `singleHubTheorem_of_residual41` | `DucoffeDumitruOrder40 → SingleHubResidualGap41 → SingleHubTheorem`. |
| `Completion.check_ex_of_nil`, `check_one_of_nil`, `check_two_of_nil`, `check_add_second` | A certificate checked with `ex = []` (or a single hub) that never mentions the hub label(s) in any `sat` or `deg` node refutes every completion with those hubs at arbitrary degrees. |
| `SingleHubHex41.false_of_41` | Under claim S's hypotheses with a far hub at order 41, no `C₄` and no `C₈`, no far vertex lies on a `C₆`. |
| `SingleHub41H.false_of_two_horiz_fold` | Under the same hypotheses at order 41 with a tight far root, `horiz₃ = 4` and `b₄ = 1` gives a contradiction (49 universal orbit certificates). |
| `SingleHub41.false_of_41` | Under claim S's hypotheses with a far hub, no `C₄` and no `C₈`, the order is not 41. |
| `card_le_40_of_single_hub`, `singleHub_four_or_eight_of_gt_40` | Under claim S's hypotheses, no `C₄` and no `C₈` forces `n ≤ 40`; equivalently `n > 40` forces a `C₄` or `C₈`. |
| `singleHubResidualGap41`, `singleHubResidualGap`, `singleHubGap` | Complete unconditional proofs of `SingleHubResidualGap41`, `SingleHubResidualGap`, and `SingleHubGap`. |
| `singleHubTheorem_of_singleHubSmall`, `singleHubTheorem_of_dd` | `SingleHubSmall → SingleHubTheorem` and `DucoffeDumitruOrder40 → SingleHubTheorem` (zero residual gap). |
| `TwoDegreeFour42.false_of_42` | Under claim T's hypotheses with nonadjacent hubs, no `C₄` and no `C₈`, the order is not 42. |
| `card_le_40_of_two_degree_four`, `twoDegreeFour_four_or_eight_of_gt_40` | Under claim T's hypotheses with nonadjacent hubs, no `C₄` and no `C₈` forces `n ≤ 40`; equivalently `n > 40` forces a `C₄` or `C₈`. |
| `twoDegreeFourResidualGap42`, `twoDegreeFourResidualGap`, `twoDegreeFourGap` | Complete unconditional proofs of `TwoDegreeFourResidualGap42`, `TwoDegreeFourResidualGap`, and `TwoDegreeFourGap`. |
| `twoDegreeFourTheorem_of_small_adj`, `twoDegreeFourTheorem_of_dd` | `TwoDegreeFourSmall → TwoDegreeFourAdjacent → TwoDegreeFourTheorem` and `DucoffeDumitruOrder40 → DucoffeDumitruCubic48 → TwoDegreeFourTheorem` (zero residual gap). |
| `MixedHub45.false_of_45` | Under claim M's hypotheses with no `C₄` and no `C₈`, the order is not 45. |
| `card_le_43_of_mixed` | Under claim M's hypotheses with no `C₄` and no `C₈`, the order is at most 43. |
| `mixedHubResidualGap_of_43` | `MixedHubResidualGap43 → MixedHubResidualGap`. |
| `mixedHubTheorem_of_small_residual43`, `mixedHubTheorem_of_residual43` | `MixedHubSmall → MixedHubResidualGap43 → MixedHubTheorem` and `DucoffeDumitruOrder40 → MixedHubResidualGap43 → MixedHubTheorem`. |
| `MixedHub43.false_of_43` | Under claim M's hypotheses with no `C₄` and no `C₈`, the order is not 43. |
| `card_le_41_of_mixed` | Under claim M's hypotheses with no `C₄` and no `C₈`, the order is at most 41. |
| `mixedHubResidualGap43_of_41`, `mixedHubResidualGap_of_41` | `MixedHubResidualGap41 → MixedHubResidualGap43` and `MixedHubResidualGap41 → MixedHubResidualGap`. |
| `mixedHubTheorem_of_small_residual41`, `mixedHubTheorem_of_residual41` | `MixedHubSmall → MixedHubResidualGap41 → MixedHubTheorem` and `DucoffeDumitruOrder40 → MixedHubResidualGap41 → MixedHubTheorem`. |

## Proof map

All modules are in `lean/MathProofs/ErdosGyarfas/DiameterFour/`. The default target builds them, through `Mathproofs.lean` and the umbrella `MathProofs/ErdosGyarfas/DiameterFour.lean`.

| Module | Role |
|---|---|
| `Basic` | The definitions above; the `C₄`, `C₆` and `C₈` constructors; monotonicity of cycles under supergraphs; `dist_le_dist_add_one_of_adj` and `exists_parent` (breadth-first parents). |
| `NonBacktracking` | `exists_cycle`: in a finite set where every element has exactly two neighbours under a symmetric irreflexive relation, the non-backtracking walk from an edge is periodic with period `L ≥ 3`, and `f i = f j ↔ i % L = j % L`. |
| `RadiusThree` | The radius-three proof, under the structure `Hyp`, which bundles the hypotheses with "no `C₄`, no `C₈`". The labels, the four-edge rule `Hyp.four_edge`, then Steps 1–6: `no_R2`, `no_QQ_at_paired`, `no_paired`, `no_R`, `triangle` and `P_matched`, and `false_of_hyp`. |
| `Layers` | Distance layers and balls. `card_layer_succ_le` (layer growth), `card_le_moore` (order at most `46` plus the degree excess on layer three), `card_ball_two_add_le`, `exists_far`, the handshake identity, and the excess with two hubs (`sum_excess_two`, `min_degree_of_two_hubs`). |
| `Statements` | The propositions above. |
| `Reduction` | The order bounds, parities, the adjacent-hub reduction, the restrictions of Theorem 5.1, and the implications from the gap propositions. |
| `Deficit` | `nbrAt`, `horiz`, `surplus`; the layer equations by double counting; `deficit_identity`; what vanishing or small deficits say about edges inside a layer and about parents. |
| `Rooted` | Paths at a root with small deficits: no three-step climb by two layers (`dist_ne_three`), unique grandparents (`eq_of_dist_le_two`), no hexagon through the root (`no_hexagon`), cones (`exists_cone`, `eq_of_cone`, `exists_cone_nbr`), one vertex of layer three at distance three (`eq_of_dist_three`), `exists_nbr_four_four` and `false_of_same_cone`. Facts about cubic vertices. |
| `ChartTree`, `Climb`, `RootedTree` | The shared labelled tree, layer counts and climbing, tree construction, covers, rim neighbours and automorphisms. |
| `SingleHubCore` | The order-free single-hub hypotheses, the far-root deficit count, hub parity and degree bound, and chart transfer. |
| `SingleHubFar`, `SingleHubTree` | `SingleHubFar.card_le_44`: orders 45 and 46 of a hub of eccentricity four, under the structure `Hyp`. Far-tree construction, degree parity and bound, fold labels and chart transfer for the order-43 and order-44 proofs. |
| `MergedTree` | The labelled radius-three tree with one merged layer-three vertex: its construction, covers and rim children. |
| `TwoHubs` | W-roots: `wroot_identity`, `exists_nbr_far_from_hubs`; `false_of_top_order`, `false_of_sub_two`, `false_of_mixed_47`. |
| `TwoDegreeFour46` | `TwoDegreeFour46.false_of_46`: the cone argument at a W-root seeing neither hub, under the structure `Hyp`. |
| `Completion` | Completions, search states and refutation certificates. The checker `check`, written with recursors so that the kernel evaluates it, and its soundness `check_sound`. From a labelling of a graph by a chart to a completion: `bijective_of_labelling`, `false_of_labelling`. Degree independence at vertices a certificate never mentions: `check_ex_congr`, `check_hub_degree`. |
| `TwoDegreeFour44` | `TwoDegreeFour44.false_of_44`. The submodules: `Charts` (the five charts), `Basic` (the hypotheses and chart transfer; layer facts are in `Climb`), `CaseA` (no far vertex at distance four from both hubs), `CaseB` (one hub or both hubs at distance three; `Hyp.false_of_44`). The generated certificate modules are `ChartA.Rows00`–`Rows09`, `ChartB1h.Rows00`, `ChartB1s.Rows00`, `ChartB2s.Rows00` and `ChartB2c.Rows00`, and the five assemblies `Chart*.All`. |
| `SingleHub44` | `SingleHub44.false_of_44`. `Charts` defines AB, AC, Cs, Cn and F; `Cases`, `CaseAC`, `CaseCs`, `CaseCn` and `CaseFolds` normalize and label every case. Their 297 rows and the 249 two-hub rows are generated by [`certgen.cpp`](../../research/eg-diameter-four-hubs/lean-certificate/certgen.cpp), in 20 and 19 certificate modules respectively. |
| `SingleHub43` | `SingleHub43.false_of_43`. `Folds` excludes three folds. `Labelling` assigns the rim slots for any eligible horizontal edge and the normalized fold; `Charts` and `Certificates` cover all 3,006 rows in 250 generated modules. |
| `SingleHubHex42` | `SingleHubHex42.false_of_42` and the two directions between a far `C₆` and a second parent in layer three. `Labelling` assigns the merged-tree rim slots; 46 generated modules cover all 168 rows. |
| `SingleHubRim` | Rim folds at a far root from the order-free hypotheses (`FarTight`): at most two folds, and at order 42 an edge inside layer three of every far root. |
| `SingleHub42F` | Order 42, one edge inside layer three and two folds (`SingleHub42F.two_horiz_of_42`): `Chart`, `Charts`, `Labelling`, `Certificates`, and 172 generated modules covering 86 feasible charts (3,648 rows). |
| `SingleHub42H` | Order 42, two edges inside layer three and no folds (`SingleHub42H.false_of_two_horiz_tight`): `Chart`, `Charts`, `Normalize` (1,024-element automorphism group reducing to 29 orbits), `Labelling`, `Certificates`, and 71 generated modules covering 1,400 rows. |
| `SingleHub42` | `SingleHub42.false_of_42`, combining `SingleHubHex42`, `SingleHubRim`, `SingleHub42F` and `SingleHub42H`. |
| `SingleHubHex41` | Order 41, far `C₆` (`SingleHubHex41.false_of_41`): `Chart`, `Labelling`, and 5 generated certificate modules (`Certs11_12`, `Certs17_19_Bulk`, `Certs17_19_P21`, `Certs17_19_P34`, `Certs`; 33,206 nodes, 10 cut pieces). |
| `SingleHub41H` | Order 41, no far `C₆` (`SingleHub41H.false_of_two_horiz_fold`): `Chart`, `Labelling`, `Normalize`, and 3 generated certificate modules (`Certs00`, `Certs01`, `Certificates`; 49 orbits, 5,974 nodes). |
| `SingleHub41` | `SingleHub41.false_of_41`, combining `SingleHubHex41`, `SingleHubRim`, and `SingleHub41H`. |
| `TreeChart`, `MergedChart` | Generic parameterized full-tree and merged-tree chart builders, labellings, and hub-free refutation transfers for arbitrary layer-three hub excesses, horizontal edges, and folds. |
| `TwoDegreeFour42` | `TwoDegreeFour42.false_of_42`: `Basic`, `CaseT0`, `CaseNot0Mixed`, `CaseNot0Tree`, and 7 generated modules (`Normalize`, `CertsT0`, `CertsMixed`, `CertsT1_00`, `CertsT1_01`, `CertsT1`, `CertsT2`; 294 orbits/charts, 38,463 nodes, 1 cut piece). |
| `MixedHub45` | `MixedHub45.false_of_45` and 1 generated certificate module `MixedHub45/Certs.lean` (6 universal hub-free charts, 10,894 nodes, 2 cut pieces). |
| `MixedHub43` | `MixedHub43.false_of_43`: `Defs`, `Basic`, `CaseT0`, `CaseB3`, `CaseT2`, `CaseT3`, and 12 generated modules (`CertsT0`, `CertsB3`, `CertsT2`, `CertsT3_Base`, `CertsT3_00`, `CertsT3_01`, `CertsT3`, `NormalizeT0`, `NormalizeB3`, `NormalizeT2`, `NormalizeT3_A`, `NormalizeT3_B`; 1,507 orbits/charts, 121,263 nodes, 1 cut-piece orbit). |
| `Residual` | The unconditional order bounds `40`, `40`, `41`; unconditional proofs of `SingleHubGap` and `TwoDegreeFourGap`; `MixedHubResidualGap43` and `MixedHubResidualGap` from `MixedHubResidualGap41`; the headline claims from Theorem 5.1 (or its restrictions) alone for S and T, and plus `MixedHubResidualGap41` for M. |

## Scope

- **External input.** Theorem 5.1 of Ducoffe–Dumitru is a SAT-modulo-symmetries computation. Neither the dossier nor this formalization replays it. It is stated for nonempty vertex sets, which the theorem's "graph of order `n`" with a minimum degree presupposes. The restrictions `SingleHubSmall`, `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent` and `MixedHubSmall` are the only forms the reduction uses.
- **Gap cases.** The dossier settles the gap propositions by written proofs and exact C++17 enumerations:
  - S: written proofs at orders 45 and 46; 4,904 enumerated cases at orders 41–44. **All** orders 41–46 are now proved in Lean (`SingleHubFar`, `SingleHub44`, `SingleHub43`, `SingleHub42`, `SingleHub41`), completely proving `SingleHubGap`.
  - T: written proofs at orders 46 and 48; enumerations at orders 42 and 44. **All** nonadjacent-hub gap orders 42, 44, 46, 48 are now proved in Lean (`TwoHubs`, `TwoDegreeFour46`, `TwoDegreeFour44`, `TwoDegreeFour42`), completely proving `TwoDegreeFourGap`.
  - M: written proofs at orders 47 and 49; enumerations at orders 45, 43 and 41. Orders 49, 47, 45 and 43 are proved in Lean (`TwoHubs`, `MixedHub45`, `MixedHub43`), leaving only `MixedHubResidualGap41` (order 41).

  The written proofs are formalized here (`SingleHubFar`, `TwoHubs`, `TwoDegreeFour46`); the Lean arguments follow the dossier's deficit count, cones and forks, and replace its boundary counts by local arguments at a root. `replay.sh` rebuilds the enumerations and checks their exact output. The sole remaining unformalized residual gap proposition is `MixedHubResidualGap41` at order 41 in M, alongside the four external Theorem 5.1 restrictions (`SingleHubSmall`, `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent`, `MixedHubSmall`). The proved cases use their own case analyses and kernel-checked certificates rather than formalizing the original enumerators.
- **Dossier Lean files.** The dossier's `single-hub/Deficit.lean`, `two-degree-four/Deficit.lean` and `single-hub/RimSaturation.lean` target Lean 4.27.0. They stay outside the `lean/` package and are not used here. The module `Deficit` of this package derives the layer equations that the dossier's `Deficit.lean` takes as hypotheses.

The preprint is [`preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/`](../../preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/). `VERIFY-140.md` at the repository root records the build, axiom and replay evidence (Parts I–VIII).
