# Erdős–Gyárfás in diameter four: one or two exceptional degrees (PR #140)

**[PROVED]** The three original propositions hold unconditionally. In a finite connected
simple graph of diameter at most four with all other vertices cubic, each of these
degree profiles forces a cycle whose length is a power of two.

| Exceptional degrees | Theorem | Stronger four- or eight-cycle conclusion |
|---|---|---|
| One degree greater than three | `singleHubTheorem` | Order > 38 |
| Four and four, adjacent or nonadjacent | `twoDegreeFourTheorem` | Order > 40 |
| Four and five | `mixedHubTheorem` | Order > 39 |

The joint theorem is `allThreeTheorems`. The [original propositions](../MathProofs/ErdosGyarfas/DiameterFour/Statements.lean)
are unchanged. The order bounds and finite searches below explain how the proofs fit together.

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

**[PROVED]** Order 42 with two degree-four hubs (nonadjacent or adjacent), completing **all** nonadjacent gap orders `42, 44, 46, 48` of Claim T unconditionally. `TwoDegreeFour42.false_of_42` and the generalized `TwoDegreeFour42.false_of_42_any` are in [DiameterFour/TwoDegreeFour42.lean](../MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour42.lean); [DiameterFour/Residual.lean](../MathProofs/ErdosGyarfas/DiameterFour/Residual.lean) derives `card_le_40_of_two_degree_four`, `twoDegreeFour_four_or_eight_of_gt_40`, `twoDegreeFourResidualGap42`, `twoDegreeFourResidualGap`, and `twoDegreeFourGap`. Built on the shared parameterized chart engines `TreeChart` and `MergedChart`, the nonadjacent proof covers `t = 0` (33 orbits/charts, 5,153 nodes), `t ∈ {1, 2}` merged (`b₃ = 1`, 5 charts, 2,953 nodes), `t = 1` tree (`b₃ = 0`, 181 orbits, 21,382 nodes), and `t = 2` tree (`b₃ = 0`, 75 orbits, 8,975 nodes) — 294 orbits/charts and 38,463 certificate nodes total (1 cut piece) — while the adjacent-hub `t = 2` branch adds 2 one-node certificates in `TwoDegreeFourAdj/Certs42.lean`.

**[PROVED]** Adjacent degree-four hubs at **all** orders `> 40` (`42, 44, 46, 48`), eliminating `DucoffeDumitruCubic48` (Theorem 5.1(3)) completely. [DiameterFour/TwoDegreeFourAdj.lean](../MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFourAdj.lean) proves `TwoDegreeFourAdj.card_le_40_of_two_degree_four_adj` and `TwoDegreeFourAdj.twoDegreeFour_four_or_eight_of_gt_40_adj` by combining `TwoHubs.false_of_top_order` (order `48`), `TwoDegreeFourAdj.false_of_46` (`Order46.lean`: 67 zero-cut certificates in `Certs46.lean`, 11,134 nodes), `TwoDegreeFourAdj.false_of_44` (`Order44.lean`: 1 universal hub-independent certificate in `Certs44.lean`, 411 nodes, plus analytical `t = 1` and `t = 2` contradictions), and `TwoDegreeFour42.false_of_42_any` (order `42`, 2 certificates in `Certs42.lean`, 2 nodes) — 70 zero-cut certificates and 11,547 nodes total. Consequently [DiameterFour/Residual.lean](../MathProofs/ErdosGyarfas/DiameterFour/Residual.lean) proves `card_le_40_of_two_degree_four_all`, `twoDegreeFour_four_or_eight_of_gt_40_all`, `twoDegreeFourAdjacent_of_dd40`, and `twoDegreeFourTheorem_of_dd40`.

**[PROVED]** Order 45 with mixed hubs of degrees four and five. `MixedHub45.false_of_45` is in [DiameterFour/MixedHub45.lean](../MathProofs/ErdosGyarfas/DiameterFour/MixedHub45.lean), and `card_le_43_of_mixed` strengthens Claim M's unconditional order bound (with no `C₄` and no `C₈`) from 45 to 43. Built on `TreeChart`, the proof excludes `b₃ = 1` at `t ∈ {1, 2, 3}` and refutes the six remaining cases (`t = 0`, `t = 1`, two `t = 2` fold types, two `t = 3` hub positions) via 6 universal hub-free certificates (10,894 nodes, 2 cut pieces).

**[PROVED]** Order 43 with mixed hubs of degrees four and five. `MixedHub43.false_of_43` is in [DiameterFour/MixedHub43.lean](../MathProofs/ErdosGyarfas/DiameterFour/MixedHub43.lean), and `card_le_41_of_mixed` strengthens Claim M's unconditional order bound (with no `C₄` and no `C₈`) from 43 to 41. Built on `TreeChart` and `MergedChart`, the proof executes a non-circular nine-step elimination across `Defs`, `Basic`, `CaseT0`, `CaseB3`, `CaseT2`, and `CaseT3`: `t = 0` (`12` charts, `1,948` nodes), `a₂ = 0` analytically, `b₃ = 1, t ∈ {2, 3}` (`5` charts + `100` orbits, `40,060` nodes, `1` cut-piece orbit), `b₃ = 0, t = 2` (`181` orbits, `16,049` nodes), forcing `dist w h = 3` at every W-root so `b₃ = 1, t = 1` and `b₃ = 0, t = 1` close analytically, and `b₃ = 0, t = 3` (`1,209` orbits, `63,206` nodes) — 1,507 orbit/chart certificates and 121,263 nodes total across 12 generated modules.

**[PROVED]** Order 41 with mixed hubs of degrees four and five, completing **all** gap orders `41, 43, 45, 47, 49` of Claim M unconditionally. `MixedHub41.false_of_41` is in [DiameterFour/MixedHub41.lean](../MathProofs/ErdosGyarfas/DiameterFour/MixedHub41.lean); [DiameterFour/Residual.lean](../MathProofs/ErdosGyarfas/DiameterFour/Residual.lean) derives `card_le_40_of_mixed`, `mixedHub_four_or_eight_of_gt_40`, `mixedHubResidualGap41`, `mixedHubResidualGap43`, `mixedHubResidualGap`, and `mixedHubGap`. Built on `TreeChart`, `MergedChart`, and the new layer-two-edge chart engine `L2Chart`, the proof executes a non-circular eight-step elimination across `Defs`, `Basic`, `CaseT0`, `CaseA2`, `CaseB3T2`, `CaseT2`, `CaseB3T13`, and `CaseT3`: `exists_w_edge` (existence of a W-edge root), `t = 0` (`16` merged charts, `81,377` nodes, `16` cut pieces + `66` full-tree orbits, `8,100` nodes), `b₃ ≤ 1` at W-edge roots analytically, `a₂ = 1` (`100` L2-chart orbits, `13,904` nodes), `b₃ = 1, t = 2` (`102` orbits / `109` specs, `53,893` nodes, `10` cut pieces), `b₃ = 0, t = 2` (`760` orbits, `22,671` nodes), `b₃ = 0, t = 1` analytically and `b₃ = 1, t ∈ {1, 3}` (`62` orbits, `7,973` nodes), and `b₃ = 0, t = 3` (`2,479` orbits, `48,174` nodes) — **3,585 orbits (3,592 certificates, 26 cut pieces) and 236,092 certificate nodes** across 24 generated modules.

**[PROVED]** Orders 40 and 39 with a single hub of eccentricity four, pushing Claim S's unconditional `{C₄, C₈}` threshold down from `n > 40` to **`n > 38`** (`SingleHub40.false_of_40`, `SingleHub39.false_of_39`, `card_le_39_of_single_hub`, `card_le_38_of_single_hub`, `singleHub_four_or_eight_of_gt_38`). Built on `L2Chart`, `MergedChart`, and `TreeChart`, `SingleHub40` refutes order `40` across `a₂ = 1` (7 bucketed universal certificates across 5 shards, 34 cut pieces, 126,847 nodes), `b₃ = 1` (17 orbits: 12 `1h0f` + 5 `0h2f`, 2 cut pieces, 17,998 nodes), and `FarTight` (28 `2h2f` orbits with 1 cut piece [6,384 nodes] + 160 `3h0f` orbits [4,270 nodes]) — 155,499 nodes across 11 generated modules — while `SingleHub39` refutes order `39` across `a₂ = 1` (4 orbits, 590 nodes), `b₃ = 1` (47 orbits: 41 `1h1f` + 6 `0h3f`, 1 cut piece, 22,037 nodes), and `FarTight` (290 `3h1f` orbits, 10,209 nodes) — 32,836 nodes across 8 generated modules (**188,335 nodes total**). Parity (`card_odd_of_mixed`) likewise pushes Claim M's unconditional `{C₄, C₈}` threshold from `n > 40` to **`n > 39`** (`card_le_39_of_mixed`, `mixedHub_four_or_eight_of_gt_39`).

**[PROVED]** Full formalization of **Sections 2–4 of Ducoffe–Dumitru** (arXiv:2609.28594v1) and **Royle's theorem (`n ≤ 15`) unconditionally** for every finite graph of minimum degree `≥ 3` ([DiameterFour/DucoffeDumitru.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru.lean) and submodules):
- Section 2 (`Connectivity.lean`): Lemma 2.1 (`edge_in_dyadic_plus_one_cycle`), Corollary 2.2 (`connected`, `not_isBridge`, `isEdgeConnected_two`), Theorem 2.3 (`cut_vertex_structure`, all 7 parts), Corollary 2.4 (`biconnected_of_even`);
- Section 3 (`Basic.lean`, `Doubling.lean`): Lemma 3.1 (`edges_le_of_two_degenerate`), Lemma 3.2 (all 5 Royle reductions), Theorem 3.3 (`edges_le_two_mul_sub_two`), Proposition 3.4 (`two_mul_card_le_three_mul_low`), Lemma 3.5 (`card_lowVertsOf_two_le`, plus the `h = 4` sharpening `card_lowVertsOf_two_le_four_of_high_eq_four`), Corollary 3.6 (`lowVerts_ne_lowVertsOf_two`), Theorem 3.7 (`three_mul_high_add_three_le`: `3h + 3 ≤ n`), Theorem 3.8 (`no_dyadic_subdivision`);
- Section 4 (`Conjectures.lean`): Theorem 4.2 (`conjecture41_iff_erdosGyarfas`) and Theorem 4.4 (`conjecture43_iff_bipartite_erdosGyarfas`);
- Analytical `n ≤ 9` (`SmallOrders.lean`: `hasCycleOfLength_four_of_le_9`) and unconditional Royle's theorem `n ≤ 15` (`Cert.lean`, `Royle15.lean`, `Royle15/{Defs,Certs00..Certs16,All}.lean`: 115 degree-sequence cases — 6 `h = 0`, 14 `h = 1`, 80 `h = 2`, 15 `h = 3` — across 17 certificate shards totalling 720,972 nodes, proving `DucoffeDumitru.hasDyadicCycle_of_le_15` and `IsMinCounterexample.sixteen_le_card`).

### General graphs through order 38

**[PROVED]** [Orders38.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Orders38.lean)
proves that every nonempty finite simple graph with at most 38 vertices and minimum
degree at least three has a cycle of power-of-two length. No connectedness, diameter
or degree-profile hypothesis is needed. In particular
`IsMinCounterexample.thirtynine_le_card` gives a lower bound of 39.

1. Minimize a hypothetical counterexample first by order, then by edge count.
   Vertices of degree at least four are independent. At such a vertex of degree
   `D`, every neighbour is cubic. The absence of a square forces a matching of
   size `t` among the neighbours and distinct outside neighbours. The prescribed
   edges therefore use `1 + 3D − 2t` vertices. The maximum-degree searches exclude
   `D ≥ 10` on 40 labels and `D = 9` on 38 labels, including smaller graphs by
   padding with isolates.
2. If a triangle has a vertex of degree at least four, root the same pattern there.
   The degree lies between four and eight and `t ≥ 1`. The 14 cases seal the
   root's neighbourhood while allowing higher degrees elsewhere. This is essential
   because the chosen triangle need not contain a vertex of maximum degree.
3. Now every triangle is entirely cubic. Root at one such triangle, if present,
   and enforce that constraint on every triangle encountered. Next exclude cycles
   of lengths five, six and seven in order. A four- or eight-cycle would suffice
   already. Finally start with a single edge and exclude all completions with
   no cycle of length below nine. [Cycles.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Symmetric/Girth/Cycles.lean)
   justifies the labellings and the successive girth bounds.
4. [Checker.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Symmetric/Girth/Checker.lean)
   verifies edge splits, permutations, degree bounds, path exclusions and references
   to exact earlier states. A vertex on a recorded edge needs at least three
   neighbours. A leaf may rule out all but two by showing that each extra edge
   would close a dyadic cycle or a cycle shorter than the current girth bound.
   A vertex on a triangle with four recorded neighbours is also impossible in
   the cubic-triangle case. All certificate computations use `decide +kernel`.
5. [Coverage.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Symmetric/Girth/Coverage.lean)
   combines the cases. In the reverse direction, restricting a padded completion
   with a known edge to its support gives a nonempty graph of minimum degree at
   least three. This yields the old star and single-hub root statements without
   a second computation.

[DegreeBounds.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/DegreeBounds.lean)
gives a strict upper bound `degreeCutoff n` on the maximum degree of a minimal
counterexample of order at most 40. It is 3 through order 38 and 10 at orders 39
and 40. Only the last two orders can occur under this bound.

### Completing the three profiles

[SingleHub.lean](../MathProofs/ErdosGyarfas/DiameterFour/SingleHub.lean) uses
`ducoffeDumitruMin_15_38` and `singleHubTheorem_of_ddMin38`. The general result
handles every order through 38. Above 38 a four- or eight-cycle is guaranteed.

[TwoHubTheorems.lean](../MathProofs/ErdosGyarfas/DiameterFour/TwoHubTheorems.lean) covers
orders up to 39 in M and 40 in T. [Pair.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Symmetric/Hub/Pair.lean)
labels the hubs first and last. They may be adjacent or nonadjacent, with zero or one common
neighbour. Two common neighbours would form a square. This gives four initial states for
each profile. Both hub rows start complete.

In both two-hub searches adding isolates preserves the following condition on nonisolated
vertices. Every pair has intersecting closed radius-two balls, witnessed by a midpoint
of a shortest path. [Distance.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Symmetric/Hub/Distance.lean)
bounds the balls from above using the remaining possible neighbours and verified path
exclusions. A `far` leaf proves disjointness and witnesses that each centre is incident
with a recorded edge. [Checker.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Symmetric/Hub/Checker.lean)
implements this test alongside the symmetry, degree and path tests.

The four hypotheses used in the original profile reductions are now available as
corollaries. `singleHubSmall`, `mixedHubSmall` and `twoDegreeFourSmall` cover the
orders through 40 specified in [Statements.lean](../MathProofs/ErdosGyarfas/DiameterFour/Statements.lean).
`twoDegreeFourAdjacent` covers adjacent degree-four hubs at every order. The direct
proofs above establish these four statements without assuming either general result
of Ducoffe and Dumitru.

### Section 5 and the separate general bounds

**[PROVED]** [Section5.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Section5.lean)
formalizes the coverage arguments of [Ducoffe–Dumitru §5](https://arxiv.org/html/2609.28594v1#S5).
It proves that a relabelling-invariant search loses no class if it retains every
lexicographically least adjacency word. It gives the predicates E₀–E₅, their invariance,
the structural conditions justifying them, and the three implications to Theorem 5.1
from the relevant smaller-order results and zero-counts.

For Table 1, [Threshold.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Threshold.lean)
and [TableOne.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/TableOne.lean)
compose the bidirectional sequential counters. For each graph the edge assignment
extends to a CNF model exactly when the corresponding predicate holds (E₂ uses `n ≥ 3`).
[Search.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Search.lean)
proves a finite closed splitting tree exists exactly when the semantic zero-count holds.
A branch may close on conflicting assignments, a falsified clause, a dyadic cycle of
forced edges, or a permutation taking the upper graph below the lower graph in
adjacency-word order. If the symmetry test gives no witness, splitting is still possible.
Only the edge projection enters either graph test. The search calculus does not certify
the execution of CaDiCaL, Glasgow or the authors' propagators.

**[REDUCED]** The general part of Theorem 5.1 would follow from excluding minimal
counterexamples at orders 39 and 40. The graph theorem gives the E₀ and E₁
refutations for every positive order through 38, and E₂ for 3 through 38.
`theorem51_part1_of_sms38` and `theorem51_part1_of_tableOne38` allow either
E₁ or E₂ at each of the two remaining orders. The two-hub proofs above
rely on extra hypotheses and give no such general refutations.

[Residual.lean](../MathProofs/ErdosGyarfas/DiameterFour/Residual.lean) retains
the earlier implications from general minimal-counterexample exclusions.
`ducoffeDumitruMin_15_of_38` combines the new result with an exclusion starting
above 38. For M the general route would need just 39, and for T it would need
both 39 and 40. All three claims are already proved unconditionally.

[BoundedSearch.lean](../MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/BoundedSearch.lean)
proves `TableOne.split_e1` and `TableOne.split_e2`. Both encodings enforce the lower degree
bound and independence of high vertices. The large-degree part has a refutation, and a
refutation exists with the additional strict cap precisely when one exists without it.
The proof transfers the edge projection between assignments and reselects the auxiliary
bits. `theorem51_part1_of_boundedTableOne38` asks for the capped searches alone.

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
| `MixedHub41.false_of_41` | Under claim M's hypotheses with no `C₄` and no `C₈`, the order is not 41. |
| `card_le_40_of_mixed`, `mixedHub_four_or_eight_of_gt_40` | Under claim M's hypotheses, no `C₄` and no `C₈` forces `n ≤ 40`; equivalently `n > 40` forces a `C₄` or `C₈`. |
| `mixedHubResidualGap41`, `mixedHubResidualGap43`, `mixedHubResidualGap`, `mixedHubGap` | Complete unconditional proofs of `MixedHubResidualGap41`, `MixedHubResidualGap43`, `MixedHubResidualGap`, and `MixedHubGap`. |
| `mixedHubTheorem_of_mixedHubSmall`, `mixedHubTheorem_of_dd` | `MixedHubSmall → MixedHubTheorem` and `DucoffeDumitruOrder40 → MixedHubTheorem` (zero residual gap). |
| `TwoDegreeFour42.false_of_42_any` | Under claim T's hypotheses (adjacent or nonadjacent hubs), no `C₄` and no `C₈`, the order is not 42. |
| `TwoDegreeFourAdj.false_of_44`, `TwoDegreeFourAdj.false_of_46` | Under claim T's hypotheses with adjacent hubs, no `C₄` and no `C₈`, the order is neither 44 nor 46. |
| `TwoDegreeFourAdj.card_le_40_of_two_degree_four_adj`, `TwoDegreeFourAdj.twoDegreeFour_four_or_eight_of_gt_40_adj` | Under claim T's hypotheses with adjacent hubs, no `C₄` and no `C₈` forces `n ≤ 40`; equivalently `n > 40` forces a `C₄` or `C₈`. |
| `card_le_40_of_two_degree_four_all`, `twoDegreeFour_four_or_eight_of_gt_40_all` | Under claim T's hypotheses (adjacent or nonadjacent hubs), no `C₄` and no `C₈` forces `n ≤ 40`; equivalently `n > 40` forces a `C₄` or `C₈`. |
| `twoDegreeFourAdjacent_of_dd40`, `twoDegreeFourTheorem_of_dd40` | `DucoffeDumitruOrder40 → TwoDegreeFourAdjacent` and `DucoffeDumitruOrder40 → TwoDegreeFourTheorem` (eliminating `DucoffeDumitruCubic48`). |
| `allThreeTheorems_of_dd40` | `DucoffeDumitruOrder40 → SingleHubTheorem ∧ TwoDegreeFourTheorem ∧ MixedHubTheorem`. |
| `SingleHub40.false_of_40`, `SingleHub39.false_of_39` | Under claim S's hypotheses with a far hub, no `C₄` and no `C₈`, the order is neither 40 nor 39. |
| `card_le_39_of_single_hub`, `card_le_38_of_single_hub`, `singleHub_four_or_eight_of_gt_38` | Under claim S's hypotheses, no `C₄` and no `C₈` forces `n ≤ 38`; equivalently `n > 38` forces a `C₄` or `C₈`. |
| `card_le_39_of_mixed`, `mixedHub_four_or_eight_of_gt_39` | Under claim M's hypotheses, parity and `n ≤ 40` force `n ≤ 39`; equivalently `n > 39` forces a `C₄` or `C₈`. |
| `DucoffeDumitru.hasCycleOfLength_four_of_le_9` | Analytical proof: every nonempty graph of order `n ≤ 9` and minimum degree `≥ 3` contains a `C₄`. |
| `DucoffeDumitru.hasDyadicCycle_of_le_15`, `IsMinCounterexample.sixteen_le_card` | Unconditional Royle's theorem: every nonempty graph of order `n ≤ 15` and minimum degree `≥ 3` contains a dyadic cycle; every minimal counterexample has `n ≥ 16`. |
| `DucoffeDumitru.IsMinCounterexample.cut_vertex_structure`, `biconnected_of_even`, `edges_le_two_mul_sub_two`, `three_mul_high_add_three_le`, `no_dyadic_subdivision`, `conjecture41_iff_erdosGyarfas`, `conjecture43_iff_bipartite_erdosGyarfas` | Complete formalization of Ducoffe–Dumitru (arXiv:2609.28594v1) Sections 2–4. |
| `DucoffeDumitruMin`, `DucoffeDumitru.IsReducedMinCounterexample`, `ducoffeDumitruOrder40_of_min15`, `ducoffeDumitruOrder40_of_reduced` | Exact minimal-counterexample residual on `(lo, hi]` and reduction of `DucoffeDumitruOrder40` to structurally reduced minimal counterexamples on `16 ≤ n ≤ 40`. |
| `singleHubTheorem_of_ddMin38`, `mixedHubTheorem_of_ddMin39`, `twoDegreeFourTheorem_of_ddMin40`, `allThreeTheorems_of_ddMin40`, `allThreeTheorems_of_reduced` | Earlier reductions of all three headline theorems to minimal counterexamples on `16 ≤ n ≤ 38` (S), `16 ≤ n ≤ 39` (M), and `16 ≤ n ≤ 40` (T). |
| `Symmetric.Girth.check_sound`, `Symmetric.Girth.cases38`, `hasDyadicCycle_of_le_38` | Soundness, coverage and the general graph theorem through order 38. |
| `Gate.equisat`, `TableOne.e0_equisat`, `TableOne.e1_equisat`, `TableOne.e2_equisat` | Correct CNFs on shared edge bits, with existential counter variables. |
| `TableOne.closed_iff_noModel`, `refutation_e0`, `refutation_e1`, `refutation_e2` | Search refutations and semantic zero-counts agree. |
| `ducoffeDumitruMin_15_38`, `ducoffeDumitruOrder40_of_min38`, `theorem51_part1_of_sms38` | Orders 16–38 discharged. Only orders 39 and 40 remain for the general theorem through 40. |
| `theorem51_part1_of_bounded38`, `theorem51_part1_of_boundedTableOne38` | Reductions by maximum degree and by closed search, each sufficient at orders 39 and 40. |
| `singleHubTheorem`, `mixedHubTheorem`, `twoDegreeFourTheorem` | All three conclusions at every order. |
| `allThreeTheorems` | `SingleHubTheorem ∧ TwoDegreeFourTheorem ∧ MixedHubTheorem`. |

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
| `TwoDegreeFour42` | `TwoDegreeFour42.false_of_42` and `TwoDegreeFour42.false_of_42_any`: `Basic`, `CaseT0`, `CaseNot0Mixed`, `CaseNot0Tree`, and 7 generated modules (`Normalize`, `CertsT0`, `CertsMixed`, `CertsT1_00`, `CertsT1_01`, `CertsT1`, `CertsT2`; 294 nonadjacent orbits/charts, 38,463 nodes, 1 cut piece; plus 2 adjacent-hub charts in `TwoDegreeFourAdj.Certs42`). |
| `TwoDegreeFourAdj` | `card_le_40_of_two_degree_four_adj` and `twoDegreeFour_four_or_eight_of_gt_40_adj`: `Order44`, `Order46`, and 3 generated zero-cut certificate modules (`Certs42`, `Certs44`, `Certs46`; 70 certificates, 11,547 nodes total). Eliminates `DucoffeDumitruCubic48` from `TwoDegreeFourTheorem`. |
| `MixedHub45` | `MixedHub45.false_of_45` and 1 generated certificate module `MixedHub45/Certs.lean` (6 universal hub-free charts, 10,894 nodes, 2 cut pieces). |
| `MixedHub43` | `MixedHub43.false_of_43`: `Defs`, `Basic`, `CaseT0`, `CaseB3`, `CaseT2`, `CaseT3`, and 12 generated modules (`CertsT0`, `CertsB3`, `CertsT2`, `CertsT3_Base`, `CertsT3_00`, `CertsT3_01`, `CertsT3`, `NormalizeT0`, `NormalizeB3`, `NormalizeT2`, `NormalizeT3_A`, `NormalizeT3_B`; 1,507 orbits/charts, 121,263 nodes, 1 cut-piece orbit). |
| `L2Chart` | Shared parameterized layer-two-edge (`horiz₂ = 2, b₂ = b₃ = 0`) chart builder, labelling, automorphism groups (`256` for sibling L2 edge, `64` for cross-branch L2 edge), and rim-fold/distance lemmas. |
| `MixedHub41` | `MixedHub41.false_of_41`: `Defs`, `Basic`, `CaseT0`, `CaseA2`, `CaseB3T2`, `CaseT2`, `CaseB3T13`, `CaseT3`, and 24 generated modules (`15` `Certs*` and `9` `Normalize*`; 3,585 orbits / 3,592 certificates, 236,092 nodes, 26 cut pieces across `CertsT0_M*` and `CertsB3T2_Cut`). |
| `SingleHub40` | `SingleHub40.false_of_40`: `Defs`, and 11 generated modules (`CertsA2_00..04`, `CertsA2`, `CertsB3_00`, `CertsB3`, `NormalizeB3`, `CertsTight`, `NormalizeTight`; 7 bucketed `a₂ = 1` certs + 17 `b₃ = 1` orbits + 28 `2h2f` + 160 `3h0f` orbits, 155,499 nodes, 37 `.hole` cut pieces). |
| `SingleHub39` | `SingleHub39.false_of_39`: `Defs`, and 8 generated modules (`CertsA2_00`, `CertsA2`, `NormalizeA2`, `CertsB3_00`, `CertsB3`, `NormalizeB3`, `CertsTight`, `NormalizeTight`; 4 `a₂ = 1` + 47 `b₃ = 1` + 290 `3h1f` orbits, 32,836 nodes, 1 `.hole` cut piece). |
| `DucoffeDumitru` | Full formalization of Ducoffe–Dumitru §§2–4 and Royle's theorem `n ≤ 15`: `Basic`, `Doubling`, `Connectivity`, `Conjectures`, `SmallOrders`, `Cert`, `Royle15`, `Royle15/Defs`, and 18 generated modules (`Royle15/Certs00..Certs16`, `Royle15/All`; 115 degree-sequence cases, 720,972 nodes), plus umbrella `DucoffeDumitru.lean` (`DucoffeDumitruMin`, `IsReducedMinCounterexample`). |
| `DucoffeDumitru/Cert16`, `Orders17` | Diameter-free checker with 16-cycles and 129 degree-profile cases in 83 shards and one assembly module. |
| `DucoffeDumitru/Symmetric`, `Symmetric/Girth`, `Orders38`, `DegreeBounds`, `BoundedSearch` | Maximum-degree exclusions and triangle and girth cases, with 19,614 generated shards and twelve assembly modules. |
| `DucoffeDumitru/Section5`, `Threshold`, `TableOne`, `Search` | SMS semantics, Section 5 coverage, sequential-counter composition, concrete CNFs and partial assignments. |
| `Residual` | Unconditional upper bounds 38 (S), 39 (M), 40 (T), the three gap propositions, and reductions to general minimal counterexamples. |
| `DucoffeDumitru.Symmetric.Hub` | The midpoint condition, upper bounds on balls, checker soundness, two families of two-hub certificates and the earlier single-hub roots by restriction. |
| `SingleHub`, `TwoHubTheorems` | Combine the general theorem, diameter searches and upper bounds to cover every order for the three profiles. |

## Scope

- **General question.** The general part of Theorem 5.1 through order 40 remains open in Lean at orders 39 and 40. The other two parts have conditional coverage theorems for bipartite graphs through 66 and cubic graphs through 48.
- **Unconditional results** include all three full claims, the following general bound and the stronger thresholds.
  - General `δ ≥ 3` on 1–38 by `DucoffeDumitru.hasDyadicCycle_of_le_38`.
  - S: orders `n > 38` (`SingleHubFar`, `SingleHub44`–`SingleHub39`) → `singleHubGap`, `card_le_38_of_single_hub`, `singleHub_four_or_eight_of_gt_38`.
  - T (nonadjacent hubs): orders `n > 40` (`TwoHubs`, `TwoDegreeFour46`, `TwoDegreeFour44`, `TwoDegreeFour42`) → `twoDegreeFourGap`, `card_le_40_of_two_degree_four`, `twoDegreeFour_four_or_eight_of_gt_40`.
  - T (adjacent hubs): orders `n > 40` (`TwoHubs`, `TwoDegreeFourAdj/Order46`, `TwoDegreeFourAdj/Order44`, `TwoDegreeFour42.false_of_42_any`) → `TwoDegreeFourAdj.card_le_40_of_two_degree_four_adj`, `card_le_40_of_two_degree_four_all`, `twoDegreeFour_four_or_eight_of_gt_40_all`.
  - M: orders `n > 39` (`TwoHubs`, `MixedHub45`, `MixedHub43`, `MixedHub41`, `card_odd_of_mixed`) → `mixedHubGap`, `card_le_39_of_mixed`, `mixedHub_four_or_eight_of_gt_39`.

The [certificate directory](../../research/eg-diameter-four-hubs/lean-certificate/) describes both generators and the kernel checks.
- **Dossier Lean files.** The dossier's `single-hub/Deficit.lean`, `two-degree-four/Deficit.lean` and `single-hub/RimSaturation.lean` target Lean 4.27.0. They stay outside the `lean/` package and are not used here. The module `Deficit` of this package derives the layer equations that the dossier's `Deficit.lean` takes as hypotheses.

The [preprint](../../preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/) and [Part XIII of the verification receipt](../../VERIFY-140.md) give the current order and degree bounds.
