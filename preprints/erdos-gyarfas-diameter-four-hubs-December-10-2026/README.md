# Erdős–Gyárfás in diameter four with one or two exceptional degrees: the radius-three theorem and order bounds in Lean, and a reduction to finitely many enumerated cases

[`paper.tex`](paper.tex) and [`paper.pdf`](paper.pdf) record the results of pull request
#140 (`research/eg-diameter-four-hubs/`) at the scope at which Lean establishes them. The
verification receipt is [`VERIFY-140.md`](../../VERIFY-140.md) at the repository root (Parts I–X).

## The dossier's claims

The graphs are finite connected simple graphs of diameter at most four. Triangles are allowed.
- **S, single hub.** One vertex has degree greater than three and all others are cubic. Then
  G has a cycle whose length is a power of two (a dyadic cycle), and a C4 or a C8 if the order
  exceeds 40.
- **T, two degree-four hubs.** Exactly two vertices have degree four and all others are cubic.
  Then G has a dyadic cycle.
- **M, mixed hubs.** One vertex has degree four, one has degree five, and all others are cubic.
  Then G has a dyadic cycle, and a C4 or a C8 if the order exceeds 40.

## What Lean proves

All of it is in
[`lean/MathProofs/ErdosGyarfas/DiameterFour/`](../../lean/MathProofs/ErdosGyarfas/DiameterFour/).
The scope document is
[`lean/docs/erdos-gyarfas-diameter-four-hubs.md`](../../lean/docs/erdos-gyarfas-diameter-four-hubs.md).

- **The radius-three theorem, in full** (`radius_three`). Let G be a finite connected simple
  graph and h a vertex with a neighbour. Suppose every vertex other than h is cubic and every
  vertex is within distance three of h. Then G has a C4 or a C8. No bound on the degree of h,
  on the diameter or on triangles is assumed.
- **Order bounds and parity.** A hub of eccentricity four forces order at most 46. In T the
  order is at most 48 and even. In M it is at most 49 and odd.
- **Adjacent hubs in T.** Deleting the edge between the two hubs leaves a cubic graph.
- **The rooted deficit identity** (`deficit_identity`). Take a root x. Suppose every vertex is
  within distance four of x, the vertices within distance two of x are cubic, and those at
  distance three have degree at least three. Then
  `n + 7 horiz₁ + 3 horiz₂ + horiz₃ + 10 b₂ + 4 b₃ + b₄ = 46 + t`. Lean derives the layer
  equations from the graph. Here `horizᵢ` is twice the number of edges inside layer i.
- **The dossier's written gap proofs.** In diameter at most four:
  - S with no C4 and no C8: the hub has eccentricity four and the order is at most 44
    (`card_le_44_of_single_hub`, from `SingleHubFar.card_le_44`; this covers orders 45 and 46);
  - T with nonadjacent hubs, no C4 and no C8: the order is at most 44
    (`card_le_44_of_two_degree_four`; orders 46 and 48);
  - M with no C8: the order is at most 45 (`card_le_45_of_mixed`; orders 47 and 49);
  - with no cycle hypothesis at all, T never has order 48 and M never has order 49
    (`false_of_top_order`).
- **Order 44 in S** (`SingleHub44.false_of_44`). With one hub of degree greater than three, all
  other vertices cubic, a vertex at distance four from the hub, and no C4 or C8, the order is not
  44. Consequently it is at most 43 (`card_le_43_of_single_hub`). The Lean proof formalizes the
  dossier's case analysis into charts AB, AC, Cs, Cn and F. All 297 rows, trying every hub
  placement and every odd degree 5, 7, …, 21, are refuted by certificates checked with
  `decide +kernel` through the sound checker `Completion.check_sound`.
- **Order 44 in T** (`TwoDegreeFour44.false_of_44`). With two nonadjacent degree-four hubs, no
  C4 and no C8, the order is not 44, so it is at most 42 (`card_le_42_of_two_degree_four`).
  The Lean proof follows its case analysis down to five labelled charts, A, B1h, B1s, B2s and
  B2c, with 249 rows (placements of the hubs), checked in the same way.
- **Order 43 in S** (`SingleHub43.false_of_43`). Under the same hypotheses, the order is not 43,
  so it is at most 42 (`card_le_42_of_single_hub`). Three folds are eliminated by cycle arguments.
  One horizontal edge and one fold give 54 labelled charts, with 3,006 placement-and-degree rows
  and 1,509,451 certificate nodes. The generic slot-indexed labelling avoids a symmetry quotient.
- **Order 42 in S** (`SingleHub42.false_of_42`). Under the same hypotheses, the order is not
  42, so it is at most 41 (`card_le_41_of_single_hub`). Four modules settle the order-42 cases:
  - `SingleHubHex42`: no far vertex lies on a C6 (`Residual.no_far_c6_of_42`), using one
    merged-tree chart with 21 rim labels and 168 kernel-checked rows (3,231,268 search nodes and
    1,051 cut pieces before degree sharing);
  - `SingleHubRim`: every far root is tight, has at most two folds, and therefore has an edge
    inside layer three (`Residual.horiz_three_of_42`);
  - `SingleHub42F`: one horizontal edge and two folds (`horiz₃ = 2, b₄ = 2`) give 86 feasible
    charts and 3,648 kernel-checked rows (293,897 certificate nodes, no cut pieces), leaving only
    two horizontal edges and no folds (`SingleHub42F.two_horiz_of_42`);
  - `SingleHub42H`: two horizontal edges and no folds (`horiz₃ = 4, b₄ = 0`) normalize under
    the 1,024 rooted-tree automorphisms preserving branch C (`SingleHub42H.Normalize`) to 29
    orbit representatives with 1,400 rows (175 hub positions, each sharing one hub-independent
    certificate across all eight odd degrees; 73 cut pieces below 8,000 nodes; 2,539,657 search
    nodes before degree sharing).
- **Order 41 in S — `SingleHubGap` proved unconditionally** (`SingleHub41.false_of_41`,
  `card_le_40_of_single_hub`, `singleHubGap`). Using hub-independent universal certificates
  (`Completion.check_ex_of_nil`, `Completion.check_one_of_nil`), `SingleHubHex41` excludes a far C6 across both fold orbits in
  5 certificates (33,206 nodes, 10 cut pieces, covering all 360 rows), and `SingleHub41H` refutes
  all 49 feasible two-edge, one-fold orbits (5,974 nodes, no cut pieces). Thus every gap order
  41–46 of S is now proved in Lean (`singleHub_four_or_eight_of_gt_40`).
- **Order 42 in T — `TwoDegreeFourGap` proved unconditionally** (`TwoDegreeFour42.false_of_42`,
  `TwoDegreeFour42.false_of_42_any`, `card_le_40_of_two_degree_four`, `twoDegreeFourGap`). Built on
  the shared parameterized chart engines `TreeChart` and `MergedChart`, the nonadjacent proof
  covers `t = 0` (33 orbits/charts, 5,153 nodes), `t ∈ {1, 2}` merged (`b₃ = 1`, 5 charts, 2,953
  nodes), `t = 1` tree (181 orbits, 21,382 nodes), and `t = 2` tree (75 orbits, 8,975 nodes) — 294
  orbits/charts and 38,463 certificate nodes total (1 cut piece) — and `false_of_42_any` extends
  the proof to adjacent hubs via 2 one-node certificates in `TwoDegreeFourAdj.Certs42`. Thus every
  nonadjacent-hub gap order 42, 44, 46, 48 of T is proved in Lean
  (`twoDegreeFour_four_or_eight_of_gt_40`).
- **Adjacent hubs in T at all orders `> 40` — `DucoffeDumitruCubic48` eliminated**
  (`TwoDegreeFourAdj.card_le_40_of_two_degree_four_adj`, `card_le_40_of_two_degree_four_all`,
  `twoDegreeFour_four_or_eight_of_gt_40_all`, `twoDegreeFourAdjacent_of_dd40`,
  `twoDegreeFourTheorem_of_dd40`). Combines `TwoHubs.false_of_top_order` (order 48),
  `TwoDegreeFourAdj.false_of_46` (67 zero-cut certificates in `Certs46`, 11,134 nodes),
  `TwoDegreeFourAdj.false_of_44` (1 universal certificate in `Certs44`, 411 nodes, plus analytical
  `t = 1, 2` contradictions), and `TwoDegreeFour42.false_of_42_any` (2 certificates in `Certs42`,
  2 nodes) — 70 zero-cut certificates and 11,547 nodes total. Theorem 5.1(3)
  (`DucoffeDumitruCubic48`) is no longer needed anywhere in PR #140.
- **Order 45 in M** (`MixedHub45.false_of_45`, `card_le_43_of_mixed`). Built on `TreeChart`, the
  proof excludes `b₃ = 1` at `t ∈ {1, 2, 3}` and refutes the six remaining cases (`t = 0, 1, 2, 3`)
  via 6 universal hub-free certificates (10,894 nodes, 2 cut pieces), tightening Claim M's
  unconditional order bound (no C4, no C8) from 45 to 43.
- **Order 43 in M** (`MixedHub43.false_of_43`, `card_le_41_of_mixed`). Built on `TreeChart` and
  `MergedChart`, the proof executes a non-circular nine-step elimination across `Defs`, `Basic`,
  `CaseT0`, `CaseB3`, `CaseT2`, and `CaseT3` (`t = 0`: 12 charts, 1,948 nodes; `a₂ = 0`
  analytically; `b₃ = 1, t ∈ {2, 3}`: 5 charts + 100 orbits, 40,060 nodes, 1 cut-piece orbit;
  `b₃ = 0, t = 2`: 181 orbits, 16,049 nodes; `b₃ = 1, t = 1` and `b₃ = 0, t = 1` analytically
  from `dist w h = 3`; `b₃ = 0, t = 3`: 1,209 orbits, 63,206 nodes) — 1,507 orbit/chart
  certificates and 121,263 nodes total across 12 generated modules, tightening Claim M's
  unconditional order bound (no C4, no C8) from 43 to 41.
- **Order 41 in M — `MixedHubGap` proved unconditionally** (`MixedHub41.false_of_41`,
  `card_le_40_of_mixed`, `mixedHub_four_or_eight_of_gt_40`, `mixedHubResidualGap41`,
  `mixedHubGap`). Built on `TreeChart`, `MergedChart`, and the layer-two-edge chart engine
  `L2Chart`, the proof executes an eight-step non-circular elimination across `Defs`, `Basic`,
  `CaseT0`, `CaseA2`, `CaseB3T2`, `CaseT2`, `CaseB3T13`, and `CaseT3`: W-edge existence, `t = 0`
  (`16` merged charts, `81,377` nodes, `16` cut pieces + `66` full-tree orbits, `8,100` nodes),
  `b₃ ≤ 1` at W-edge roots analytically, `a₂ = 1` (`100` L2-chart orbits, `13,904` nodes),
  `b₃ = 1, t = 2` (`102` orbits / `109` specs, `53,893` nodes, `10` cut pieces), `b₃ = 0, t = 2`
  (`760` orbits, `22,671` nodes), `b₃ = 0, t = 1` analytically and `b₃ = 1, t ∈ {1, 3}` (`62`
  orbits, `7,973` nodes), and `b₃ = 0, t = 3` (`2,479` orbits, `48,174` nodes) — 3,585 orbits
  (3,592 certificates, 26 cut pieces) and 236,092 nodes across 24 generated modules. Thus every
  gap order 41, 43, 45, 47, 49 of M is proved unconditionally in Lean.
- **Orders 40 and 39 in S — unconditional threshold lowered to `n > 38`**
  (`SingleHub40.false_of_40`, `SingleHub39.false_of_39`, `card_le_39_of_single_hub`,
  `card_le_38_of_single_hub`, `singleHub_four_or_eight_of_gt_38`). Built on `L2Chart`,
  `MergedChart`, and `TreeChart`, `SingleHub40` (11 generated modules, 155,499 nodes, 37 `.hole`
  cut pieces: 7 bucketed `a₂ = 1` certs, 17 `b₃ = 1` orbits, 28 `2h2f` + 160 `3h0f` orbits) and
  `SingleHub39` (8 generated modules, 32,836 nodes, 1 `.hole` cut piece: 4 `a₂ = 1`, 47 `b₃ = 1`,
  and 290 `3h1f` orbits) exclude orders 40 and 39 in S. Parity (`card_odd_of_mixed`) likewise
  lowers Claim M's unconditional threshold to **`n > 39`** (`card_le_39_of_mixed`,
  `mixedHub_four_or_eight_of_gt_39`).
- **Ducoffe–Dumitru Sections 2–4 and Royle's theorem (`n ≤ 15`) unconditionally**
  (`DucoffeDumitru/{Basic,Doubling,Connectivity,Conjectures,SmallOrders,Cert,Royle15}.lean`,
  `DucoffeDumitru.lean`). Formalizes all structural theorems of Sections 2–4 of Ducoffe–Dumitru
  (arXiv:2609.28594v1: Lemma 2.1, Corollary 2.2, Theorem 2.3 [7 parts], Corollary 2.4, Lemma 3.1,
  Lemma 3.2 [5 Royle reductions], Theorem 3.3, Proposition 3.4, Lemma 3.5 + `h = 4` sharpening,
  Corollary 3.6, Theorem 3.7 `3h + 3 ≤ n`, Theorem 3.8, Theorems 4.2 and 4.4), proves `n ≤ 9`
  analytically (`hasCycleOfLength_four_of_le_9`), and proves Royle's theorem `n ≤ 15`
  unconditionally for every graph of minimum degree `≥ 3` (`hasDyadicCycle_of_le_15`,
  `IsMinCounterexample.sixteen_le_card`, 115 degree-sequence cases across 17 certificate shards,
  720,972 nodes).
- **The certificates.** The untrusted generator is
  [`certgen.cpp`](../../research/eg-diameter-four-hubs/lean-certificate/certgen.cpp). It
  regenerates all 670 committed generated modules byte for byte (578 legacy per-row modules plus
  92 universal modules for `SingleHubHex41`, `SingleHub41H`, `TwoDegreeFour42`,
  `TwoDegreeFourAdj`, `MixedHub45`, `MixedHub43`, `MixedHub41`, `SingleHub40`, `SingleHub39`, and
  `DucoffeDumitru/Royle15`). The certificates use only `decide +kernel`, never `native_decide`.
- **The reduction.** Every finite-order gap order in S, T (both nonadjacent and adjacent hubs) and
  M, plus S at orders 39–40, M at order 40 (parity), and all `δ ≥ 3` graphs at `n ≤ 15`, is
  completely discharged in Lean, leaving **zero** finite-order gap propositions and eliminating
  `DucoffeDumitruCubic48` (Theorem 5.1(3)):
  - The sole remaining unformalized input across all three headline theorems is the tightened
    minimal-counterexample residual **`DucoffeDumitruMin 15 40`** (specifically `16 ≤ n ≤ 38` for
    S, `16 ≤ n ≤ 39` for M, and `16 ≤ n ≤ 40` for T), on minimal counterexamples satisfying all
    Sections 2–3 constraints (`DucoffeDumitru.IsReducedMinCounterexample`).

  The Lean theorems are `singleHubTheorem_of_ddMin38`, `mixedHubTheorem_of_ddMin39`,
  `twoDegreeFourTheorem_of_ddMin40`, `allThreeTheorems_of_ddMin40`, `allThreeTheorems_of_reduced`,
  and `allThreeTheorems_of_dd40` (as well as `singleHubTheorem_of_dd`, `twoDegreeFourAdjacent_of_dd40`,
  `twoDegreeFourTheorem_of_dd40`, `mixedHubTheorem_of_dd`, `singleHubTheorem_of_singleHubSmall`,
  and `mixedHubTheorem_of_mixedHubSmall`). Every earlier theorem and proposition remains available
  with an unchanged statement.

The claims themselves are stated exactly in Lean (`SingleHubTheorem`, `TwoDegreeFourTheorem`,
`MixedHubTheorem`) but are **not proved unconditionally there** because `DucoffeDumitruMin 15 40`
(the `16 ≤ n ≤ 40` part of Ducoffe–Dumitru Theorem 5.1(1)) is an external computer verification
and enters only as a hypothesis. Every case of order `n ≤ 15` (any `δ ≥ 3`), every `n > 38` in S,
every `n > 39` in M, and every `n > 40` in T (adjacent or nonadjacent) is proved unconditionally
in Lean.

The Lean proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. They have
no `sorry`, no `admit` and no `native_decide`. All certificates are checked by `decide +kernel`,
which the Lean kernel evaluates. The repository's CI builds them through `lean/Mathproofs.lean`.

The paper makes no claim about the general conjecture and no priority claim.

## Build

`paper.tex` has been updated to match the complete tranche-9r Lean formalization (`DucoffeDumitru`
Sections 2–4, analytical `n ≤ 9`, unconditional Royle `n ≤ 15`, `SingleHub40`, `SingleHub39`,
`card_le_38_of_single_hub`, `card_le_39_of_mixed`, and tightened reductions `allThreeTheorems_of_ddMin40`
/ `allThreeTheorems_of_reduced`). The committed `paper.pdf` (24 pages, sha256
`a21a8b3b98ff240220aa51cb9d4a0c1bae18e94461d22e35f049f716cbbfe382`) is the verified Tectonic 0.17.0
build from commit `274d17a59` (through `SingleHub42`) and is pending Tectonic regeneration on a
TeX-equipped machine (no TeX or Tectonic binary is installed on `dominic`):

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs --outdir <dir> paper.tex
```

That `SOURCE_DATE_EPOCH` is 2026-12-10T00:00:00Z. With it, repeated builds are byte-identical.
`VERIFY-140.md` records the page count, the fonts and the digest.
