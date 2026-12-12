import MathProofs.ErdosGyarfas.DiameterFour.Residual

/-!
# Erdős–Gyárfás in diameter four: one or two exceptional degrees (PR #140)

Umbrella module for the Lean part of `research/eg-diameter-four-hubs/` and of the preprint
`preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/`.

* `DiameterFour.Basic`: cycles of a given length, dyadic cycles, `DiamLE`, the `C₄`/`C₈`
  constructors, and breadth-first parents.
* `DiameterFour.NonBacktracking`: a two-regular relation on a finite set has a cycle through any
  of its edges (`exists_cycle`).
* `DiameterFour.RadiusThree`: the radius-three theorem (`radius_three`), proved in full.
* `DiameterFour.Layers`: distance layers, the Moore-type bound, radius-two balls, handshake.
* `DiameterFour.Deficit`: the rooted deficit count
  `n + 7 horiz₁ + 3 horiz₂ + horiz₃ + 10 b₂ + 4 b₃ + b₄ = 46 + t` (`deficit_identity`).
* `DiameterFour.Rooted`: path facts at a root with small deficits (grandparents, cones, no
  hexagon through the root).
* `DiameterFour.SingleHubFar`: a single hub of eccentricity four with no `C₄` and no `C₈` forces
  order at most `44` (`SingleHubFar.card_le_44`).
* `DiameterFour.TwoHubs`: two hubs: the top order `46 + excess` is impossible
  (`false_of_top_order`); two below it, every W-root must miss both hubs at distance three
  (`false_of_sub_two`); mixed hubs at order `47` force a `C₈` (`false_of_mixed_47`).
* `DiameterFour.TwoDegreeFour46`: two nonadjacent degree-four hubs at order `46` force a `C₄` or
  a `C₈` (`TwoDegreeFour46.false_of_46`).
* `DiameterFour.Completion`: a checker for refutation certificates of chart completions, proved
  sound (`Completion.check_sound`) and evaluated by the kernel (`decide +kernel`).
* `DiameterFour.TwoDegreeFour44`: two nonadjacent degree-four hubs at order `44` force a `C₄` or
  a `C₈` (`TwoDegreeFour44.false_of_44`), with the charts of `TwoDegreeFour44.Charts`, the
  case analysis of `TwoDegreeFour44.Basic`, `TwoDegreeFour44.CaseA` and `TwoDegreeFour44.CaseB`,
  and generated certificates in `TwoDegreeFour44.Chart*`.
* `DiameterFour.SingleHub44`: one hub of eccentricity four at order `44` forces a `C₄` or a `C₈`
  (`SingleHub44.false_of_44`). `ChartTree`, `Climb`, `RootedTree` and `SingleHubTree` supply the
  shared tree argument; `SingleHub44.Cases`, `CaseAC`, `CaseCs`, `CaseCn` and `CaseFolds` are the
  case analysis, with generated certificates in `SingleHub44.Chart*`.
* `DiameterFour.SingleHubCore`: the order-free hypotheses of the single-hub arguments and their
  first consequences (deficit count at a far root, parity, degree bound, chart refutation).
* `DiameterFour.MergedTree`: the labelled tree of radius three with one vertex of layer three
  having two parents.
* `DiameterFour.SingleHubHex42`: at order `42`, no vertex at distance four from the hub lies on
  a `C₆` (`SingleHubHex42.false_of_42`, `Residual.no_far_c6_of_42`): the merged tree with its 21
  rim labels is one chart, whose 168 rows are kernel-checked in `SingleHubHex42.Chart`.
* `DiameterFour.SingleHubRim`: rim folds at a far root from the order-free hypotheses: at most two
  folds and, at order `42`, an edge inside layer three of every far root
  (`Residual.horiz_three_of_42`).
* `DiameterFour.SingleHub42F`: at order `42`, one edge inside layer three and two folds give 86
  feasible charts (`3,648` placement-and-degree rows in `SingleHub42F.Chart*`), leaving only two
  edges inside layer three and no folds (`SingleHub42F.two_horiz_of_42`).
* `DiameterFour.SingleHub42H`: at order `42`, two edges inside layer three and no folds normalize
  under the `1,024` rooted-tree automorphisms preserving branch `C` (`SingleHub42H.Normalize`) to
  `29` orbit representatives (`1,400` rows in `SingleHub42H.Chart*`).
* `DiameterFour.SingleHub42`: one hub of eccentricity four at order `42` forces a `C₄` or a `C₈`
  (`SingleHub42.false_of_42`), combining `SingleHubHex42`, `SingleHubRim`, `SingleHub42F` and
  `SingleHub42H`.
* `DiameterFour.SingleHub43`: one hub of eccentricity four at order `43` forces a `C₄` or a `C₈`
  (`SingleHub43.false_of_43`). Three folds are excluded; one horizontal edge and one fold give 54
  labelled charts, with all 3,006 placement-and-degree rows in `SingleHub43.Chart*`.
* `DiameterFour.Statements`: the three headline theorems, Ducoffe–Dumitru Theorem 5.1 (1) and
  (3) and their restrictions to the three profiles, the finite-order gap cases and their residual
  parts, including `SingleHubResidualGap41`, `SingleHubResidualGap42Horiz` and
  `TwoDegreeFourResidualGap42`.
* `DiameterFour.Reduction`: each headline theorem from Theorem 5.1 (through its restrictions)
  and its gap proposition (`singleHubTheorem_of`, `twoDegreeFourTheorem_of`,
  `mixedHubTheorem_of`, and the `_of_small` forms).
* `DiameterFour.Residual`: the unconditional order bounds `41`, `42`, `45`, each gap
  proposition from its residual part, `SingleHubResidualGap` from its order-41 part,
  `TwoDegreeFourResidualGap` from its order-42 part, and each headline theorem from Theorem 5.1
  and the residual part (`singleHubTheorem_of_residual41`,
  `twoDegreeFourTheorem_of_residual42`, `mixedHubTheorem_of_residual`, and the `_of_small_*`
  forms).
-/
