import MathProofs.ErdosGyarfas.DiameterFour.Reduction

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
* `DiameterFour.Statements`: the three headline theorems, Ducoffe–Dumitru Theorem 5.1 (1) and
  (3), and the finite-order gap cases, as propositions.
* `DiameterFour.Reduction`: each headline theorem from Theorem 5.1 and its gap proposition
  (`singleHubTheorem_of`, `twoDegreeFourTheorem_of`, `mixedHubTheorem_of`).
-/
