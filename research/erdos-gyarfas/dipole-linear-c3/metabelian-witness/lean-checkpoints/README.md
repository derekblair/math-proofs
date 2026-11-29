# Lean checkpoints for the metabelian Schreier proof

These Lean 4.27.0 files use narrow Init imports and no external packages. Run `sh replay.sh /path/to/lean` (or omit the argument with Lean on PATH). Each source file was independently replayed from a fresh or exact isolated copy. No imported project theorem, new axiom, or `sorry` is needed.

| File | What Lean checks |
| --- | --- |
| TapeBranching.lean | Finite collision-tree and ranked certificate-DAG soundness produces a simple dyadic cycle in the actual adjacency relation; the chart/readout interface derives return and collision equations. |
| RowDerivation.lean | Soundness of explicit signed, additive row derivations; no axioms. |
| TapeDemo.lean | An exact finite test exercising a genuine repeated-vertex branch of the checker. |
| ImageNineChart.lean | A literal 16-edge size-nine displacement profile: exact affine return and all collision dispositions. The graph theorem assumes local edge transport and the affine/properness interpretation of its rows, rather than assuming the cycle or the collision ledger. |
| AffineNineDemo.lean | Three actual finite two-row affine slit graphs over F₃², with a checked simple 8-cycle in each. This finite fixture is not the arbitrary-ambient size-nine theorem. |
| AffineInit.lean | Exact return of the 32-edge order-two tape is x+b+Tb+T²b if T³=I. Only the second offset's norm must vanish for closure; bridge legality and affine inverses are also checked. This module makes no simplicity claim. |
| ReachableSquareTerm.lean | An additive involution T is the identity when the square of its affine map is transitive by forward/backward steps. The theorem does not assume finite order or odd cardinality and uses no axioms. |

The row-derivation kernel is not yet wired to HNF/atlas data; the symbolic landmark is one profile, not the whole atlas. The group-to-fiber coordinate reduction, the other marked quotient proofs, outer descent, normal 2-subgroup extension and final theorem are not proved in Lean by these files. Graph results here use only Lean's printed standard axioms when listed.

[Written theorem and proof map](../THEOREM-METABELIAN-SCHREIER.md).
