# Controlled swap and primitive network tables

The word comparator now gives uniquely determined outputs equal in value to min and max of the two input words. At each position two muxes use six more gates, and one shared complement of the selection bit is computed once. Combined with the five comparison gates per bit, the exact trace count is 11w+1. This count excludes wire fan-out, input pins, and conversion of the full trace to a finite-slot network.

The concrete finite-slot model now supports any one table of arity at most three, ternary fan-out and binary-connective gates, NOT, and unary pins. The splitter copies one bit to two outputs. Contracting a pinned splitter port produces exactly the prescribed Boolean indicator, not a characteristic-sensitive multiplicity. No construction of the complete Batcher network with its volume bound is claimed.

Replay: Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Checked the two module contents individually with `lake env lean --trust=0 -DwarningAsError=true`, exit 0 for both. Source SHA-256:

- Network.lean: 123ff6be191bb4345334a80bb5415abe02c8accd1d8371fd5ac6c7d27a3a9e65
- WordComparator.lean: 5884d4e2625d4c8479788a2b8f8f4176a5d0409891d016b4067d3cbd2e1a8f07

Actual axiom output (standard only):

```
'Mathproofs.MatrixExponent.Network.eval_binaryGate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.eval_notGate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.eval_singleGate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.eval_splitter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.splitter_pin_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.twice_volume_le_five_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.eval_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.eval_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.eval_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.volume_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.Network.eval_substitute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.WordComparator.carry_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.WordComparator.carry_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.WordComparator.trace_iff' depends on axioms: [propext]
'Mathproofs.MatrixExponent.WordComparator.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.WordComparator.acceptance_unique' depends on axioms: [propext]
'Mathproofs.MatrixExponent.WordComparator.gateCount_eq' depends on axioms: [propext]
'Mathproofs.MatrixExponent.WordComparator.valid_swapTrace_iff' depends on axioms: [propext, Quot.sound]
'Mathproofs.MatrixExponent.WordComparator.swapOutputs_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.WordComparator.swapGateCount_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
