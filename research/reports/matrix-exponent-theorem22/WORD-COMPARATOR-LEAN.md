# Fixed-width word comparator checkpoint

The discovery stage is not part of this work: this is a formalization of the comparator mechanism in the pinned source of issue #278, not a new matrix-multiplication result.

The finite-word value reads the most significant bit first. Carry is initialized to false for strict comparison and true for non-strict comparison. At each bit, its update is the majority of the complement of the first bit, the second bit, and the inner comparison. It is implemented by one unary and four binary gates per bit. Lean verifies both numerical comparisons, that the gate trace is uniquely forced by a word pair and the seed, and that pinning the non-strict comparison output to true is equivalent to the required order and has at most one trace. The five gates per bit are a gate-trace count, not yet a maximal-arity-three network volume count.

Replay: Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `lake env lean --trust=0 -DwarningAsError=true <absolute-path-to-WordComparator.lean>`, exit 0. Source SHA-256 `287bd30c2bb7ca9890d3b307a97d0130a671f3c64e661c80859675844e70ecd5`.

Actual axiom output:
```
'Mathproofs.MatrixExponent.WordComparator.carry_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.WordComparator.carry_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.WordComparator.trace_iff' depends on axioms: [propext]
'Mathproofs.MatrixExponent.WordComparator.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mathproofs.MatrixExponent.WordComparator.acceptance_unique' depends on axioms: [propext]
'Mathproofs.MatrixExponent.WordComparator.gateCount_eq' depends on axioms: [propext]
```

Next: controlled word swap; explicit fan-out with ternary equality, pins and indicator tables; prove unique internal completion in actual finite-slot semantics and account for all wires and vertices. The uniform Part 1 bound remains open in Lean. Parts 2 and 3 are outside this checkpoint.
