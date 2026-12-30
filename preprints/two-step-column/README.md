# Two-step columns and signed differences

The [note](paper.pdf) and [Lean proof](../../lean/Mathproofs/NumberTheory/TwoStepColumn.lean)
treat one prime, one complete column with minimum zero and one nonzero shift.
The theorem assumes exactly two distinct signed differences for that shift.
It makes no asymptotic or novelty claim.

- `TwoStepColumn.two_step_reduction` gives the step counts, the complete quotient,
  the width bound with its equality case, and equality of the two signed
  difference sets. The cost formula holds for every positive modulus and integer weight.
- `TwoStepColumn.min_cost_le` gives the comparison of minima when the chosen
  shift minimizes the original cost.

## Verification

Use the repository pins in `lean/lean-toolchain` and `lean/lake-manifest.json`.
From `lean/`, build the module, run the [audit](../../lean/TwoStepColumnAudit.lean)
and replay the compiled proof with the pinned checker.

```sh
lake build Mathproofs.NumberTheory.TwoStepColumn
lake env lean -M 49152 TwoStepColumnAudit.lean
lake env leanchecker Mathproofs.NumberTheory.TwoStepColumn
```

The audit prints the exported signatures and theorem axioms. It checks all
declarations in the module against the allowlist of `propext`, `Classical.choice`
and `Quot.sound`. Six examples check the signed differences and costs for a
non-progression, its shorter progression and the smallest prime.

To reproduce the PDF, run `python paper.py` in this directory with ReportLab 4
and the Liberation fonts. Pass the font directory as an argument if needed.
