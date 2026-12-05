# Additional exact tests and cut-profile bounds

These are reproducible supporting results for the
[four-circuit theorem](../prescribed-cdc-four-bridgeless/README.md).
They do not settle five prescribed circuits.

- [Larger exact catalogue searches](census-extension/README.md):
  all 1,764,950 listed order-32 min-girth-four/cyclic-four inputs,
  all order-30 unicyclic-complement inputs, and selected harder
  44-, 50-, and 52-vertex examples. The bounded order-32 dataset has no
  four-component tree complements. The selected larger examples do
  have four- or five-component inputs to test, and all those tested
  admit the quotient 4-flow. Source data for the complete catalogue
  are pinned rather than re-distributed.
- [Local 4-/5-cut profiles](four-five-cut/README.md):
  independent two-mark forest counts and literal physical controls.
  The resulting positive four-circuit subclass is subsumed by the full
  theorem. The local boundary-relation sizes and controls can still
  be reused for other gluing problems.

All of these computations were replayed from their exact named inputs.
They are finite source controls, not an assertion of asymptotic
nonexistence or an end-to-end Lean formalization.
