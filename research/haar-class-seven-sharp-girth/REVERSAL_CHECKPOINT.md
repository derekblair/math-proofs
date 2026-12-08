# Sign-selected owner certificate (partial)

This is a conditional Lean proof, not a completed graph lower bound. A collision of equal full group endpoints transfers by reversal to a collision of selected words. Project to first-row keys only *after* selecting a full-endpoint collision. The kernel theorem `Haar319Matrix.no_cycle_through_44_of_selected_owner` requires the complete `selectedCheck` on the canonical 6,291,456-index range. It checks the owner value only for lexicographically nonnegative alternating charges; all zero-charge words are retained. A separate DP and literal replay count 3,182,493 selected indices; the count is not used by the theorem.

On Nibbles with Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52) and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, build the existing dependencies first. With the existing pinned olean roots in LEAN_PATH, including the output directory, run these in order from the certificate directory (no installs or cache updates):

```sh
for m in Haar319Reversal Haar319ReversalConcrete Haar319SelectedCheck Haar319SelectedBridge; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$OUT/$m.olean" "$m.lean" || exit
done
```

Strict author replay passed for all four modules. Printed audits use only propext, Classical.choice, and/or Quot.sound. Concrete group reversal and signed-coordinate recovery are kernel checked; the full selective owner payload, efficient shard runner and independent exact-source replay remain unverified. Nothing here requests a merge or changes the frozen #336 branch.
