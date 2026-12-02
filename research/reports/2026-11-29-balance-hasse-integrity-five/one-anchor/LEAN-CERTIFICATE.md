# Lean verification boundary for the one-anchor order-five census

The checked theorem is a finite statement about all 799 concrete terminal records: on each assembled labeled cover graph, the Lean evaluator computes the exact listed total extension count and forward oriented count, separately computes the reverse oriented count, checks they partition the total, and verifies the two one-third inequalities. The catalogue size (49 types) and record count (799) are also checked.

Implementation:
- `VI5BalanceCounts.lean` reconstructs the full edge list from canonical type IDs, recomputes residual components for an added comparison including possible merging, and calculates the single-anchor block sizes.
- Its local counting algorithm is independent of the Python forward ideal recursion. It builds both a prefix DP on a component with anchor and a prefix DP with every local arc reversed. At each ideal mask \(I\) not containing the anchor but containing its predecessors, the total for this exact anchor prefix is the forward DP for \(I\) times the reversed DP for the complement of \(I\cup\{x\}\). A nonideal prefix contributes zero. It then performs the binomial interleaving of the two sides and sums.
- `VI5BalanceData.lean` is a compact list of catalogue types and witness records (type IDs, incomparable labels, expected total and forward count).
- `VI5BalanceCheck.lean` checks the two cardinalities, simple interval arithmetic over supplied row counts, a representative complete computation by kernel reduction, and all 799 complete computations by `native_decide`.

Run `bash vi5_lean_certificate_check.sh` alongside the three modules, or choose a binary with `LEAN_BIN=/path/to/lean`. The runner uses a disposable module-build directory. Regenerate witness data with `python vi5_lean_certificate_export.py [output-file]` alongside the two Python census modules. The regenerated data is byte-identical to the verified table.

This check does **not** formalize the relation of the DP to linear extensions, the rooted-isomorphism catalogue's exhaustiveness, the structural very-good reductions, or the mapping between the generated terminal set and all relevant posets. Those are the independent written argument and Python classifiers, not consequences merely of this Lean finite data theorem. The complete count computation uses the axiom introduced for the aggregate native-compiled check; it is not a pure-kernel evaluation.
