# Sign-selected owner certificate (partial)

This is a conditional Lean proof, not a completed graph lower bound. A collision of equal full group endpoints transfers by reversal to a collision of selected words. Project to first-row keys only *after* selecting a full-endpoint collision. The kernel theorem `Haar319Matrix.no_cycle_through_44_of_selected_owner` requires the complete `selectedCheck` on the canonical 6,291,456-index range. It checks the owner value only for lexicographically nonnegative alternating charges; all zero-charge words are retained. A separate DP and literal replay count 3,182,493 selected indices; the count is not used by the theorem.

On Nibbles with Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52) and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, build the existing dependencies first. With the existing pinned olean roots in LEAN_PATH, including the output directory, run these in order from the certificate directory (no installs or cache updates):

```sh
for m in Haar319Reversal Haar319ReversalConcrete Haar319SelectedCheck Haar319SelectedBridge; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$OUT/$m.olean" "$m.lean" || exit
done
```

Strict author replay passed for all four modules. Printed audits use only propext, Classical.choice, and/or Quot.sound. Concrete group reversal and signed-coordinate recovery are kernel checked; the full selective owner payload, efficient shard runner and independent exact-source replay remain unverified. Nothing here requests a merge or changes the frozen #336 branch.

## Prefix-sharing filtered pilot

`Haar319SelectedTree` carries both signed charges in the existing prefix tree and only reads the owner table at selected leaves. `Haar319SelectedJoin` proves binary shard joins, conversion of all three roots to the selected certificate, and reuse of unfiltered `OwnerShard` proofs; prior unfiltered receipts do not need to be replayed. After the builds above and the existing owner modules/dispatcher/join modules described in the draft PR, append `Haar319SelectedTree`, `Haar319SelectedJoin`, and `Haar319SelectedTreePilot` in that order. Use the same strict command.

One sequential comparison on Nibbles: on indices 0–4095 the unfiltered prefix proof took 12.40 s (3,849,756 KiB reported by time), the filtered prefix proof took 6.25 s (2,849,552 KiB). Both were axiom-free. The filtered predicate retains 1,819 indices in this shard in the independent exact enumeration; the count is not used by the proof. This is one fixed shard, not an all-roots timing guarantee. The full proof and independent crossed exact-source replay remain open.

## Resumable filtered batches

With the exact map data and all named modules prebuilt as above, set `LEAN` to the pinned Lean binary and `FILTERDIR` to the directory containing the selected modules. Run from the certificate source directory:

```sh
bash run-selected-batch.sh "$MAPDIR" "$WORKDIR" "$JOINDIR" "$DIRECTDIR" ROOT DEPTH PREFIX
```

`WORKDIR` is an existing dedicated work directory; `ROOT` is 0, 1 or 2; `DEPTH` is 6 to 8; `PREFIX` is the integer of the fixed-width prefix. Leaf depth is always 9 (4,096 indexed words). Each call is bounded to at most eight leaves and two concurrent proof processes. The runner stamps replay inputs including the compiled maps, imports, scripts and Lean executable. It checks a receipt before reusing a leaf or join; finish all three root proofs before claiming the conditional graph result. Fresh and resume paths for root 0, depth 8, prefix 3 passed on Nibbles. No all-roots proof or merge is requested.

## Experimental suffix classification

Using Brian’s closed-form suffix extrema, `Haar319SuffixBounds` proves both pruning decisions agree with the selected checker, including for an actual length-22 prefix plus suffix. The scalar charge 12A+B retains zero. After the dependencies above, compile `Haar319SuffixBounds`, then `Haar319PrunedPilot` with the same strict pinned command. Both passed on Nibbles, with standard axioms only. On the first 4,096 indexed words, the selected traversal took 8.18 s and the suffix version 7.68 s on a retry after a syntax repair (about 2.84 million KiB for each). The improvement is small and slower than a previous selected-only 6.25 s run, so this is not evidence of a reliable speedup. No runner switch, full replay or new proof coverage. Existing receipts still apply.
