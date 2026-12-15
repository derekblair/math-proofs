# Buffered pruning: checked finite graph lemma

Lean 4.27.0; Mathlib commit a3a10db0e9d66acbebf76c5e6a135066525ac900. Use a built checkout at that commit. With the pinned Lean executable and GNU find on PATH, run:

    LEAN_BIN=/path/to/lean MATHLIB_ROOT=/path/to/mathlib4 sh replay.sh

The finite adjacency is any decidable symmetric relation and the ambient universe is an explicit finset; this instantiates ordinary simple graphs. Cuts enumerate actual ordered adjacent pairs from one selected side to the other (so each undirected crossing is counted once).

The main `BufferedPruning.find_core_half` starts from scaled half-set edge expansion of at least 4r/s, an original deletion Z with degree ≤D on Z, and smallness condition 6sD|Z|≤r|ambient|. No preselected pruning trace is assumed. It produces a peeled set P disjoint from Z, certifies r|P|≤sD|Z|, and proves the induced remainder satisfies scaled expansion at least r/s on its own half sets. The scale and rate are natural numbers with r>0; in the nonempty feasible setting the original expansion premise forces positive scale. The theorem also works for a finite ambient subset of an infinite universe. `trace_original_cut` and `peeled_mass` expose the reusable cut-charge and quantitative steps.

This is only the robust-core ingredient; it does not formalize the selection of short even cycles, the terminal and routing lemmas, or the full cycle-window theorem.
