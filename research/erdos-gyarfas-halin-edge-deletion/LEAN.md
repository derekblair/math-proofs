# Lean proof: every edge deletion from a labelled plane-tree Halin graph leaves a 4- or 8-cycle

The standalone Halin input is a leaf-rooted, uniquely labelled ordered plane tree. Its graph adjacency is defined independently as the literal tree edges plus the cyclic ring of leaves. The theorem `HalinFringe.PlaneBridge.Halin.without_edge_short_cycle` applies to **every actual edge** in that graph. It produces a simple 4- or 8-cycle after the unordered edge is removed.

The proof types the open fringe graph, constructs its actual boundary paths, proves the slit and split cycle lemmas, and proves extraction from the Halin graph by re-rooting the labelled plane tree. Verified cyclic-list rotations preserve the leaf ring and literal tree-edge multiset; the embedding constructed by `Halin.without_edge_model` is injective on active labels, preserves adjacency, and avoids the erased edge. Neither slit/split extraction nor avoidance is assumed as an axiom.

Replay the six source chunks in order with `bash REPLAY-LEAN.sh`. Lean 4.34.1 accepted all six together on the recorded source hashes. The audited theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no Mathlib `SimpleGraph` or separate rotation-system interoperability theorem here, and this does not prove the full Erdős–Gyárfás conjecture.
