# Lean proof for the two recursive Halin removal models

The standalone `HalinOpenFringe.lean` module defines adjacency in an ordered finite rooted tree fringe. Addresses are vertex labels; graph edges join each root to its child roots and consecutive leaf endpoints across child seams. The recursive tree type permits any arity at least two at internal vertices.

- `adjacent_child_cycle` joins two simple boundary paths in adjacent child graphs into a simple cycle of length equal to the path-length sum plus three.
- `openFringe_classify` proves that an open fringe with no 4- or 8-cycle is a leaf, a cherry, or a double cherry.
- The appended `HalinRemovedEdge.lean.inc` supplies explicit terminal paths and constructs the graph after a slit in the outer cycle and after a split at a deleted tree edge. `removed_edge_model_short_cycle` proves a simple 4- or 8-cycle in either model, including singleton sides.
- `removed_edge_model_embeds_short_cycle` transports the cycle into any host adjacency graph, assuming the label map preserves adjacency and is injective on active vertices.

Replay on Lean 4.34.1 with `bash REPLAY-LEAN.sh`. Lean accepted these exact sources together. The listed key theorems report only `propext`, `Classical.choice`, and `Quot.sound` as axioms. This is a graph theorem for both explicit removal constructors. The remaining abstract step is to construct such a model or embedding from a standalone rotation-system or planar Halin definition; the separate analytic proof supplies that extraction. This is not a Lean proof of the full Erdős–Gyárfás conjecture.
