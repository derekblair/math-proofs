# Cycle lifts in partial triangle truncations

The Lean 4 theorem TriangleLift.graph_lift_interval starts with any undirected SimpleGraph G, an injective cyclic indexing of a simple core cycle of length d≥3, a marking M and a port assignment into Fin 3. Marked incident neighbors have distinct ports; unmarked incident ports are zero. If there are m marked vertices on the core cycle, the theorem supplies a simple cycle in the expanded SimpleGraph of exact length d+m+k for each 0≤k≤m. CycleWord is a list of distinct vertices, length at least three, with all consecutive graph edges and the closing edge. Unused port vertices at unmarked fibers are isolated, so they do not affect cycles. The precise adjacency is TruncArc.

The core theorem lives in TriangleLift.lean (for already labeled input ports); the indexed and SimpleGraph bridges live separately in TriangleLiftGraph.lean. The proofs cover lift existence, not the converse contraction, topological reductions, or the entire Erdős–Gyárfás problem. There are no finite solver or data assumptions.

Replay with Lean 4.34.1 and cached Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Add this directory and dependency lib/lean directories to LEAN_PATH, then run:
    lean -o TriangleLift.olean TriangleLift.lean
    lean -o TriangleLiftGraph.olean TriangleLiftGraph.lean
    lean Audit.lean
Fresh replay results are in COLD.log; no warnings, no sorryAx, only propext, Classical.choice, Quot.sound.
