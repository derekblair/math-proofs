# Two-face boundary gluing

Fully formalized for a SimpleGraph. A simple path is a duplicate-free list consisting of its first endpoint, interior list and final endpoint. For three such paths P,Q,R with the same endpoints and mutually disjoint interiors, the two input boundaries P then reverse Q/P then reverse R and the outer boundary Q then reverse R are simple cycles (exclude pairs of empty interiors). Boundary length is the two face lengths minus twice the shared path edge count. Exact mark arithmetic subtracts twice the number of interior marks on the shared path and one copy of each marked endpoint.

This does not prove an embedding or face system decomposes into those paths, nor an independently represented edge symmetric-difference identity. It constructs the actual outer cycle from the specified complementary paths.

Replay on Lean 4.34.1 / Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612: with package caches and this folder on LEAN_PATH, compile TriangleLift, TriangleLiftGraph, FaceGluing in order as lean -o MODULE.olean MODULE.lean, then lean Audit.lean. COLD.log records fresh compiles plus import and the three standard axioms. No sorryAx.

