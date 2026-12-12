# One-satellite mixed star in a tournament

For every finite tournament at order at least 2n−4, Lean constructs an injective arc-preserving image of the n-vertex tree with d ≥ 1 incoming leaves at p, r = k+1 ≥ 1 outgoing children at p, and one additional vertex x pointing into one designated outgoing child q. No inequality between d and r is needed. The source adjacency is exactly `HubEmbedding.SatelliteArc`; no attached tails or other trees are covered.

Let L be the host vertices of indegree at least d and H its complement. Tournament average bounds give |H| ≤ 2d−1, hence |L| ≥ 2r+1. If p∈L has at least r+1 successors in L, use a directed pair among them for x→q, with the other required children in its successors and all incoming leaves in its predecessors. Otherwise internal outdegree in L is at most r. Counting forces |L|=2r+1, |H|=2d−1, and equality of every internal score on both sides. The indegree cutoff and saturation imply every H→L cross arc. In this case x comes from H and q is an L-successor of p. For d≥2, H minus x supplies the leaves. For d=1, choose p to have a predecessor in L, and use that predecessor as the sole incoming leaf instead.

## Replay

Use Lean 4.34.1 and cached Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Add this directory and the Mathlib package build lib/lean directories to LEAN_PATH before running:

    lean -o MixedStar.olean MixedStar.lean
    lean -o OneSatellite.olean OneSatellite.lean
    lean Audit.lean

The actual fresh temporary compile and independent import audit succeeded in a separate Linux build environment; see COLD.log. Standard axioms only, no sorryAx. MixedStar is the dependency already checked separately. No literature priority or general Sumner claim.


Alternatively run `sh replay.sh` with the same LEAN_PATH available.
It compiles both modules in a temporary directory and separately imports
the resulting object in the audit invocation. The bundled MixedStar
dependency differs from the earlier source only by a final blank line,
and is the exact byte version used in the cold replay.
