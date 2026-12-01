# Two satellites in every host of order 2n−5

Lean constructs an injective arc-preserving map of a hub with d ≥ 3 incoming leaves, r=k+2 ≥ 2 outgoing children, and two extra leaves x,z entering either the same or two distinct outgoing children. The host is any finite loopless tournament of order at least 2n−5. The source has n=d+r+3 vertices. This is not an arbitrary-tail or broader Sumner theorem, and no literature priority is claimed.

Split the host into L (indegree ≥d) and H (indegree <d). The tournament score sum gives |H|≤2d−1, so |L|≥2r. If an L pivot has ≥r+2 L successors, use four of them for two edges or an inward 2-star with another child. Otherwise |L|≤2r+3. If |H|=2d−1 every H vertex points to every L vertex, and H supplies the two satellites and d leaves. If |H|=2d−2 then |L|=2r+3 and all L vertices have r+1 internal predecessors and r+1 successors. The H internal indegree sum bounds the number of wrong-way arcs from each L vertex into H by d−1, so each chosen child has ≥d−1 H predecessors for allocating both satellites, and the pivot combines ≥d−1 H predecessors with its r+1 L predecessors for at least d+2 total before reserving satellites.

Replay against Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Put this directory and dependency lib/lean directories in LEAN_PATH:

    lean -o MixedStar.olean MixedStar.lean
    lean -o OneSatellite.olean OneSatellite.lean
    lean -o TwoSatellites.olean TwoSatellites.lean
    lean Audit.lean

Fresh compile and independent import succeeded; see COLD.log. Audited standard axioms only, no sorryAx.
