# Radius seven is excluded for the gain-(1,1,3) 238-vertex starter

In the seven-sheet weighted-K4 lift with lengths `(1,1,2,2,1,29)`
and gains `(1,1,3)`, no simple cubic completion avoiding C4, C8, C16
and C32 differs from any simple deck-invariant reference completion by
at most seven removed matching edges. Equivalently the symmetric
difference is at least sixteen matching edges. This is a fixed-starter
bound, not a proof of the Erdős–Gyárfás conjecture and not verified in Lean.

By the core-thirteen exclusion (see CORE-THIRTEEN.md), at least three
reference orbits must each lose an edge. A selected strict family needs
at least seven removals to hit all its cycles. At radius seven this places
all removals in its support; the intersection of the supports of any
active strict families must therefore contain at least three orbits.
In particular, a strict unary or strict binary support cannot be selected
at all. This is why strict primitives verified for radius six can be used
as outright exclusions in this radius-seven search.

A selected soft family needs at least four removals in its support.
Two disjoint active soft demands after intersection with the strict
anchor are impossible. For anchors of at most five orbits, the replayer
also checks for integer counts totaling seven with at least three
positive positions and all active soft sums at least four. The literal
edge constraints can only rule out more assignments, so no matching
assumptions about the replacement edges are needed.

The staged verifier checks 1,139 strict and 1,812 soft unary exclusions,
827,767 strict and 456,841 soft binary cases, and the 15,898 strict
higher literal supports in the supplied gzip. The independent Python
search exhausts 10,570 nodes using these inputs; no higher soft clauses
are needed. The higher certificates were discovered by incremental
anchored simple-cycle scanning, which separately exhausted 10,378 nodes.
The static replay does not trust or run the search that generated them.

Run `bash replay_radius_seven_g3.sh` in this directory, alongside the
published radius-six primitives `robust_unary.cpp`, `robust_binary.cpp`,
`independent_robust_binary.cpp`, `radius7_strict_binary.cpp`,
`independent_strict_binary.cpp`, `noninvariant_pool.py`, `shape_replay.py`,
`replay_radius_six.py` and `symmetry_cuts.hpp`. Run
`bash replay_core13.sh 3` for the separate core theorem used here.
