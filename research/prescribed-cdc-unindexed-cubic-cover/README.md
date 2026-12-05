# Ordinary Lean graph theorem with unindexed prescribed circuits

The earlier graph bridge took explicit cyclic charts as input.
`unindexed_cubic_to_prescribed_five` now constructs those
charts from the original `SimpleGraph.Walk.IsCycle` witnesses.
Each associated list of marked leaves is exactly the cycle
support, and the prescribed subgraph has exactly the union of
the circuit edges. Lean checks that the original walk lists
supply precisely the unordered edges from successive cyclic
positions, with no duplicate. The actual incident edge chart,
routing, five-cover, and inclusion of the prescribed subgraph
follow through the prior theorem. No external graph theorem is
an axiom of this implication.

The result still takes the abstract marked-tree flow solver as
a hypothesis. The native finite computations have been replayed
separately; formally composing their packed representation and
closure certificate with that solver remains outstanding.
Use `./replay.sh` with the pinned Lean 4.27.0 and Mathlib.
