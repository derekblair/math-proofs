# Scoped Lean verification

ComponentCaps.lean was checked on Lean 4.34.1 (Lean commit
5045d0056413266e57c625dcd7c365b10e377c52), via lean --stdin
from an independent review session. Its four checked theorems
certify superadditivity of the component index bounds through
index seven, complete enumeration of ordered positive
compositions, and the exceptional splits of indices 5, 6, 7
used in DEGREE10.md. The axiom output is included.

The graph-level sources of the component caps, the subsequent
graph deductions and finite C++ predicates, and the full
strong-clique theorem have not been checked in Lean.

GreedyDistinctNeighbors.lean was checked on the same pinned
Lean version via lean --stdin. It proves the generic greedy
choice theorem used by the cyclic subdivision replays:
given a list of duplicate-free candidate rows, with at least
i+1 entries in zero-indexed row i, choose one from each row
with no repeated choice. Its axiom log is included. This
abstract theorem does not verify that a graph's candidate
sets satisfy the tested lower bounds.

## Exclusive spokes and C8 construction

[ExclusiveSpokes.lean](ExclusiveSpokes.lean) isolates the strong-clique
bridge implication, constructs the simple eight-cycle from three
exclusive H-spokes on each side, and independently lifts cyclic
adjacency on eight distinct vertices to Mathlib's
`SimpleGraph.Walk.IsCycle` of length 8. The byte-identical source
was replayed by Lean 4.34.1 on the pinned Mathlib build; see
[axiom and version log](ExclusiveSpokes-axioms.log). It assumes the
distinct, exclusive spoke witnesses, and does not formalize how
the finite census or counting arguments produce those witnesses.
It does not establish the full strong-clique theorem.
