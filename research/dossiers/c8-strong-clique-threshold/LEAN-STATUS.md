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
