# From the exact fiber counter to Hamilton traversals

`HamiltonFiberPublishedBridge.fibreCount_red_equiv` identifies the **actual published** `AllOddFibres.fibreCount` at a red edge with the cardinality of its Hamilton traversals rooted at the fixed directed edge. The declarative set requires a permutation of the full vertex range, adjacency along the sequence, and closure back to its first vertex. An abstract sequence can neither be omitted nor be counted twice. The neighbor list, initial remaining mask, mask subtraction at every step, and full length all agree with the published evaluator.

The proof factors through `HamiltonFiberListSpec` (permutations, adjacency, uniqueness and count-only list DFS), `HamiltonFiberMaskSpec` (exact positional masks and subtraction), and `HamiltonFiberPublishedBridge` (literal linkage to the evaluator and its graph edge list). Run `lake env bash <this-directory>/verify-lean.sh` from the Mathlib checkout. The proof uses only the standard Lean axioms and the finite seed tables use kernel evaluation.

An undirected simple Hamilton cycle through a specified edge has one orientation starting with that directed edge; that final identification is a written argument. This bridge does not formalize the order-17 census completeness, the infinite splice construction, or Sheehan's conjecture itself.
