# Finite simple graph frontend in ordinary Lean

`SolverLift.lean` composes the reduction from a finite simple tree
whose degrees are 1 or 3, rooted at any degree-one vertex, to the
binary marked-tree solver used in the five-circuit argument. It
uses an ordinary Lean hypothesis for the abstract robust solver.
It does not assume a supplied binary expression or a graph proof
as part of the input.

The unique paths in the input tree orient the edges away from
the root. Every nonroot vertex has one parent and zero or two
children. Well-founded recursion constructs the binary expression.
Its physical leaf list contains every other degree-one vertex
exactly once. Each real cut of the expression lifts with the same
cost to the whole tree, and an ordinary Lean bijection checks that
the oriented sum counts each actual unordered edge exactly once.
The abstract solver on the resulting robust expression gives
nonzero symmetric edge colors on the original simple tree,
even-group conservation at each actual trivalent vertex, and a
zero grouped leaf load, including the root stem.

The composed theorem is `solver_lifts_to_finite_tree`. Its
axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`,
with no native-computation trust or admitted lemma. This reduces
physical finite trees under the undirected cut premise. The
packed-catalogue-to-abstract-solver composition and the further
translation from a cubic graph with prescribed circuits into that
premise and back to the cycle cover are still separate steps.

From this directory run `./replay.sh` in a Lean 4.27.0 environment
with Mathlib revision `a3a10db0e9d66acbebf76c5e6a135066525ac900`
and its dependencies on `LEAN_PATH`. Build
`Mathlib.Combinatorics.SimpleGraph.Acyclic` first if it is not
in the local Mathlib cache.
