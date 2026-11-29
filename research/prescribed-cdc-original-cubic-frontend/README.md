# The original cubic cut input and prescribed cover lift in Lean

An explicit cubic graph represented as the disjoint union of its
spanning tree and degree-0/2 prescribed subgraph supplies the tree
cut threshold: a cut respecting marks crosses none of the removed
edges, and a circuit witness per mark gives a cycle on each side.
`CubicTreeDecomposition.lean` derives degree one/three in the
tree and applies the abstract solver hypothesis. Its output
conserves flow at the original trivalent tree vertices and has
balanced physical incidence loads on the leaves of each mark, as
proved separately in `PhysicalMarkFlux.lean`.

Separately, `GraphCoverLift.lean` converts an already extended
pair of even flow coordinates to five even subgraphs of the actual
graph that cover each edge twice, with the original prescribed
degree-0/2 subgraph as one layer. This implements the replacement
argument of Hoffmann-Ostenhof, Zhang and Zhang, *Cycle double
covers and non-separating cycles*, Theorem 3.1 (2019). Each
prescribed zero edge gets an even fundamental set from a closed
tree walk plus that edge, without using other prescribed edges.
`CircuitPrefix.lean` proves the scalar cyclic routing identity
for extending the incident loads along each circuit.

All of these implications use ordinary Lean. Remaining:
connect the cyclic prefix assignment to arbitrary original
circuit incidences, and discharge the semantic composition from
the packed finite certificate to the abstract solver. The
published cover implication does not assume or proclaim those
missing steps. Run `./replay.sh` in the same pinned Lean 4.27.0
and Mathlib environment as the finite-tree frontend.
