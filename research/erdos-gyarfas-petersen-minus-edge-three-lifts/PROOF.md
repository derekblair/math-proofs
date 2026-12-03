# Three cyclic lifts of the Petersen graph minus an edge

**Theorem (exact computer-assisted).** Every tower of three cyclic three-covers of the graph obtained by deleting one edge from the Petersen graph has a simple cycle of power-of-two length, even if some local lifts are disconnected. Consequently, if a graph contains a Petersen-minus-edge subgraph, every three successive cyclic three-covers of the graph contain a dyadic cycle. The edge removal here is the edge between vertices 7 and 9 in the gauge of the first-stage Petersen list. The Petersen graph is edge-transitive, or this equivalence can be checked directly by base automorphisms.

The motif has a fixed eight-vertex, twelve-edge compact model of rank five, with two length-two paths in its ordinary ten-vertex realization. Its exact embedding into the Petersen graph and the single missing edge are checked before any voltage calculation.

## Exact coverage

Normalize along a spanning tree. The local first voltage has five free coordinates. A zero first voltage yields three separate isomorphic copies; the base compact model has an exact two-lift replay with 28 residual concrete cycles. All 121 nonzero first voltages up to global sign are handled as follows:

- In 90 first lifts, a literal scale-four doubled square is checked. The [scale-independent two-lift theorem](../erdos-gyarfas-petersen-degree27-doubled-square/PROOF.md) applies.
- In five more, a literal subdivision of a previously checked [rank-four weighted core](../erdos-gyarfas-petersen-degree81-rank4-holdouts/PROOF.md) is found, with all its actual edges and distinct vertex images checked.
- In the final 26, seven reconstructed 30-vertex graphs are given checked compact weighted paths. Nineteen explicit graph permutations match the remaining first graphs to verified types. Each of the seven path systems is checked as a literal subdivision, and its weighted graph (including edge multiplicities) is checked against a certified template.

There are four weighted rank-four templates. As in the earlier rank-four replay, the checker unions exact masks for every simple dyadic compact circuit with zero next voltage, and checks the literal ordered edge lists of all remaining lift witnesses. There are 25,457 explicit residual witnesses among these templates. A simple compact circuit expands to a simple cycle because the substituted paths are internally disjoint; lifting the subdivided graph gives the same graph as lifting the compact weighted core and replacing each weighted edge by the lifted path. This applies to any extension of the ambient graph, not just to induced subgraphs.

Run `python verify.py` for the exact standalone replay. It does not require a graph search oracle. This is not a Lean verification and makes no claim about a fourth additional cyclic three-lift of the motif.
