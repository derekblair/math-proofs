# Five abstract facial rings certify a Mathlib cycle

Replay `lake env lean /path/to/OppositeHexFacialRings.lean` in a checkout of Mathlib commit `a3a10db0e9d66acbebf76c5e6a135066525ac900` with Lean 4.27.0.

`ChartGates.five_facial_rings_to_cycle` produces an actual `SimpleGraph.Walk.IsCycle` of length 4, 8, or 16. Its premises are:
1. An injectively labeled initial numeric three-face arrangement (13 labels), and two further face rings sharing the specified opposite-flank sides.
2. Actual host `FacialRules`: six distinct vertices per ring, proper pairwise vertex/edge intersection, no repeated unordered wedge, at most two occurrences per unordered edge, and actual host adjacency along every face. Host equality is lawful.
3. Ambient graph degree at most three, expressed by the length bound on nodup lists of neighbors.

There is no assumed numeric gate, numeric fresh-label data, no extra four-tuple injection assumption, and no separate no-forbidden-interior input. The proof derives the latter conditions from ring Nodup and proper incidence, normalizes the two new face rings successively, reflects all five Boolean checker clauses from the host rules, and transports the resulting chart witness into Mathlib.

All new normalization, gate reflection and graph-lift code uses ordinary Lean. The endpoint connects to the existing atlas census and therefore inherits `Lean.ofReduceBool` and `Lean.trustCompiler`; no `sorryAx` is used. The finite abstract chart and degree assumptions are not derived from an arbitrary topological embedding inside Lean. The initial arrangement and interpretation of `FacialRules` in a surface embedding are still the written topology bridge, and no full global theorem is claimed here.
