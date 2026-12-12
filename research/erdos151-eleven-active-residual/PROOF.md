# A 33-residual with eleven active vertices suffices

This strengthens the [twelve-active variant](../erdos151-tight-residual-counts/PROOF.md)
by one vertex using an exact small census. The assumptions are the same:
G is K4-free, Δ(G)≤12, and F is the ambient core for the active counts.
Take an induced 33-vertex Q containing at least eleven active vertices.
The noncolorable branch is covered by the analytic argument in the
linked proof and does not depend on this count. Suppose Q is colorable
and has no ambient-free nine-set. Its maximum degree is at most eight,
and its two ambient-lone-augmented triangle-free colors each contain
at least 118 edges by [Goedgebeur–Radziszowski](https://arxiv.org/html/1210.5826),
Table 4.

Mark eleven active vertices, relaxing the other degree allowances.
If m is the ambient lone edge count, then 104≤m≤110: the lower bound
is from e(Q)+m≥236 and e(Q)≤132; the upper bound is half of
11·4+22·8. The total degree deficit from these lone caps is
δ=2(110−m). Let T be the subgraph of edges in a triangle of Q.
At a marked vertex its T degree is at most 4 plus its own deficit;
at any other it is at most its deficit. As before, Mantel on links
then gives at most floor((44+3δ)/3) triangles.

- If m=104, e(Q)=132 and there are 28 nonlone edges but at most 26
  triangles. At least one is flippable in any good coloring.
  Both augmented counts had to equal118, a contradiction.
- If m=105, e(Q) is 131 or 132 and at most 24 triangles occur.
  At 131 the two augmented counts are both118 and one flippable
  edge suffices. At 132 choose a coloring minimizing blue nonlone
  edges. At least 27−24=3 flippable edges are red and their
  co-triangular conflict graph is triangle-free, so two can flip
  independently. This exceeds the allowed count width one.
- If 106≤m≤110, then δ≤8. We prove T has a proper vertex 4-coloring.
  Otherwise choose a minimal non-4-colorable subgraph K, which has
  minimum degree four, is biconnected, and has at least eleven
  vertices by [Jensen–Royle](https://doi.org/10.1002/jgt.3190190111)
  and Nenov. Every unmarked vertex of K costs at least four of
  the deficit units, so |K|≤13. If it has thirteen vertices, it
  uses all eleven marked vertices and two unmarked vertices, which
  consumes all eight units. Every degree is exactly four, so it is
  4-colorable by Brooks (it is K4-free). If |K| is eleven or
  twelve, then 2e(K)≤4·11+8=52 and Δ(K)≤8. Exhausting precisely
  these possible biconnected graphs gives no K4-free one which
  fails 4-colorability, as documented below.
  
  From a 4-coloring use one smallest matching group of color-pair
  edges for one red/blue edge color, and all other Q edges for the
  other. Each triangle has one edge in each of the three matching
  groups, so neither color has a triangle. Its smaller augmented
  edge count is at most m+floor((132−m)/3)≤117 even at m=110,
  contradicting 118.

Thus every such Q contains an ambient-free nine-set. The earlier
four-anchor mixed-codegree star gives a deletion set of at most31
from order64. If the core has at least42 active vertices, select
33 residual vertices including eleven active, find nine, and glue
the four anchors. A hypothetical remaining core now has support
between 21 and 41, inclusive, and still uses all of codegrees 2,3,4.
This does not resolve the remaining range or the full conjecture.

## Exact small census

Nauty 2.7 geng with -C -d4 -D8 generates each unlabelled biconnected
graph in the input class once. The three runs are n=11 with 22–24
edges, n=11 with 25–26, and n=12 with 24–26. The complete logs sum
to 5,112,557 graphs. Two standalone C++20 checkers independently
discard K4 and certify 4-colorability. One is vertex coloring with
a symmetry-reduced saturation search; the other explicitly chooses
independent color classes and certifies the last two by bipartite
search. Each checker returns no non-four-colorable K4-free graph.

Replay with `bash replay.sh /path/to/geng`. This is exact finite
checking plus a written reduction, not an end-to-end Lean proof.
