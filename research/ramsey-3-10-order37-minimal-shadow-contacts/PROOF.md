# A local minimum-shadow obstruction at order 37 and 128 edges

Suppose G is triangle-free, has 37 vertices and 128 edges, and has
independence number at most nine. Let v have degree four, with
32-vertex antineighborhood H=G−N[v] of exactly 104 edges.
Then at least sixteen distinct vertices of H have a neighbor in
N(v). The four contacts have twenty incidences in total, so their
total overlap deficit (sum of sizes minus union size) is at most four.
This does not exclude all such G, even when H has the minimum edge
count. It is a scoped exclusion of the tight contact-union branch.

N(v) is independent because G is triangle-free. Let U be the union
of its four contact subsets in H. If |U|≤14, the graph H−U has
order at least 18 and has an independent six-set by R(3,6)=18.
Adding N(v) gives an independent ten-set. If |U|=15, H−U instead
has 17 vertices and α≤5, so it is an induced copy of one of the
seven (3,6;17) graphs in the complete published catalog. The two
exact enumerators included here show no such induced copy
inside any of the 39 possible H shadows, ruling out |U|=15 too.
Finally the neighbor-degree sum at v is exactly e(G)−e(H)=24,
since the neighbors of v have no edges to one another. Subtract
four spokes to obtain total contacts twenty.

Data premises:
- Goedgebeur–Radziszowski, [Tables 4 and 14](https://arxiv.org/abs/1210.5826),
  e(3,9,32)=104 and 39 graphs at equality; the Table 14 catalog is
  [available from their House of Graphs directory](https://houseofgraphs.org/data/ramsey/minramsey/Ramseygraphs_3_9_32_e104.g6).
- The [McKay catalog of all seven Ramsey(3,6;17) graphs](https://users.cecs.anu.edu.au/~bdm/data/r36_17.g6),
  linked from his [data directory](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html).
  Its completeness and R(3,6)=18 are cited premises.
- This packet uses only the graph6 data, not either author's code.
  The externally fetched graph6 inputs' SHA-256 digests are pinned in the replay script. They are not re-hosted here.

The primary induced-embedding test maintains live target-vertex
domains and branches dynamically on the minimum domain. Every
new mapping updates all domains with both adjacency and
nonadjacency requirements and the injection restriction. This
covers all isomorphisms since any qualifying image mapping
is a branch and never violates a filter. The second verifier
uses a predetermined graph traversal order, tests every already
embedded pair directly and adds only the necessary common-neighbor
capacity filter. It too searches every remaining valid injection.
Both return zero across all 273 catalog pairs. Node counts differ
(922,300 and 575,737), as do the parser routines.

Verify this packet with `sha256sum -c SOURCE.sha256`. Download the two linked catalogs as `r39-32-e104.g6` and `r36-17.g6`, or give their paths in that order to `sh replay.sh`. The proof
is written plus independent finite catalog computations, not Lean.

Positive sharpness control for the catalog-only test: row 1 of the
32-vertex catalog has an induced 16-vertex subgraph on literal mask
312538099 with 34 edges and independence exactly five, independently
verified by positive16.py. Thus absence of residual α≤5 alone cannot
raise the contact-union lower bound from sixteen to seventeen. This
positive control is not a valid four-contact extension.
