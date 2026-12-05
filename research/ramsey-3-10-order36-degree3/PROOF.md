# Low-degree exclusion for 36-vertex triangle-free graphs with 117 edges

Every triangle-free graph of order 36, 117 edges and independence
at most nine has minimum degree at least four. This does not rule
out the entire edge count or improve the published global bound
e(3,10,36)≥117. The separate order37/e128 statement below is analytic.

## The complete catalog reduction

Write G_v=G−N[v]. Its independence number is at most eight.
The input [Goedgebeur–Radziszowski paper](https://arxiv.org/abs/1210.5826),
Tables 4 and 14, determines exact minima e(3,9,j) for j≤35 and
counts exactly 39 isomorphism types at (j,e)=(32,104).
The data file is their
[House of Graphs 39-graph catalog](https://houseofgraphs.org/data/ramsey/minramsey/Ramseygraphs_3_9_32_e104.g6),
from the author's [meta-directory](https://houseofgraphs.org/meta-directory/minimal-ramsey). See Coolsaet, D'hondt and Goedgebeur, [House of Graphs 2.0](https://arxiv.org/abs/2210.17253).
Only the graph data, not their code, is used here. Completeness of
those 39 is a published premise. The replay independently checks
size, triangle-freeness, and independence number eight of every row.

A vertex v of degree 0 would leave an order35 (3,9) graph, impossible
with total only 117 edges since its lower bound is 140. Degrees 1 and
2 similarly leave type order34 or33, requiring 129 or 118 edges.
Thus all degrees are ≥3.

If W is a k-subset of N(v), it is independent and its open
neighborhoods share the vertex v. The joint antineighborhood of W
therefore has order at least n−1−sum_{w∈W}d(w). Its independence
number is at most 9−k, so
  sum_{w∈W} d(w) ≥ n−R(3,10−k).
For n=36 this gives pair degree sum at least 8 and triple sum at least
13, by the classical R(3,8)=28 and R(3,7)=23 values. For d(v)=3 the
neighbor degree sum is at most 117−104=13, from the order32 shadow.
Consequently it is exactly 13, and the neighbors' sorted degrees
are (4,4,5) or (3,5,5). This uses the pair bound and excludes every
other nondecreasing triple of integers ≥3 totaling 13.

Let A,B,C be the contact neighborhoods of those three neighbors
within the shadow G_v. In graph6 vertex labels they are represented
as bit masks. The possible sizes are (3,3,4) or (2,4,4).
Their union must have size at least 10; otherwise the antineighborhood
of the entire independent triple has size ≥23 and admits an independent
seven-set, giving a forbidden independent ten-set. Since their sizes
sum to ten, the masks are pairwise disjoint. Also G_v has exactly
117−13=104 edges, hence is one of the 39 catalog rows.

## Exact gluing and independent replay

The contacts A,B,C must be independent internally for triangle-freeness.
A possible independent ten-set avoiding v uses at least two of its
neighbors because the shadow has α=8. With exactly two anchors such
a set exists iff their union misses some independent 8-set of G_v.
With all three, it exists iff their union misses some independent 7-set.
A set containing v cannot be ten because it uses only the shadow and
α(G_v)=8. Thus the pairwise hitting and triple hitting tests are exact.

The first checker explicitly enumerates all independent contact masks
of the needed sizes, joins disjoint pairs, and scans triples.
The second uses recursive independent-transversal branching for
B from all independent 8-sets missed by A. For C it uses all
independent 8-sets missed by either A or B, together with all
independent 7-sets missed by their union. It exhausts each allowed
transversal by branching on the first candidate vertex in a
currently unhit constraint and discarding siblings' earlier bits.
Both agree on 624 first-pair survivors in each shape and no triple.
The conjunction of all three pair tests already fails in the literal
checker; it would check the triple test if a pair-consistent triple
were to occur. The two checkers use their own graph6 parsers and
different sibling branching rules.

## Additional analytic reductions

For n=37 and e≤128 the same published minima exclude degrees at
most 2. If a degree3 vertex existed, its neighbor degree sum would
be at most 128−118=10. The sum bound above with the whole triple
instead gives at least 37−R(3,7)=14, a contradiction. Thus δ≥4.
Two degree4 vertices have disjoint open neighborhoods: adjacent
ones cannot share any neighbor in a triangle-free graph, and
nonadjacent ones have at most zero common neighbors, since removing
both closed neighborhoods must leave at most 27 vertices (α≤7).
In particular n4≤9 and no vertex sees two degree4 vertices.

For n=36/e117 and n=37/e128, both now with δ≥4, sum the
nonnegative antineighborhood slacks
  slack(v)=e(G−N[v])−e(3,9,n−1−d(v)).
Their sum is ne(G)−Σ_v(d(v)²+e(3,9,n−1−d(v))). By Table 4,
the summand is ≥89+4d at n36, ≥98+4d at n37, for every d=4..9.
Hence total slack is at most 72 or 86, respectively, and some
shadow has at most two extra edges beyond its exact minimum.
At n36, if every shadow has at least two extra edges, equality
throughout ensues. The line is tight only at d6,7; the graph
therefore has 18 vertices of each degree. Each degree6 vertex
must see exactly two degree7 vertices, while each degree7 vertex
must see exactly two degree6 vertices, by its own slack equality.
The two induced graphs are 4-regular and 5-regular respectively,
and their bipartite interface is a disjoint union of even cycles.
This is a residual structure, not its exclusion.

Replay: download the linked catalog as `r39-32-e104.g6`, or pass its existing path as the only argument to `sh replay.sh`. The script pins its exact SHA-256 before use. The third-party catalog is not re-hosted. Verify original code and logs with `sha256sum -c SOURCE.sha256`.
This is exact finite computation plus written arguments, not Lean.
