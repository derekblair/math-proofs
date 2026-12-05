# Edge-preserving clique obstructions even on bipartite hosts

For every fixed r≥3 put

    L_r = r(r−1) − floor(r²/4) + (r/2 if r even, else 0).

This is even. For every fixed even L≥L_r, exact unweighted
simple non-induced length-L cycle counting on bipartite
graphs is r-clique-counting-hard by a constant-call reduction
preserving O(m) edges (and O(n+m) vertices). In particular,
bipartite C10 is already K4-counting-hard and bipartite C14
is K5-counting-hard. These are exact reductions, not asserted
numerical runtime lower bounds. They do not contradict the
separate subquadratic upper bound for bipartite C10.
The threshold here is minimal **within this clique-subdivision
route**; no absence of other reductions at shorter lengths
is claimed.

## Bipartite clique subdivision and Euler walk

Put the r original clique roles into a balanced bipartition.
Keep the crossing edges, and subdivide each same-side edge
once by a distinct node on the opposite side. Call the
resulting simple bipartite graph P_r. Its original vertices
have degree r−1 and its subdivision vertices degree two.
Its edge count is r(r−1)−floor(r²/4).
If r is odd the graph is already Eulerian. Its edge count
is even: writing r=2s+1 gives s(3s+1).
If r=2s, duplicate a perfect matching of the crossing
original clique edges. This adds s edges, fixes every
odd original degree, and yields length s(3s−1), also even.
The multigraph is connected and Eulerian. Its circuit
covers all edges of the original simple P_r. Add a
back-and-forth of length two as needed to reach any
even L≥L_r. Identifying equal visited roles of C_L
therefore yields simple quotient P_r when repeated
edges are suppressed.

For any bipartite subdivision of K_r, un-subdivided
original edges can only cross the induced bipartition
of the original roles, so their number is at most
floor(r²/4). Every other original edge must use at
least two subdivision-path edges. Its support hence
has at least r(r−1)−floor(r²/4) edges. If r is even,
the added multiset used in any Euler cover must
change parity at each of the r original vertices.
Every extra edge can touch at most two of those
vertices; at least r/2 additional edge instances
are required. This lower argument and the construction
show the threshold is exact for subdivisions.
For r=4 the graph P_r is K3,3 minus one edge, which
appears in the ten-cycle's bipartite spasm. For r=5
it is a balanced (2,3) partial subdivision of K5
with 14 edges.

## Clique counting transfer with only linear input growth

Let G be the original loop-free simple graph. Construct
a bipartite tagged host H(G) with one original-copy
class for each of the r original roles of P_r, containing
one copy of each vertex of G. For every direct role
edge between original roles i,j, connect the i-copy
of u and j-copy of v iff uv∈E(G). For every subdivided
role pair i,j, create a tag class of incidence vertices
indexed by the ordered edges (u,v) of G. The node for
(u,v) is connected only to the i-copy of u and j-copy
of v. Give these vertices the tag of their subdivision
role in P_r. The bipartition of P_r immediately lifts
to that of H(G). The number of vertices is O(n+m) and
of edges O(m) for fixed r.

By inclusion–exclusion over all tag classes, the count
of P_r-homomorphisms using every tag is a linear
combination of ordinary hom(P_r,H_S(G)), where H_S
deletes the unselected tags. Since there are exactly
|V(P_r)| tags, every such homomorphism uses each tag
once. The induced map on tag names is a bijective
endomorphism of P_r: supported tag adjacencies are
edges of P_r, and a vertex bijection injects its edge
set into itself. Therefore this endomorphism is an
automorphism. For each fixed automorphism, the r
original tagged host vertices project to an ordered
r-clique in G: every original pair must satisfy an
input edge, directly or through its uniquely determined
incidence node. Those gates also forbid repeated
original vertex labels, because G has no loops.
Conversely each such ordered clique yields precisely
one lift for that automorphism. The extracted total
is consequently

    |Aut(P_r)| · r! · #K_r(G).

No color labels are required from the eventual cycle
oracle; the deleted class sets are just induced
subgraphs of a bipartite host.

By the [Curticapean–Dell–Marx STOC 2017 complexity
monotonicity lemma](https://arxiv.org/abs/1705.01595),
a hom count with nonzero coefficient in the exact
unweighted #C_L expansion reduces to #C_L evaluations
on categorical products of its host with fixed small
graphs. The coefficient of P_r is nonzero: it appears
as the Euler-tour quotient above and every 
partition yielding it has exactly |V(P_r)| blocks,
so all such partition Möbius summands have the same
sign. The shared constant 2L converting injective
cycle maps to ordinary cycle count is immaterial.
Categorical product with a bipartite graph is
bipartite, even if the fixed gadget itself is not:
use only the first factor's bipartition. Each edge
blows up by at most twice the number of gadget edges.
Thus the entire composition uses only constant many
bipartite unweighted C_L queries with O(m) edges.

The threshold is genuinely about exact scalar counting.
It gives no lower bound for cycle detection or
output-sensitive listing, and no flavor of any clique
hypothesis is needed to state it. For current context
on distinct clique hypotheses, see the large-k exact
weighted algorithm [arXiv:2611.09764](https://arxiv.org/abs/2611.09764).
