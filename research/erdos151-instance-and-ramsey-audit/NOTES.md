# Erdős #151: instance bounds and a local Ramsey extension obstruction

**Scope.** This packet gives instance bounds and exact negative local
search for an independently specified Ramsey witness. It is not a new
positive finite-order result for the clique-transversal conjecture.
[Prior PR #132](https://github.com/derekblair/math-proofs/pull/132)
already treats the K4-free H(n)=12 threshold under the published
R(3,10)≤41 input. [PR #179](https://github.com/derekblair/math-proofs/pull/179)
pursues the stronger next threshold. The order-53 anchor discussions here
are alternative sufficient tests, not a claim that #132 left order 53 open.
No priority, end-to-end Lean, new Ramsey numeric bound, or full conjecture
claim follows.

Let G be finite and K4-free, F its graph of edges lying in no ambient
triangle, and T its unordered triples inducing triangles. Write beta for
the maximum cardinality of a subset containing no inclusion-maximal clique
of size at least two. Such a subset is precisely an F-independent and
triangle-free induced vertex set.

For any triangle abc in G, the three closed F-neighborhoods of a,b,c are
pairwise disjoint. They share no endpoint because the three edges of the
triangle are not in F, and if a fourth vertex were joined to two endpoints
in F, those two edges would themselves lie in an ambient triangle.

Give each vertex an independent uniform continuous priority. Take each vertex
which has the least priority in its closed F-neighborhood, and independently
retain it with probability p(v)(d_F(v)+1), for 0≤p(v)≤1/(d_F(v)+1). The
selected set is F-independent and has marginal p(v). Selection on the three
vertices of any one triangle is mutually independent, by disjointness of the
priority variables and of the thinning variables. Removing one vertex for
each surviving triangle (or fewer if some are already destroyed) proves
beta(G) ≥ sum_v p(v) − sum_{abc∈T}p(a)p(b)p(c).
Taking p(v) at 0 or its upper cap suffices for optimization, since the
objective is affine in each variable separately. This is an instance
bound, not a new worst-case order bound or priority claim.

There is also a deterministic triangle-free representative graph if all
ambient triangles can be edge-hit by a triangle-free spanning subgraph
containing F. Indeed, every independent set for that representative is
feasible. In a residual induced on a vertex set R, if there is no such
representative, its triangles arrow under red/blue edge coloring: otherwise
take all red edges together with the lone edges (no triangle can use
those). An edge-minimal arrowing subgraph has minimum degree at least 8
([Bikov, Theorem 8.2](https://arxiv.org/abs/1604.03716)), and any of its vertex neighborhoods is feasible in the
ambient graph. Thus the residual is guaranteed a feasible set of size
min(8,H(|R|)).

## Optional alternative anchor conditions at n=53

Take a center b and an independent subset J of its neighbors with every
b–J edge contained in an ambient triangle. Choose L⊆J, |L|=t. For every
x∈L fix an independent E_x⊆N_G(x)\N_G[b] such that every x–E_x edge is
contained in an ambient triangle. Put anchors A={b}∪L. Discard N_G(b)\J
and all N_G(x)\(N_G[b]∪E_x) for x∈L. No anchor is discarded because
J is independent. Any feasible set in the remaining nonanchor residual can
be augmented by A: all retained neighbors of b are in independent J; the
retained neighbors of x are in the independent {b}∪E_x; no forbidden edge
touches an anchor. If all preserved edges come from Palomar's edge-Folkman
core, the ambient edge condition is automatic. To prove β≥12, suffice
the following (total D includes anchors and discards):
  t=3: D≤25, leaving 28, using R(3,8)≤28.
  t=4: D≤30, leaving 23, using R(3,7)=23.
Actual union size matters, not only summed individual blocked counts.
When a t=3 star has upper budget 26, the latter criterion follows from
adding a compatible fourth leaf to J at extra outside blocked cost ≤4
(or adding an already present J-vertex at outside blocked cost ≤3).

These are sufficient conditions, not a complete proof for order 53.
The local-minimum bound does not replace the sharp Ramsey comparison.
Known global clique-chromatic literature already supplies the right order:
https://arxiv.org/abs/2006.11353 .
The source graph was checked as data only:
[Palomar h3Rows52 at immutable source](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239/Proofs/RamseyBound52.lean),
Git blob eb681c67937bd99676c02d851e5c1b1a2a8036b6.

Weighted priorities also work: take independent exponential clocks with
rates lambda_v>0, which replace each cap by
lambda_v / sum_{u in N_F[v]} lambda_u. Finding one first-arrival time in
each closed neighborhood still needs the same variables, so the proof
uses exactly the previous independence rather than any covariance claim.

Another bound uses a fixed q-coloring of F, where q≥1. Independently
permute that coloring's palette inside each connected component of F
and keep one common named color. A triangle meeting j components has
retention probability 0 if a component supplies differently colored
triangle vertices, and exactly q^(-j) otherwise. The retained set is
F-independent and each vertex has probability 1/q, hence deletion gives
beta(G) ≥ n/q − sum_{color-compatible triangles} q^(-j).
No high-order independence among triangles is needed for either bound.

## An exact local Ramsey search

The rows in rows.txt are solely graph data extracted from the constant
h3Rows52 in Palomar Proofs/RamseyBound52.lean; all search code here was
authored independently. The strategy is to seek a triangle-free order-53
graph with independence number at most 11, which would resolve the
R(3,12) lower-bound bottleneck rather than prove the remaining k=12 case
by its anchors.

For a fixed deleted subset Z, it suffices to consider new-vertex
neighborhoods N⊂V\Z that are independent and intersect every remaining
independent 11-set. The transversal enumerator chooses a currently
unhit 11-set with minimum candidate intersection, then branches on the
least chosen element of that intersection (deleting earlier choices).
After all 11-sets are hit, it enumerates every additional independent
extension in the still-allowed pool. No maximality assumption is used.
For each unordered tuple of candidate neighborhoods (repeats allowed),
enumerate all possible triangle-free graphs on the new vertices.
An inserted edge is allowed only when its endpoint neighborhoods are
disjoint. For each nonempty independent subset I of new vertices, its
neighborhood union must hit every old independent (12−|I|)-set. These
are necessary and sufficient: every prohibited triangle either lies
in the old graph or contains one, two, or three new vertices, and any
independent 12-set splits similarly by its exact set of new vertices.

Results for this one specific 52-vertex graph:
- Counts of old independent sets of sizes 9,10,11,12:
  368199,103478,11303,0.
- No one-vertex extension (extension.py).
- No delete-one/add-two extension (switch.py).
- No delete-two/add-three extension (replace.cpp), 4231 available
  neighborhoods summed over all deletion choices; 2621 tuples survived
  a first pair incompatibility filter. This is an exact small
  replacement obstruction, not a universal obstruction.
- No delete-three/add-four extension (replace3.cpp), 158282 available
  neighborhoods summed over all deletion choices; 66990 quadruples
  survived the initial pair incompatibility filters. There are 691176
  independent old 8-sets. The original 52-vertex witness is therefore
  not sufficient to improve the Ramsey lower bound through any of these
  replacement radii. Other seed graphs or larger modifications remain
  open.

Standalone local-minimum check control.cpp exhausts all 27,626 labelled
K4-free graphs on six vertices, all 720 priority orders per graph, and all
64 candidate sets. It verifies the exact triangle factorization at all
49,360 triangle occurrences and the resulting exact bound, tight on 256
graphs at unthinned uniform rates.

## Tighter necessary condition on a 27-vertex anchor residual

Let R be the 27 vertices left by a four-anchor certificate with total
budget 26, at order 53. Let L be the edges of G[R] in no triangle of
G[R] (this can include more than the ambient lone edges). Suppose G[R]
has a two-coloring of edges with no monochromatic triangle. Keep
each color in turn, and add L to both color graphs, producing F_1,
F_2. They are triangle-free since no triangle can use an edge of L,
and each is a triangle hitter containing the ambient lone edges.
Consequently, if beta(G)<12 then alpha(F_i)≤7. Each F_i has at least 85
edges, by the exact lower endpoint of Table 3 of the published
Brinkmann–Goedgebeur census:
https://backoffice.biblio.ugent.be/download/3131479/4134094#page=17 .
Each F_i has minimum degree at least four: deleting the closed
neighborhood of a vertex of degree at most three would retain at
least 23 vertices, where R(3,7)=23 gives seven independent vertices,
to which the deleted center can be added. Therefore
  |E(G[R])|+|L|≥170 and d_{G[R]}(v)+d_L(v)≥8 for every v.
In particular if the ambient maximum degree is at most eleven, at least
22 residual lone edges are necessary. If the residual instead arrows, the neighborhood of any vertex of
its minimal arrowing core contains at least eight feasible vertices,
because all internal ambient edges lie in a triangle with the center.
That already extends the four anchors. Thus failure of either
inequality for one valid residual closes that particular anchor
instance without assuming a nonarrowing residual in advance.

A stronger edge-count test can use the triangle hypergraph on nonlone
edges: flip the two colors independently in each connected component of
this hypergraph, keeping the smaller class in each component. This
remains a triangle hitter and gives an eight-set whenever
|L|+sum_C min(|red(C)|,|blue(C)|)≤84. No assumption that components of
this hypergraph are vertex-disjoint in G[R] is necessary.

## Alternative order-52 seed family

The BFS explore.cpp explores every labelled Ramsey witness reachable from
the supplied order-52 graph by rewiring one vertex at a time, preserving
triangle-freeness and the property that alpha≤11 at every step. It starts
from a valid witness. Each rewiring enumerates every eligible replacement
neighborhood with the independent-transversal routine. This traversal
fully exhausted the component in 185 labelled graphs (before its explicit
256-graph bound); none allows one more vertex. It does not address other
order-52 components, larger replacements from all 185 seeds, or paths
through non-Ramsey intermediate graphs.

Run `sh replay.sh` (C++20 and Python 3). ROOT-CONTROL.log is the cold receipt.
