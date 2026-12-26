# Minimum fiber size for odd-degree, edge-connected bases

Let G be a d-regular, d-edge-connected simple graph with d≥3 odd. Let H be any regular simple graph on m vertices. Then G[H] is fair-cycle for every \(m\ge(d+1)/2\). The only new case beyond [REGULAR-FIBERS.md](REGULAR-FIBERS.md) is \(m=(d+1)/2\) with positive fiber degree δ. Previously the uniform-visit construction had to exclude that case: its desired mean visits per fiber is strictly less than \(m\), whereas its base schedule starts at exactly \(m\). The construction below correlates the number of visits of neighboring fibers.

Let \(r=m=(d+1)/2\) and \(L=mδ/(md+δ)\). By the odd-cut inequalities, \(G\) has a rational perfect-matching distribution with marginal \(1/d\) on each edge. Sample \(M\); the connected multigraph \(G+M\) has degree \(2m\). We will delete **both copies** of some matching edges so that each matching edge has conditional probability \(L\) of deletion and the schedule stays connected.

Contract the components of \(G-M\), retaining the edges of \(M\) that join different components. If the quotient has more than one vertex it is \(d\)-edge-connected: every nontrivial quotient cut is a cut of \(G\) with all crossings in \(M\). Double its edges. In a partition into \(p\ge2\) parts, the doubled graph has at least \(dp\ge d(p-1)\) crossings, summing the part cuts and dividing by two. The [Nash-Williams–Tutte spanning-tree packing theorem](https://doi.org/10.1112/jlms/s1-36.1.221) supplies \(d\) edge-disjoint spanning trees. Choose a uniform tree in this packing and retain every original matching edge represented in it. Each matched edge has forced-retention probability at most \(2/d\), since there are only two copies. For a one-vertex quotient take the empty tree; matching edges internal to components are never forced. Then for each nonforced matching edge, delete both copies with probability \(L/(1-p_e)\), where \(p_e\) is that edge's forced-retention probability. This is valid:
\[
 L<\delta/d\le(d-1)/(2d)\le 1-2/d.
\]
The remaining multigraph is connected and even, with degrees \(2m\) or \(2m-2\), depending on whether a matching edge incident to that vertex was deleted. It visits the associated fiber \(m\) or \(m-1\) times.

In an affected fiber use one uniformly random internal edge as a two-vertex path and all other vertices as singleton paths. In other fibers use all singletons. Assign paths uniformly to visits and orient the internal edge uniformly. Regularity of H gives uniform endpoint marginals at every particular visit, conditional on the complete schedule; local choices in different fibers are independent. An internal edge is used with probability \(L/|E(H)|=2/(md+δ)\), since each vertex has exactly one incident matching edge and is affected with probability \(L\). Expected external schedule multiplicity per base edge is \(1+1/d-2L/d=2(m-L)/d\); spreading over \(m²\) edges gives the same probability. Thus this is again a fair Hamiltonian-cycle distribution. For δ=0 use the original independent blow-up.

In particular any connected vertex-transitive graph of odd degree d≥3 is covered, since its edge connectivity is d. One concrete consequence is that \(G[K_2]\) is fair-cycle for **every 3-edge-connected cubic graph**, not only for a Hamiltonian base. No claim is made for cubic bases with a 2-edge cut at \(m=2,H=K_2\), for the analogous minimum even-degree fiber with positive δ, or for all graphs in Fair Traversal. No Lean verification is claimed.

## Exact controls

The companion replay checks 92 forced-retention marginal identities and 128 literal mixed-visit Hamiltonian cycles on the 3- and 5-dimensional cubes, with regular fibers K₂ and K₃ respectively. These are finite controls; the tree-packing argument establishes the theorem.
