# Fair cycles at the minimum fiber size for line graphs

Let \(F\) be a finite connected simple vertex-transitive graph of degree
\(k\ge3\), with line graph \(G=L(F)\). Put \(m=k-1=d(G)/2\).
For every simple regular graph \(H\) on exactly \(m\) vertices,
\(G[H]\) has a finite distribution on Hamiltonian cycles with
constant inclusion probability across edges, provided that

* \(k=3\) or \(k\ge5\); or
* \(k=4\) and \(F\) is bipartite, contains a \(K_4\), or has at most 32 vertices.

The fiber \(H\) need not be connected or traceable. This is not all
degree-four roots, all even-degree bases, or a Lean proof.

## A connected complement to an independent set

For \(k=3\) we need an independent set \(S\) of at least \(n/9\)
vertices with \(F-S\) connected, where \(n=|V(F)|\). For \(k\ge5\)
we use \(n/(2(k-1))\). For \(k=4\) we need \(3n/20\).

A subset of the leaves of a spanning tree can be removed without
disconnecting the remaining graph. The graph induced on those leaves
has maximum degree at most \(k-1\): an edge of a spanning tree on at
least three vertices never joins two of its leaves.

* For \(k=3\), \(K_4\) admits a singleton. Otherwise \(F\) cannot
  contain a diamond \(K_4-e\). The two central vertices of a diamond
  have all three neighbors in it and belong to two triangles,
  while its two tips belong to just one triangle unless adjacent
  (in which case the entire graph is \(K_4\)). This contradicts
  transitivity. The [Griggs–Kleitman–Shastri diamond-free cubic leaf theorem](https://doi.org/10.1002/jgt.3190130604)
  gives at least \((n+4)/3\) leaves, as also stated explicitly in the
  [Kleitman–West paper](https://dwest.web.illinois.edu/pubs/manyleaf.pdf).
  Greedy 3-coloring of the leaf graph suffices.
* For \(k\ge5\) with no \(K_k\), [Griggs–Wu](https://doi.org/10.1016/0012-365X(92)90331-9)
  give at least \(n/2\) leaves for minimum degree at least five.
  [Brooks](https://doi.org/10.1017/S030500410002168X), applied componentwise,
  gives a \((k-1)\)-coloring of the leaf graph: there is no \(K_k\),
  and an odd-cycle component is already 3-colorable. A largest color
  class has the required size.
* For bipartite \(k=4\), the [minimum-degree-four leaf bound](https://doi.org/10.1137/0404010)
  gives at least \((2n+8)/5\) leaves; take a larger bipartite class.
  For a \(K_4\)-free \(k=4\) graph on \(n\le32\), Brooks gives 3 colors,
  and \((2n+8)/15\ge3n/20\).

The remaining case needed here is \(k\ge4\) with a \(K_k\).
If \(F=K_{k+1}\), use a singleton, since \(1/(k+1)\ge1/(2(k-1))\)
and \(1/5\ge3/20\). Otherwise the \(K_k\)'s partition \(F\).
Indeed two intersecting distinct \(K_k\)'s share \(k-1\) vertices
by the degree bound. Their shared vertices have no neighbors
outside the union. If their two tips are adjacent the whole
graph is \(K_{k+1}\). If not, each tip belongs to exactly one
\(K_k\): its one outside neighbor has no edges to the shared
vertices, and \(k\ge4\). A shared vertex belongs to at least
two \(K_k\)'s, contradicting vertex transitivity. Hence the cliques
are disjoint, and they cover \(F\) by transitivity.

Each root vertex has one external edge, so the external edges
form a perfect matching. Contract the cliques, retaining parallel
edges. Every external edge lies in the same automorphism orbit:
an automorphism taking one endpoint to any other vertex carries
its unique external edge to that vertex's external edge.
Consequently the parallel multiplicity \(b\) is the same on every
adjacent pair in the quotient, which is connected; the underlying
simple quotient is vertex-transitive of degree \(k/b\).

For clarity, a connected simple vertex-transitive graph of
degree \(r\) has edge-connectivity \(r\). Take a smallest side \(A\)
of a minimum cut, so \(|A|\le n/2\). Distinct translates of \(A\)
are disjoint: if they intersect, their union is proper, and cut
submodularity makes the intersection another minimum side,
contrary to minimal size. The stabilizer of \(A\) is transitive
on \(A\), because an automorphism taking any vertex in \(A\) to
any other has an intersecting translate. Hence each vertex in \(A\)
has the same positive number \(c\) of outside neighbors.
The cut has size \(|A|c\ge |A|-1+c\ge r\).
Multiplying the quotient cuts by \(b\) gives multigraph
edge-connectivity \(k\).

Every partition into \(r\ge2\) parts has at least \(kr/2\)
crossing quotient edges, since each of its \(r\) part cuts
has size at least \(k\). For \(k\ge4\), the
[Nash-Williams–Tutte tree-packing theorem](https://doi.org/10.1112/jlms/s1-36.1.445)
therefore gives two edge-disjoint spanning trees. Reserve one.
The unreserved quotient spans, is connected (it contains the
other tree), and has \(kq/2-(q-1)\ge q+1\) edges on \(q\) cliques.
It contains a cycle, allowing two parallel edges. Orient one
cycle cyclically and choose an edge toward that cycle at each
remaining clique (by decreasing distance). Each clique has one
chosen outgoing edge and no edge is chosen at both ends.
At each clique put its port for the chosen edge in \(S\).
Then \(S\) has size \(n/k\), is independent because no external
edge is chosen at both ends, and its removal keeps the nonempty
cliques connected along the reserved tree.

## Deleting cycles inside disjoint stars of the line graph

Let \(\delta\) be the fiber degree. For \(\delta>0\) set
\[
 a=\lceil\delta/2\rceil,\qquad
 p=\frac{\delta}{2m^2+\delta},\qquad s=\frac{mp}{2a}.
\]
For \(k=3\), \(s=1/9\). For \(k=4\) the only positive degree is
\(\delta=2\), giving \(s=3/20\). For \(k\ge5\),
\(s\le m/(2m^2+\delta)<1/(2m)\).
Take a uniformly random automorphic image of \(S\) with probability
\(sn/|S|\), and the empty set otherwise. Each root vertex is
selected with probability \(s\), and the selected set is independent
with connected complement.

The root vertices define star cliques \(K_k\) which partition the
line-graph **edges**. Selected stars are vertex-disjoint.
In every selected star remove a uniformly permuted spanning
\(2a\)-regular graph, e.g. the graph joining cyclic distances
\(1,\ldots,a\); \(2a\le m\) ensures it is simple and has that degree.
A base edge is removed with probability \(s(2a/m)=p\).
A base vertex loses \(2a\) edges if it is in a selected star
and none otherwise. Its probability of being affected is \(2s\)
since it represents a root edge, whose endpoints cannot both
be selected. The remaining base graph is connected: every root
edge has an unselected endpoint, so the unselected stars cover
all base vertices, and those stars form a connected union along
the connected unselected root vertices. Remaining degrees
are positive and even.

## Turning the Euler schedule into a fair Hamiltonian cycle

A base vertex is visited \(m-a\) times in the remaining Euler
circuit if affected, and \(m\) times otherwise. At each affected
fiber take a random \(a\)-edge matching with uniform edge marginals.
To obtain it, take a proper \((\delta+1)\)-edge-coloring of \(H\)
by Vizing, and balance class sizes by swapping alternating paths
between a larger and a smaller color until sizes differ by at most one.
Every class has at least \(\lfloor m\delta/(2(\delta+1))\rfloor\)
edges. This is at least \(a\) if \(\delta\) is even
(\(m\ge\delta+1\)), or if \(\delta\) is odd and \(H\) is not complete
(\(m\) even, hence \(m\ge\delta+3\)). Choose a class with probability
proportional to its size, then choose a uniform \(a\)-subset of that
class. This gives inclusion \(a/|E(H)|\) for every fiber edge.
When \(\delta\) is odd and \(H\) is complete, its uniformly
relabeled perfect matching has the same uniform marginal and the
required size \(a=m/2\).

Partition each affected fiber into these \(a\) dimers and
\(m-2a\) singleton paths, and take only singletons in unaffected
fibers. Assign the paths to that fiber's visits by a uniform
bijection, and orient every dimer uniformly. Each entering or
leaving endpoint of a visit is uniform on the \(m\) vertices.
In an affected fiber a given vertex \(x\) has match probability
\(2a/m\) by fiber regularity and uniform edge marginals;
its unconditional endpoint probability is therefore
\[
 \frac{1-2a/m}{m-a}+\frac{2a/m}{2(m-a)}=\frac1m.
\]
Use endpoint independence between different fibers conditional
on the base schedule, **not** conditional on their chosen matchings.
Concatenation along the Euler circuit is Hamiltonian: the paths
partition the vertices and every between-visit edge is allowed.

Thus each particular inter-fiber edge has probability
\((1-p)/m^2=2/(2m^2+\delta)\), and each fiber edge has probability
\(2s\,a/|E(H)|=2/(2m^2+\delta)\). For \(\delta=0\), retain every
base edge and use uniform singleton permutations; every edge
then has probability \(1/m^2\). All choices can be rational, so
a finite equal-weight multiset follows by clearing denominators.

## Replay and scope

Run `node even_line_graph_control.js`. The replay validates simple root and line graphs,
mixes each required density via integer cross multiplication, and
checks each actual expanded cycle. It covers 15 root fixtures,
45 fiber settings (30 with positive degree), five disconnected
positive settings, and 540 literal cycles. The complete fairness
marginals follow from the proof, not frequency estimates over
these samples.
