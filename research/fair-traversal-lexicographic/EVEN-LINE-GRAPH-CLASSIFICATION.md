# Exact classification at minimum fiber size on all even-regular line graphs

Let \(F\) be a finite connected simple graph whose line graph \(G=L(F)\)
is regular of positive even degree \(2m\), and let \(H\) be a simple
regular graph on exactly \(m\) vertices. Then:

* An edgeless \(H\) always gives a fair Hamiltonian-cycle multiset
  in \(G[H]\).
* For positive-degree \(H\), the multiset exists **if and only if
  \(G\) has no two-edge cut**, equivalently if \(G\) is at least
  4-edge-connected.

This is the full criterion for this line-graph family at this
fiber size, not a criterion for general even-regular base graphs.
No Lean verification is claimed.

The edgeless case uses an Euler tour of the connected base, taking
singleton visits in each fiber in uniformly random order. For
a positive fiber degree \(\delta\), any two-edge cut of \(G\)
lifts to \(2m^2\) product edges. Its expected crossing count
under fairness would be \(2m^2\cdot2/(2m^2+\delta)<2\).
Every Hamiltonian cycle crosses a proper nonempty cut at least
twice, so a two-edge cut rules out fairness.

For sufficiency, along every original edge \(uv\) the sum
\(d_F(u)+d_F(v)=2m+2\) is constant. Connectedness forces the
root degrees to alternate along paths; the root is regular
or bipartite biregular. Split by its minimum degree.

* **At least three.** Apply the
  [minimum-three line-graph criterion](LINE-GRAPH-CUT-CLASSIFICATION.md).
* **Two.** If the root is regular then it is a cycle, with \(m=1\)
  and no positive fiber degree to consider. Otherwise it is
  \((2,k)\)-biregular with even \(k>2\). Suppressing the degree-two
  vertices gives a connected loopless quartic or higher even-regular
  multigraph \(Q\); the original graph is its subdivision.
  A line-graph cut can be counted by partitioning the edges of
  \(F\): each root vertex contributes the product of the counts
  of its incident edges on the two sides. A split degree-\(k\)
  hub contributes at least \(k-1\ge3\); a split degree-two
  vertex contributes one. Thus any two-edge line cut has two
  split degree-two vertices and no split hub. The hub-side
  partition then gives a two-edge cut of \(Q\). Conversely
  a two-edge cut of \(Q\) gives a two-edge line cut by taking
  exactly the ports at the hubs of one shore. Consequently
  the assumed absence of a two-edge line cut is precisely
  4-edge-connectivity of \(Q\). Apply the
  [quartic subdivision theorem](QUARTIC-SUBDIVISION-CLASSIFICATION.md)
  or the [higher even-degree subdivision theorem](EVEN-SUBDIVISION-AFFINE.md).
* **One.** The connected root is a star: its degree-one side
  cannot provide a path between distinct hubs. Its line graph
  is \(K_{2m+1}\). The case \(m=1\) has no positive fiber degree.
  For \(m\ge2\), let \(p=\delta/(2m^2+\delta)\). With probability
  \(p(2m+1)/2\) choose a uniform omitted vertex of the base and
  delete a uniform Hamiltonian cycle on the remaining \(2m\)
  vertices. Use the unchanged base otherwise. The probability
  is below one from \(\delta\le m-1\). Each base edge has
  deletion marginal \(p\), and the remaining base is connected
  through the omitted vertex and remains even. A base vertex
  is affected with probability \(mp\), and then loses two
  incidences. Use one uniform dimer in that fiber and no
  dimers elsewhere, with uniform orientations and assignments
  to Euler visits. Its internal marginal is \(mp/|E(H)|\);
  each inter-fiber product edge has marginal \((1-p)/m^2\).
  Both equal \(2/(2m^2+\delta)\).

All constructions use finite rational distributions and therefore
admit equal-weight multiset realizations.
