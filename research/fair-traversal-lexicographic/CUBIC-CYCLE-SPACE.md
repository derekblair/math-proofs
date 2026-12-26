# Exact cubic-root criterion at fiber size two

Let \(F\) be a finite connected simple cubic graph, \(G=L(F)\),
and \(H\) a simple regular graph on two vertices. Then:

* \(G[\overline{K_2}]\) always has a fair Hamiltonian-cycle distribution.
* \(G[K_2]\) has one **if and only if \(F\) has no bridge**.

Here the line degree is four, and the positive case has common
edge marginal \(2/9\). The result does not require transitivity.
There is no Lean verification.

## Bridgeless roots: use the binary cycle space

Sample a uniformly random element of the cycle space of \(F\),
i.e. an even subgraph, and thin this choice with the empty
subgraph so the uniform cycle-space sample is used with
probability \(4/9\). Before thinning, a given root edge has
inclusion probability \(1/2\): there is a cycle containing it
when it is not a bridge, and addition of that cycle gives a
bijection between even subgraphs that contain the edge and
those that do not.

At a cubic vertex an even subgraph contains either zero or
two incident edges. Before thinning, each prescribed pair
occurs with probability \(1/4\): if the three pair probabilities
are \(x,y,z\), then \(x+y=x+z=y+z=1/2\) from the three edge
marginals. After thinning, each pair occurs with probability
\(1/9\) and each root edge with probability \(2/9\).

For a selected pair at a root vertex, delete the line edge
joining the corresponding two ports of its \(K_3\) star.
The remaining star is a path or triangle, and the remaining
line graph is connected because these stars cover and meet
along the connected root graph. A line vertex for a selected
root edge loses exactly one incidence at each endpoint star,
and thus has degree two, whereas a line vertex for an unselected
edge retains degree four. Follow an Euler tour. The former
vertices have one visit, so use the unique dimer on their
two-vertex fiber; the latter have two visits, so use both
vertices as singletons. Uniformly orient every dimer, and
uniformly assign the singleton vertices to their visits,
independently across fibers. Each port endpoint in a visit is
then uniform on the two vertices given the schedule. Concatenating
these paths gives a Hamiltonian cycle.

Every fiber dimer is used with probability \(2/9\).
Every particular inter-fiber edge is used with probability
\((1-1/9)/4=2/9\), because its base link is deleted with
probability \(1/9\) and the two endpoints conditional on the
schedule are independently uniform. The distribution is
finite and rational, so it gives a fair multiset.

## Bridge obstruction and the empty fiber graph

If \(e\) is a bridge of \(F\), the line vertex corresponding
to \(e\) is a cut vertex of \(G\), with two nonempty sides after
its deletion. In \(G[K_2]\), its fiber contains two vertices,
with four total Hamiltonian-cycle incidences available.
A Hamiltonian cycle needs at least two crossing edges from
each nonempty side of the cut to this fiber. All four incidences
must therefore be inter-fiber; the fiber's own edge cannot be
used in any Hamiltonian cycle. A fair distribution is impossible:
its common edge marginal would be positive, as every cycle
contains \(|V(G[K_2])|\) edges.

For the empty fiber graph no bridge restriction is needed.
Use the Euler tour of the original connected four-regular
line graph, and two uniformly assigned singleton visits in
each fiber. Each inter-fiber edge has marginal \(1/4\).

More generally, an even-regular base \(G\) with a 2-edge cut
cannot be fair at \(m=d(G)/2\) with a positive regular fiber
degree \(\delta\). Fairness would give each product edge
probability \(2/(2m^2+\delta)\), since the product is regular
of degree \(2m^2+\delta\) and a Hamiltonian cycle uses two
incident edges at each vertex. The lifted cut has exactly
\(2m^2\) edges, so the expected number of crossings would be
\(4m^2/(2m^2+\delta)<2\), impossible for a spanning cycle.
A cubic root bridge gives such a cut in its line graph:
one side is joined to the line vertex for the bridge by its
two other incident root edges. This obstruction alone does not
classify line graphs of mixed-degree roots having degree two
or three.

## Replay

Run `node cubic_cycle_space_control.js`. The controls exhaust complete binary cycle
spaces by independent fundamental-cycle generation, verify each
root-edge and corner-pair marginal, and expand each resulting
schedule to a literal Hamiltonian cycle. Bridge examples also
check that cut-fiber incidences force zero internal use and
that an empty-fiber Euler expansion exists.

The exact run covers six bridgeless roots, 2,200 complete cycle-space
samples and literal Hamiltonian cycles, 84 root-edge marginals,
168 corner marginals, and one explicit bridge-cut control.
