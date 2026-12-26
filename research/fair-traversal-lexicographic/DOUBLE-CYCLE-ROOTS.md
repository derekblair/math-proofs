# Minimum fibers for a subdivided doubled cycle or four parallel edges

The [even edge-transitive construction](SUBDIVIDED-EDGE-TRANSITIVE-ROOTS.md)
does not cover degree four at the original hubs. Two parallel-edge
families can nevertheless be handled exactly. Let \(Q\) be a doubled
cycle \(C_n\) (\(n\ge3\)), or two vertices joined by four parallel edges.
Subdivide \(Q\) to obtain \(F\), and let \(G=L(F)\).
For either simple regular fiber on \(m=2\) vertices, \(G[H]\) has a fair
Hamiltonian-cycle distribution. These are exactly the possible
connected loopless edge-transitive 4-regular multigraphs with some
parallel edges: transitivity of individual edges forces the same
multiplicity on every underlying adjacency, hence a divisor \(b>1\)
of four. For \(b=2\) the underlying connected simple graph is a
cycle, and for \(b=4\) it consists of a single edge.

An empty fiber is covered by the original Eulerian base. Otherwise
\(H=K_2\), the required common product edge marginal is \(2/9\), and
the desired base deletion marginal is \(p=1/9\). We use high
cliques \(K_4\) at the hubs and low links corresponding to \(Q\)-edges.

## Doubled cycle

Label the copies on each underlying cycle edge by 0 and 1. In a
mode of probability \(2p\), mark one copy from each bundle with
independent uniform bits, deleting its low link and the high edge
joining the two marked ports at each hub. The remaining low
connections project to an intact cycle, and each high clique is
connected. Each marked port loses two incidences, while all other
ports are unchanged. Each low link has unconditional deletion
marginal \(p\); high port pairs connecting different bundles have
marginal \(p/2\), and high pairs within a bundle have marginal zero.

In another mode of probability \(p\), keep both low links per
bundle and retain only a cross perfect matching at each high clique.
At a hub such a matching maps the incoming copy label to the
outgoing label by either the identity or the swap. Choose the
\(n\) bits specifying these matchings uniformly subject to their
sum being odd. Each local bit remains uniform. The surviving
graph is a single cycle: a traversal around the underlying cycle
once swaps the copy label, and a second traversal returns to the
starting port, passing through all ports exactly once. Every port
again loses exactly two incidences. This mode adds deletion
marginal \(p\) within bundles and \(p/2\) across bundles, as needed.

## Four parallel edges

In the first mode of probability \(2p\), mark a uniform pair of
the four edges. Delete the two marked low links and the
corresponding matching edge at each high clique. High deletions
have marginal \(p/3\) and low deletions have marginal \(p\).
The remaining high cliques and the two remaining low links give
a connected schedule. In a second mode of probability \(4p/3\),
delete a uniform triangle at each high clique and leave low
links intact. A high edge is in exactly half the triangles, so
this adds \(2p/3\). Each high clique retains a connected star.

## Expansion and scope

Take the unchanged base with the remaining probability. All modes
are connected and Eulerian, and each port loses zero or two
incidences. Since each of its four incident edges is deleted with
marginal \(p\), it is affected with probability \(2p\). An affected
port's fiber is a dimer, and all other fibers consist of singleton
visits. Uniform independent orientations and assignments give
internal marginal \(2p=2/9\), and external marginal
\((1-p)/4=2/9\), as in the [general port proof](EVEN-LINE-GRAPHS.md).
Every probability is rational. No conclusion is claimed for
subdivisions of arbitrary simple 4-regular graphs or in Lean.

Run the companion control for exact mode marginals, including the
parity coupling, and literal Hamiltonian expansions.
