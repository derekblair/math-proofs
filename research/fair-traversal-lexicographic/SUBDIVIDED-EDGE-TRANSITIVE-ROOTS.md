# Fair minimum fibers for subdivisions of edge-transitive even multigraphs

Let \(Q\) be a finite connected, loopless, \(k\)-regular multigraph
whose automorphisms act transitively on its individual edges, with
\(k\ge6\) even. Subdivide every edge once, giving distinct subdivision
vertices for parallel edges. The result \(F\) is a simple bipartite
\((2,k)\)-biregular graph. Its line graph \(G=L(F)\) is \(k\)-regular.
For every regular simple graph \(H\) on \(m=k/2\) vertices, \(G[H]\)
has a finite fair Hamiltonian-cycle multiset. This is a sufficient
family at root minimum degree two, not a classification of all
degree-two roots. No Lean proof is claimed.

A vertex of \(G\) is a port at an original vertex of \(Q\).
The \(k\) ports at each original vertex form a high clique \(K_k\).
The subdivision vertices give one low link between the two ports of
each original edge. Let the fiber degree be \(\delta\). For
\(\delta=0\), use the whole base graph as an Euler schedule and
assign singleton fiber vertices uniformly to its visits.
Hereafter \(\delta>0\), and put \(p=\delta/(2m^2+\delta)\).

## Uniform deletion of low links while preserving connectivity

Reserve a spanning tree \(T\) of \(Q\). A uniform element of the
binary cycle space of \(Q-E(T)\) includes each of its nonbridges
with probability one half, since translating by a cycle through an
individual edge toggles it. This still applies when \(Q-E(T)\)
is disconnected and when it has parallel edges. Its bridges form
a forest and number at most \(n-1\), where \(n=|V(Q)|\).
There are \((k/2-1)n+1\) edges in \(Q-E(T)\). Therefore some even
subgraph \(S\) of this complement has at least
\(((k/2-2)n+2)/2\) edges. The complement \(Q-S\) is connected
because \(T\) was reserved.

Take a uniform automorphic image of \(S\). By edge transitivity its
inclusion marginal is the same for every edge of \(Q\), namely
\[
  \pi = |S|/|E(Q)| \ge (k-4)/(2k).
\]
The distribution includes the port permutations of the chosen
automorphism, but no assumption about transitivity on port pairs
is needed.

In a first mode of probability \(p/\pi\), delete the low link for
each marked edge of the automorphic image. At each high clique,
the marked ports have even cardinality; select a uniform perfect
matching of those ports and delete its edges from the clique.
Each remaining high clique is connected (a complete graph minus
a matching), and the surviving low links connect those cliques
because the marked original edges have a connected complement.
Each marked port loses two incidences, one of each kind, and
unmarked ports lose none. Every low link has deletion marginal \(p\).

For a high clique write \(r_{xy}\) for the *unconditional*
probability that its edge \(xy\) is deleted in this first mode.
Then \(0\le r_{xy}\le p\), because deletion requires \(x\) to be
marked; and \(\sum_{y\ne x}r_{xy}=p\), because each marked port
belongs to one deleted matching edge.

## Correcting high-clique edge marginals

Let a second mode have probability \(q=(k-2)p/2\). It touches no
low links, and in every high clique it deletes a spanning 2-factor
with edge marginals
\[
 x_{xy}=\frac{p-r_{xy}}q
       =\frac{2(p-r_{xy})}{p(k-2)}.
\]
Indeed the row sums are two and \(0\le x_{xy}\le2/(k-2)\le1/2\).
For a cut with smaller side of size \(s\), its \(r\)-weight is at
most \(sp\) by the row sums of \(r\). Thus
\[
 x(\partial S')\ge\frac{2s(k-s-1)}{k-2}\ge2.
\]
The last bound follows from \(s(k-s-1)-(k-2)=(s-1)(k-s-2)\ge0\).
The degree-two unit-capacitated perfect \(b\)-matching polytope
uses degrees, edge bounds and blossom inequalities
\(x(\partial S')\ge1-|J|+2x(J)\) for odd-cardinality
\(J\subseteq\partial S'\). The right side is at most one since
\(x_{xy}\le1/2\), so all those inequalities hold. This is the
same polytope formulation used in the
[mixed cubic proof](MIXED-CUBIC-ROOTS.md), with the cited
[capacitated \(b\)-matching description](https://doi.org/10.1137/060664793).
Consequently the correction is a finite rational mixture of
spanning simple 2-factors.

The complement of a 2-factor in \(K_k\) is connected: it has minimum
degree \(k-3\), so if it had two components it would have at least
\(2(k-2)>k\) vertices. All low links remain in this mode, hence the
schedule remains connected. The two mode probabilities are admissible:
\[
 \frac p\pi+q
 \le p\left(\frac{2k}{k-4}+\frac{k-2}{2}\right)
 \le \frac{(k-2)(k+10)}{2(k^2+k-2)}<1.
\]
Here \(\delta\le m-1\) gives \(p\le(k-2)/(k^2+k-2)\),
\(2k/(k-4)\le6\), and the last denominator minus numerator
is \(k^2-6k+16>0\). Delete nothing in the remaining mode.

## Hamiltonian expansion

Every base edge is deleted with probability \(p\), and in every mode
each port loses either zero or two incidences. Thus a port is affected
with probability \(mp\), by summing its \(k\) incident deletion
marginals. All remaining schedules are connected and Eulerian.
In an affected fiber use one uniform edge of \(H\) as a dimer and
use singleton paths elsewhere. Assign paths uniformly to Euler visits
and orient the dimer uniformly, independently from fiber to fiber
conditional on the base schedule. This gives uniform fiber endpoints
and a Hamiltonian cycle by the
[uniform fiber port argument](EVEN-LINE-GRAPHS.md).
An inter-fiber edge has marginal \((1-p)/m^2\), and a fiber edge
has marginal \(mp/|E(H)|\), both equal to \(2/(2m^2+\delta)\).
Clearing denominators gives the claimed finite fair multiset.

## Exact replay

Run the companion Python control. It uses six and eight parallel
edges between two hubs, \(K_7\), and doubled \(K_{4,4}\).
The last fixture has nonuniform correction: both parallel copies of
an underlying perfect matching are marked, so a port pair toward
the same neighbor already has \(r_{xy}=p\), and every other
port pair has \(r_{xy}=0\). The correction is the uniform mixture
of Hamiltonian cycles avoiding the four same-neighbor pairs
at each high star; its allowed marginal is exactly \(1/3\).
The control enumerates the specified edge-set orbits, verifies
connected complements and exact rational correction marginals,
and checks 204 literal expanded Hamiltonian cycles across 14
fixture/fiber settings. It does not compute arbitrary polytope
decompositions or claim efficient sampling.
