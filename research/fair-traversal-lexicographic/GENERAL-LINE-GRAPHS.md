# Partial-star fair cycles without vertex transitivity

Let \(F\) be a finite connected simple graph, let \(G=L(F)\), and
let \(H\) be a simple regular graph on \(m=d(G)/2\) vertices.
When \(G\) has even regular degree, the following families admit
a fair Hamiltonian-cycle distribution in \(G[H]\):

* \(F\) is \(k\)-regular for \(k=4\) or \(k\ge6\), with no
  transitivity assumption;
* \(F\) is 5-regular and the fiber degree is at most 2, with
  no transitivity assumption;
* \(F\) is bipartite and \((k_1,k_2)\)-biregular, with
  \(k_1,k_2\ge4\) and \(k_1+k_2\) even, with no transitivity
  or edge-transitivity assumption and with every regular fiber.

This is separate from the [vertex-transitive result](PARTIAL-STAR.md),
which also covers cubic roots and complete fibers of order 4 for
vertex-transitive 5-regular roots. There is no Lean verification.

## Shared construction and margins

Write \(\delta=d(H)\). For \(\delta=0\) retain every base edge and
use the Euler tour, filling each fiber's \(m\) visits with a uniform
permutation of its vertices. This gives common edge inclusion
\(1/m^2\). In the positive case put
\[
 p=\frac{\delta}{2m^2+\delta}.
\]
A root vertex of degree \(k_i\) gives a clique on its \(k_i\)
incident root edges. These star cliques partition the line-graph
edges. If selected, a star receives a uniformly permuted deletion
graph that is an even \(2a_i\)-regular graph on \(k_i-1\) vertices,
plus one omitted vertex; we require \(1\le 2a_i\le k_i-2\).
A suitable deletion graph is the circulant on \(k_i-1\) vertices
joining distances \(1,\ldots,a_i\). The omitted vertex keeps
the surviving clique connected. All root stars, whether selected
or not, therefore induce connected surviving subgraphs; these
subgraphs together cover the line graph and meet along root edges,
so their union is connected.

The selection is supported on root independent sets. Thus no
line-graph vertex is in two selected stars. If a given star is
selected with probability \(q_i=pk_i/(2a_i)\), each of its
edges is deleted with probability
\(q_i \cdot [a_i(k_i-1)/\binom{k_i}{2}]=p\).
The resulting connected even graph has an Euler tour. A base
vertex loses \(2a_i\) incidences when affected at its endpoint
of type \(i\), and has \(m-a_i\) visits; otherwise it has
\(m\) visits. Fill an affected fiber using a random size-\(a_i\)
matching with uniform edge marginals, together with singleton
paths. Assign the paths to visits by a uniform bijection and
orient each matching edge uniformly, independently between
distinct fibers. As in the [companion port proof](EVEN-LINE-GRAPHS.md#turning-the-euler-schedule-into-a-fair-hamiltonian-cycle),
regularity of \(H\) yields uniform visit endpoints after
averaging over the matchings. Joining these paths along the
Euler tour gives a Hamiltonian cycle and assigns probability
\((1-p)/m^2=2/(2m^2+\delta)\) to each inter-fiber edge.

At a base vertex representing root edge \(uv\), each endpoint
\(w\) contributes expected matching size
\[
 q_w\frac{d_F(w)-1}{d_F(w)}a_w
   =\frac{p(d_F(w)-1)}2.
\]
The events at the two endpoints are disjoint. Since
\(d_F(u)+d_F(v)-2=2m\), the expected matching size is \(pm\),
and a particular fiber edge has inclusion probability
\(pm/|E(H)|=2/(2m^2+\delta)\). All probabilities are rational;
clearing finite denominators yields a fair multiset.

## Regular roots: proper color classes replace automorphisms

Here \(m=k-1\). Greedily color \(F\) with \(k+1\) colors, allowing
empty classes. Choosing one class uniformly gives every vertex
selection probability \(1/(k+1)\) and produces an independent
set. Thin with the empty set to obtain any common
\(q\le 1/(k+1)\); no connected-complement assumption is needed.

When \(a=\lceil\delta/2\rceil\) has \(2a\le m-1\), use this \(a\)
for all stars. The [equitable-edge-coloring matching lemma](EVEN-LINE-GRAPHS.md#turning-the-euler-schedule-into-a-fair-hamiltonian-cycle)
supplies the size-\(a\) fiber matching. The selection condition
\(q=pk/(2a)\le1/(k+1)\) follows from \(k(k+1)\le2m^2+\delta\)
for \(k\ge5\); for \(k=4\) positive degree forces \(\delta=2\)
and equality holds.

The only positive-degree possibility left is \(m\) even and
\(\delta=m-1\), i.e. \(H=K_m\). For \(m\ge6\) take the smaller
\(a=(m-2)/2\). A uniformly relabeled size-\(a\) matching of \(K_m\)
has the required edge marginals. The selection inequality is
\[
 (m-1)(m+1)(m+2)\le (m-2)(2m^2+m-1),
\]
whose right side minus left side is \(m^3-5m^2-2m+4>0\)
for \(m\ge6\). Thus all \(k\ge6\) are covered, as are
\(k=4\) and \(k=5\) with \(\delta\le2\).

## Arbitrary biregular bipartite roots

If the two parts have degrees \(k_1,k_2\), put
\(m=(k_1+k_2-2)/2\). Use \(a_1=a_2=1\): a single uniformly
sampled edge of the positive-degree fiber is the required
matching, and deleting a triangle inside any selected star
leaves an omitted vertex because \(k_i\ge4\).
Choose the whole part \(i\) with probability \(q_i=pk_i/2\)
and the empty set with the remaining probability. The two
parts are independent, and
\[
 q_1+q_2=p(m+1)
 \le\frac{m^2-1}{2m^2+m-1}<\frac12
\]
since \(\delta\le m-1\) and \(m\ge3\).
The shared construction gives the claimed fair cycles even
when the two types of star have very different sizes.

## Replay

Run `node general_line_graph_control.js`. The control checks exact base-edge,
affected-vertex, and internal matching-size marginals using
integer rational arithmetic; it also checks literal Hamiltonian
cycles on regular non-vertex-transitive roots and on both
balanced and unbalanced biregular bipartite roots. The sampled
cycles are not used in place of the analytic fairness proof.

The exact run produced 12 root fixtures (seven regular and provably
non-vertex-transitive by unequal triangle incidence, five bipartite
biregular), 57 settings (45 positive, 11 complete positive),
34,194 base-edge marginal checks, 4,741 affected-vertex and
matching-size checks, and 513 literal Hamiltonian cycles.
