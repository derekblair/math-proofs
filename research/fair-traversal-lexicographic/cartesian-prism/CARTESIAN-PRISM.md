# Minimum-size regular fibers over Cartesian bases and prisms

Let \(G\) be connected and \(2m\)-regular, \(m\ge2\), and let
\(H\) be any \(\delta\)-regular simple graph on \(m\) vertices.
This note constructs fair Hamiltonian-cycle distributions in
\(G[H]\) for the two families below. A finite rational distribution
can be cleared of denominators to obtain a multiset. For
\(\delta=0\), use an Euler tour of \(G\) with uniform singleton
visits within each fiber. Otherwise put
\(p=\delta/(2m^2+\delta)\).

It suffices to give a rational law of deletions whose deleted
degree is zero or two at every base vertex, whose complement is
connected, and whose individual edge deletion probability is \(p\).
An Euler tour of the retained graph visits unaffected vertices
\(m\) times and affected vertices \(m-1\) times. At an affected
vertex choose a uniform edge of \(H\) to make a two-vertex path,
and use singletons for the other \(m-2\) vertices. At an unaffected
vertex use \(m\) singletons. Uniformly assign the pieces to visits
and orient the two-vertex path uniformly, independently between
fibers given the schedule. Each half-edge endpoint is then uniform
over the fiber by regularity. Every external product edge has
marginal \((1-p)/m^2\) and every internal edge has marginal
\(mp/|E(H)|\): base deletion degree two occurs with probability
\(mp\). Both marginals equal \(2/(2m^2+\delta)\). Every expanded tour
is Hamiltonian since each vertex is used precisely once.

## Cartesian factors with uniform 2-factor laws

Let \(G\) be a Cartesian product of at least two connected simple
regular factors of positive degrees \(d_i\), each of which admits
a finite rational law of spanning 2-factors with edge marginal
\(2/d_i\). Let \(N_i\) count the layers parallel to factor \(i\).
Choose direction \(i\) with probability
\[
 \frac{p d_i}{2(1-1/N_i)}.
\]
In that branch keep a uniformly chosen \(i\)-layer intact and
delete the same sampled 2-factor in every other \(i\)-layer.
Keep all other directions. A base vertex can reach the intact
layer by moving only in the other directions. The affected
vertices lose two edges and every direction-\(i\) edge has
unconditional deletion probability \(p\). Since \(N_i\ge2\)
and \(\sum_i d_i=2m\), the branch weights sum to at most
\(2mp<1\); fill with empty deletion. The construction actually
works at all rational \(p\le2/\sum_i d_i/(1-1/N_i)\).

Every even-regular factor qualifies by 2-factorization. An
odd-regular factor of degree \(d_i\ge3\) qualifies if every odd
vertex shore has cut cardinality at least \(d_i\): the constant
\(1/d_i\) edge vector is in [Edmonds's perfect matching
polytope](https://doi.org/10.6028/jres.069B.013). Sample a perfect
matching from a rational decomposition and then select one
2-factor uniformly from a factorization of its even-regular
complement. The edge marginal is
\((1-1/d_i)\,2/(d_i-1)=2/d_i\). A bridgeless cubic factor
satisfies the odd-shore condition.

## Prisms of odd-regular edge-transitive graphs

Let \(G=B\square K_2\) for a connected simple edge-transitive
\(d\)-regular graph \(B\), \(d\ge3\) odd, so \(2m=d+1\).
A connected edge-transitive graph with two vertex orbits is
bipartite on those orbits (every edge joins the two orbits).
In that case regularity and Hall give a perfect matching.
If there is one orbit, a connected vertex-transitive graph has
edge-connectivity \(d\); every odd-shore cut is therefore large
enough for Edmonds. In either case averaging one perfect
matching across the automorphism group gives uniform edge
marginal \(1/d\), and factoring its complements gives a
uniform-edge 2-factor law.

For each sampled perfect matching \(M\), contract the components
of \(B-M\) and reserve the matching edges of a spanning tree
of the resulting quotient. When the quotient has just one
vertex, reserve one arbitrary matching edge. Each component has
at least \(d\) vertices since it is simple and \((d-1)\)-regular.
Thus at most \(|V(B)|/d\) matching edges are reserved. For every
unreserved edge delete its two horizontal copies and both of
its rungs, which are vertex-disjoint rectangles. The reserved
edges preserve connectivity in both layers and at least one
rung survives. Average this branch over automorphisms of \(B\).
The rung marginal is some \(q\ge1-2/d\); it is constant even
for the two-orbit case, since the two bipartition classes have
equal size and each deleted matching edge contributes one rung
on each side. The horizontal edge marginal is \(q/d\) in
each layer by edge transitivity and counting.

Use that branch with weight \(p/q\). In a second branch delete
one sampled 2-factor of \(B\) in one uniformly chosen layer,
keeping all rungs and the other layer. This is connected and
has horizontal marginal \(1/d\) but zero rung marginal.
Use this branch with weight \((d-1)p\), then fill with empty
deletion. All edges now have deletion probability \(p\).
The two weights sum to at most \((d+2)p<1\) for \(d\ge3\)
and \(\delta\le m-1\).

## Replay and scope

`node cartesian-prism.js` verifies 306 literal expanded
Hamiltonian cycles, 1,590 edge identities and 387 vertex identities
across seven exact fixtures. These include the quartic Petersen
prism with \(K_2\), the product of two Petersen graphs with \(C_3\),
a disconnected matching fiber, and a 111-vertex base with neither
a Hamiltonian cycle nor a line-graph representation. The latter
is the product of \(C_3\) with the 8-regular graph obtained from
four disjoint \(K_9\)'s by removing one edge per lobe and joining
each removed-edge endpoint to one common hub. Removing the three
copies of the hub leaves four components, preventing an enclosing
Hamiltonian cycle. Neighbors in separate lobes form an induced
claw with a hub, ruling out a line graph.

[Kao's Cartesian theorem](https://raw.githubusercontent.com/koolkao/gillibert-fair-traversal-abelian/main/NOTE.md)
concerns fair paths in Cartesian products under different
hypotheses; here the conclusion concerns Hamiltonian cycles in
the lexicographic blow-up. We do not claim full Fair Traversal,
literature priority, or Lean verification.
