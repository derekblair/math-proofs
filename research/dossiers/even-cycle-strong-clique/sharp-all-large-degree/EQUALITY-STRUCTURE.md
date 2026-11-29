# Equality structure at the sharp strong-clique cutoff

Let k ≥ 4, n = 2k−1, and Δ ≥ 7(k−1)−1. If a selected strong clique H
attains nΔ−binom(n,2) in a finite C₂ₖ-free graph G of degree cap Δ,
then H, restricted to its incident vertices, is a Kₙ with exactly
Δ−n+1 private leaves at each of its n vertices. The ambient induced
graph on the same support is obtained by adding an arbitrary graph
inside each individual private-leaf group, with the sole restriction
that the group have no simple path on n vertices. This assertion
does not classify ambient vertices outside the selected support.

This classification is a written proof with exact controls. The
[extremal value](SharpExtremalNextDegree.lean) and [attainment](GeneralAttainment.lean) have
already been verified in Lean. No formalization or priority claim is
made here for the classification.

## Strictness in the positive-deficit cases

Use the maximum selected matching, q heavy roots, free set Z, and
deficit ℓ=n−q from the [upper bound](MINUS-ONE-CUTOFF.md). Give each
core edge weight 1 and each core nonedge weight 2. A simple core cycle
of weight 2k lifts to an ambient C₂ₖ: each of at most k doubled
edges has at least k common free neighbors, so choose distinct
representatives greedily. We exclude equality for each ℓ>0.

* **ℓ≥4.** The edge savings in the coupled light-pair budget are at
  least 2(ℓ−a)+binom(a,2) ≥ 2ℓ−3, where a is the number of large light
  pairs. The difference is (a−2)(a−3)/2 ≥ 0 for integral a. This is
  at least ℓ+1, one more than the upper proof needs.
* **ℓ=1.** The missing graph consists of disjoint edges and isolated
  vertices by the no-three-vertex-path condition. It has at most
  one edge. Indeed, if it had two edges, start with those two edges
  opposite in a cyclic order of their four endpoints. Both other
  steps have weight 1 and are disjoint. Insert any new vertex into
  a step of weight 1 whose endpoints it sees in the ambient graph.
  A new vertex has at most one missing neighbor. At length four
  it cannot hit both disjoint light steps; at length at least five
  it can block at most two of the at least three light steps.
  The weight of the resulting Hamilton order is q+2=2k, impossible.
  Since q≥6, the original missing-edge budget q/2 can thus be
  reduced by at least two, in addition to the verified light-pair
  contact saving.
* **ℓ=2.** The missing graph has no four-vertex path and hence at
  most q edges. If equality holds, it is a disjoint union of
  triangles: every connected graph without a four-vertex path is a
  star (including an isolate or single edge) or triangle. To see
  this, take a longest path on three vertices if one exists. If it
  closes into a triangle, an adjacent external vertex would extend
  it. Otherwise no external vertex can see an endpoint; an
  external edge leaving a neighbor of the middle would give four
  vertices in a path, so all external vertices are leaves at the
  middle. Only triangle components have edge count equal to
  vertex count. Here q=n−2 is an odd integer at least five, so
  if a triangle decomposition exists it has at least three parts.
  Use three triangles A,B,C and arrange their labels cyclically as
  A A B B C C A B C. This has exactly three doubled steps. For
  each extra triangle put one of its vertices into each of three
  fixed light transitions between the doubled pairs. Each such
  transition now follows the chosen order of extra parts, so all
  replacement steps stay light. The cyclic order on all q roots
  has weight q+3=2k, impossible. Thus the complement count is
  at most q−1, one edge stricter than needed.
* **ℓ=3, k≥5.** The missing graph B has no five-vertex path and q
  is even. If it has at least 3q/2−1 edges, the classification
  below makes B a union of four-vertex cliques with at most one
  edge missing in total. Since q≥6, there are at least two parts.
  In each of two parts choose a perfect matching, possible even
  in K₄ minus one edge. Put their four matched pairs in the order
  AA BB AA BB, following each of the four between-pair transitions
  by one vertex of each other part, always in the same part order.
  The within-pair steps are the only doubled steps, irrespective
  of the missing edge in B. The weight is q+4=2k, impossible.
  Thus B has at most 3q/2−2 edges. This saves two edges in the
  core count on top of the light-pair saving of at least two.
* **ℓ=3, k=4.** There are four roots. If their ambient graph has
  at most one edge, there is a cyclic order avoiding it (place
  its endpoints opposite if it is present). It has four doubled
  steps and lifts to C₈. There must be at least two ambient
  core edges, whereas the sharp upper uses just one.

At the cutoff, the original budgeting needs savings two for
ℓ=1 and ℓ for ℓ≥2. Each row has at least one further edge of
saving. For larger Δ, the positive deficit also incurs an
additional ℓ per unit of Δ. Therefore equality requires q=n.

## The near-equality case for the missing graph

Let B have no five-vertex path and d(B)=3|V(B)|−2|E(B)|≤2.
Erdős–Gallai gives d≥0 on every induced subgraph. Deleting an
isolate lowers d by three and deleting a leaf lowers d by one.
No isolate can occur. If there is any leaf, repeatedly delete
leaves until no leaf remains; there can be at most two deletions,
and no isolate can occur along the way. The remaining graph has
minimum degree at least two and deficit at most one.

In a component of minimum degree two, a longest path has three
or four vertices. The endpoints have at least two neighbors
each along the path. The index positions of the two kinds of
closing contact lie in a set of at most three positions, so they overlap and the path
can be closed into a cyclic order. In detail, for path x₁,…,xₜ,
an index i with edges x₁xᵢ₊₁ and xᵢxₜ gives the cyclic order
x₁,…,xᵢ,xₜ,…,xᵢ₊₁. A neighbor outside this order would extend
it as a path, so the component has at most four vertices.
A triangle has deficit three; any four-vertex component other
than K₄ has deficit at least two. Hence the residual graph
after a leaf deletion consists entirely of K₄s. The final
deleted leaf has a neighbor in that residual graph, and a
Hamilton path of its K₄ starting at the neighbor makes a
five-vertex path with the leaf. Contradiction.

Now B itself has minimum degree at least two. The same component
argument and total deficit at most two imply it consists of
K₄s with at most one missing edge in total.

## Recovering the selected graph and the induced support

At q=n the upper proof gives a complete ambient core, and every
selected edge meets it. Equality in the sum of root degrees,
with internal edges subtracted once, forces each root to have
degree Δ and every edge meeting the core to be selected.
An outside vertex with two distinct root neighbors would close
a Hamilton path of the core into a cycle on n+1=2k vertices.
Thus every selected nonroot vertex has a unique neighbor in
the core and the selected graph is precisely the stated graph.

An ambient edge between two leaves of different roots would
close an n−1 vertex core path through the two leaves into C₂ₖ.
Within one leaf group, a path on n vertices would close into
C₂ₖ through its root. Conversely, with these inter-group edges
absent, any simple cycle not contained in the core lies inside
one leaf group plus its root. If it contains the root and has
2k vertices, the group contains a path on n vertices after
removing the root; if it avoids the root, any cycle on 2k also
contains a path on n vertices. Hence the restriction on the
individual groups is sufficient. The roots already have degree
Δ; group vertices have degree at most the group size, so the
degree cap holds. Edges of the selected graph are pairwise
strongly adjacent through the complete core. This gives the
claimed classification in both directions on the support.

Run `node equality-structure-check.js` for the small structural and
cycle-construction controls.
