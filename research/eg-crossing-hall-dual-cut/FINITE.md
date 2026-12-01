# Euler-zero seven-bare theorem

Every finite connected simple cubic graph polyhedrally and
cellularly embedded in a closed connected surface of Euler
characteristic zero, with seven bare vertices after two
facial-triangle contractions, has a cycle of length 4, 8,
16 or 32. Together with the earlier cutoff six theorem
([immutable corrected basis](https://github.com/derekblair/math-proofs/pull/233/commits/5a960d8cb3dea64b8e5062419075512231fc1529)),
this handles at most seven bare vertices, at arbitrary
original order and without an assumed facial-length cap.
Here bare is as in [CONTRACTION.md](CONTRACTION.md).
This is not the unrestricted conjecture.

## Topological cut

If a simple bipartite graph on F≥3 vertices embeds in a
closed connected surface of Euler characteristic χ≤1,
then its edge count is at most 2(F−χ). Connectivity can
be added without changing its vertex set: if its drawing
is disconnected, a complementary region is incident to
two different components (take an arc in the connected
surface between components and an intervening subarc
meeting no drawing except at its ends). In that region
join these components by an arc reaching incident
vertices, following a narrow side of a boundary edge
to a vertex if necessary. This neither crosses the
graph nor creates loops or parallel edges. Swap the
two-colouring of a component if needed. Repeat until
connected.

If the resulting graph is a tree, F−1≤2(F−χ)
immediately. Otherwise cap all boundary components of
a closed regular neighborhood of the connected drawing.
This gives a connected closed surface of Euler
characteristic χ′≥χ, since every previous complementary
component with h≥1 boundary circles had Euler
characteristic at most h. The drawing in the capped
surface is cellular. Its boundary walks have even length
by bipartiteness. A length-two walk in a simple graph uses
one edge twice; for each end the next boundary dart would
need to be along that very edge. In the local cyclic order
this forces degree one at both ends, hence the whole
connected graph would be K2. A loop is excluded and a
length-zero face cannot occur in this connected graph with
edges. Thus each face has length at least four, so Euler
gives E≤2(F−χ′)≤2(F−χ). The argument also works for χ=2
and F≥3, since the tree inequality still holds.

For the second-core dual, take any set A of r facial
vertices, and retain only edges between A and its
complement, keeping all F vertices. A polyhedral map has
simple dual. The retained graph is simple bipartite and
inherited embedding, so it has at most 2(F−χ)=N edges
for N second-core vertices. But the number retained is
the degree sum of A minus twice its internal edges,
at least ∑_{v∈A} d(v)−r(r−1). Consequently
r(d₀−r+1)>N implies there are at most r−1 faces of
degree at least d₀. Use this inequality for each d₀,
keeping the smallest usable r. For example, at N=20
three degree-nine faces would violate it because 21>20.

## Finite arithmetic

Assume none of the targets occurs. From [PROOF.md](PROOF.md)
and b=7, χ=0, N≤7·335159212/88710529<28.
Moreover N is even because the second core is cubic.
Its simple dual has F=N/2 vertices and 3N/2 edges.
Since E≤F(F−1)/2 for every simple graph, F≥7. Thus
N=14,16,…,26. Each fixed model keeps exact all-colour
star incidences, crossing and monochromatic Hall cuts,
and the topological cut proved above. Each face degree
is at most F−1 by simple duality, so there is no tail in
the finite systems. The variables are nonnegative integers;
we do not assume every satisfying integer vector must be
realizable. A state on a universal dual vertex that fails
self-adjacency may occur at most once; this is an additional
simple-dual necessary condition in the matrices.

At each internal node split one integer variable into
x≤k and x≥k+1. At each leaf, replay checks a nonnegative
combination of upper-bound rows and arbitrary combination
of equality rows with nonnegative coefficients in every
nonnegative variable, but a strictly negative combined
right-hand side. Seven systems use 76 exact Farkas leaves.
Numerical discovery is not used by the verifier.

Replay: `python3 verify-fixed.py`. This is exact integer
and rational arithmetic, not a Lean formalization of
surface topology.
