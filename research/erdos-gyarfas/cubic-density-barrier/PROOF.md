# Finite-local barrier to a linear cubic-density improvement

For every integer t>=3 and every finite cycle cutoff R>=4 there
is a connected finite simple graph G with the following properties:
- Minimum degree 3, maximum degree 4. High vertices independent,
  every cubic vertex has a cubic neighbor.
- No proper subgraph of minimum degree 3.
- The two-high-neighbor auxiliary graph M of Ducoffe–Dumitru
  (arXiv:2609.28594, Lemma 3.5) is simple and 2-degenerate.
- Each cycle of G of length <=R is a triangle. M has no cycle of
  length <=R/2.
- The cubic fraction is (2t+2)/(3t+2); t is arbitrary.

Thus the one-scale degeneracy conclusion plus deletion-minimality,
all the auxiliary weighted local incidence information of these
graphs, and any fixed finite dyadic-cycle cutoff do not in themselves
imply a linear gain over 2/3. The construction is NOT known to
avoid longer dyadic cycles or every equal-dyadic-length subdivision
in the whole G (cf. Theorem 3.8 of the paper). It is not an
Erdos–Gyarfas counterexample.

## Base, cover and augmentation

Take high sites h_1,...,h_t. Place two distinct midpoint vertices on
two 2-edge channels from h_i to h_(i+1) for each i<t. Also place
two 3-edge channels from h_t to h_1, with distinct new internal
vertices (four in total), called end arms at their respective high
ends. This is a connected simple graph U with high degree four and
other degree two. Take a connected finite cover of U of girth >2R.
All names below refer to site types in this cover.

At each lift of h_i, i<t, join the two incident midpoint vertices
along the forward channels by a pair edge. At each lift of either
end site h_1,h_t, also join its two incident end arms by a pair edge.
Every non-high vertex is in exactly one pair and all pair endpoints
have a unique common high. This gives precisely the advertised
degrees, and distinct vertices/edges. If the cover has s sheets the
counts are h=st, l2=2s(t-1), l1=4s, l0=0 and l=s(2t+2).

Each pair edge has an associated 3-edge triangle: the corresponding
two-edge path in the cover via its high center, plus the pair edge.
These triangles are edge-disjoint; they may share a high center.
If a simple cycle has length <=R, replace its pair edges by their
two-edge paths. The resulting closed walk uses at most 2R covering
edges counting multiplicity, so its support is a forest. Every
edge in a closed walk supported in a forest is used an even number
of times, by the cut formed on removing that edge. In mod-two edge
sets the original cycle is therefore the sum of the associated
triangles for its pair edges. Since the triangles are edge-disjoint,
a nonempty collection with more than one gives either a disconnected
edge set or a vertex of degree >=4. A simple cycle must be exactly
one triangle.

The auxiliary M keeps only the two-edge channels between consecutive
high layers and suppresses their midpoints. Repeated edges would
give a 4-cycle in the high-girth cover, hence cannot occur. Assign
each high its original base index. Each has at most two neighbors
in a lower layer and none in its own layer, giving 2-degeneracy.
A cycle of M of length q yields a cycle of the cover of length 2q.

## Deletion-minimality

In any subgraph of minimum degree 3, including a cubic vertex
forces all its original neighbors and incident edges. Thus omission
of a vertex forces all adjacent cubic vertices to be omitted.
If a paired cubic vertex is omitted then its mate is omitted, and
their common high center also must be omitted, having at most two
neighbors left. Consequently omission of any vertex forces at
least one high vertex to be omitted.

On the lifted high sites the forcing moves for omissions go
backwards on every 2-edge channel (remove h_(i+1) to remove the
midpoint, its mate, and finally h_i), and in either direction on
each 3-edge end channel (remove a high, remove its local arm, then
the other arm on that channel, then that arm's mate, then the high
at the opposite end). These moves are strongly connected: the
base directed channel graph is strongly connected, all its arcs
lift as bijections of equally sized fibers, and its underlying
undirected lifted graph is connected. In detail, to reverse one
lifted arc x->y, take a directed return base path from the base of
y to the base of x; traversing the arc and return path acts by a
finite permutation on the fiber of x. From y, following the return
path then going sufficiently many times around that directed
base loop reaches x (because the permutation has finite order).
Thus all lifted arcs are reversible in reachability. It follows
that a nonempty subgraph of minimum degree 3 omits no vertex.
It omits no edge either, since every edge has a cubic endpoint.

## Finite-cover existence without an oracle

Fix a spanning tree of U. Assign an independent free generator to
each oriented nontree edge (inversely in the reverse direction)
and identity to tree edges. Each nontrivial cyclically nonbacktracking
closed walk in U represents a nontrivial free word (the standard
spanning-tree free basis for a graph), of length at most the walk
length. To separate all nonempty reduced words of length <=2R in
a single finite quotient of the free group, use its finite word ball
of radius 2R. For each free generator, extend the partial right
translation on the ball (where product remains in the ball) to a
permutation of the ball, matching unused sources to unused targets.
Any reduced word of length <=2R sends the empty word to that
literal word under these permutations, since its prefixes stay in
the ball and the inverse partial moves agree as well. Thus none
is the identity in the finite permutation group they generate.
Use this finite group as the fiber, with those generator voltages
acting regularly by multiplication. Every short nontrivial base
closed walk has a nonidentity voltage and hence no fixed point in
the fiber. The cover is connected because the nontree edges'
fundamental loops generate the voltage group. Projection of a simple
cycle in a graph cover is cyclically nonbacktracking (by local
bijections); thus the cover has girth >2R.

## Quantitative triangle-free lane and attribution

Let p count edges between two L2 vertices (cubic vertices with two
high neighbors) in any deletion-minimal C4-free graph of the paper's
form. An L2 vertex has exactly one cubic neighbor, so
l2-2p <= 2l1+3l0. Together with 4h<=2l2+l1, this gives
12h<=5l+2p-2l0 and in particular 17l>=12n-2p. In a triangle-free
minimal graph p=0: the two vertices of such a pair, if they did not
share a high neighbor of degree four, could be deleted while
leaving all surviving vertices of degree at least three. In
particular the cubic fraction in this triangle-free case is
at least 12/17. The shared unique high degree-four center
restriction itself is already established by Bisch:
https://ajbisch.github.io/papers/erdos-gyarfas.html

The input reduction and published +1 general bound are
Ducoffe–Dumitru: https://arxiv.org/html/2609.28594v1 .
No priority or unrestricted linear improvement is asserted.

## Weighted windows beyond one-scale doubling

Mark a turn of M through high vertex h when the two corresponding
midpoint cubics of its incident M-edges are paired at center h.
Along a simple M-cycle of length t, two adjacent turns cannot both
be marked: their shared midpoint has at most one cubic neighbor,
while the two distinct turns would require two different such
neighbors. Thus the marked turns occupy disjoint pairs of
successive M-edges. Expand every edge of the simple M-cycle to its
literal 2-edge path in G; subdivision vertices are distinct and
separate from the original high vertices. At each selected marked
turn, replace the subpath a–u–h–v–b by a–u–v–b, using the actual
pair edge. Disjointness of the selected turns means that shortening
deletes exactly one distinct high vertex per turn and never alters
or repeats any remaining vertex. Consequently, if there are k marked
turns, one obtains simple G-cycles of every length in [2t−k, 2t]
by selecting 0, 1, ..., k of them. In particular, if 2t is above a
power of two 2^r by at most k, the original graph has that dyadic
length. This is an additional global restriction, not an argument
that an admissible decorated M must have such a window.

The finite-local barrier controls tests of bounded graph-cycle
length, not arbitrary topology or all possible structural closure
rules. No finite fixture is asserted to be a counterexample.
Lean independently checks the elementary degree charge and length
implications; the graph-cover, degree-forcing and cycle-lift
arguments above are written proofs, not whole-graph Lean theorems.

Independent small witnesses use four cyclic covers, only for cutoff
R=5. Run python3 finite_control.py to check actual base-cover girth,
all short graph cycles, degree profiles, 2-degeneracy of the reconstructed
auxiliary graph, and deletion propagation by testing the entire 3-core
after each possible vertex deletion. Run lean DensityArithmetic.lean
with Lean 4.27.0 to check the separate arithmetic lemmas.
