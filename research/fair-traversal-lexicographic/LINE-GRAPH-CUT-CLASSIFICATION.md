# Fair minimum-size fibers on even-regular line graphs

Let F be connected and simple with minimum degree at least three.
Suppose its line graph G is regular of even degree 2m, and let H be
any regular simple graph on m vertices. If H has positive degree,
then G[H] has a fair Hamiltonian-cycle distribution **exactly when
G has no two-edge cut**. If H is edgeless, it always has one.

This combines the [high-minimum-degree result](OVERLAPPING-STARS.md),
the [cubic criterion](CUBIC-CYCLE-SPACE.md), and the
[mixed cubic/odd-degree criterion](MIXED-CUBIC-ROOTS.md). There is no Lean
proof, and the degree-two-root case is not classified here.

## Why the criterion depends only on the line-graph cut

A line vertex representing a root edge uv has degree d(u)+d(v)−2.
If this degree is constant then connectedness forces the root degrees
to alternate along paths. Therefore F is regular or bipartite
biregular. When the minimum degree is three and the line degree is
even, the options are a cubic root or a (3,k)-biregular root with odd
k≥5. The construction in each case needs and suffices for a
bridgeless root. When the minimum degree is at least four,
the overlapping-star theorem gives fairness unconditionally.

For a partition of the edges of F, put s_v and t_v for the numbers
of incident root edges of each color at v. The corresponding cut in
the line graph has size exactly sum_v s_v t_v: adjacent root edges
share a unique endpoint. If the cut has size two and every root degree
is at least three, there must be exactly one mixed vertex, of degree
three, with incident colors split 1–2. The uniquely colored edge at
that vertex is a bridge: a path bypassing it to the other-color side
would have to change color at a second mixed vertex. Conversely, a
bridge with a degree-three endpoint gives a two-edge line cut by
separating all edges on its degree-three side from the bridge and
the other side. In the cubic or mixed cubic cases every bridge has a
degree-three endpoint. At minimum degree at least four a mixed
vertex contributes at least three, and all cuts in a connected
even-regular graph are nonempty and even.

For completeness the cut obstruction is independent of the construction.
If the positive fiber degree is δ, fairness assigns each product edge
probability 2/(2m²+δ). A two-edge base cut expands to 2m² product edges,
so its expected crossing count would be 4m²/(2m²+δ)<2, impossible for
a spanning cycle. With edgeless fibers, use an Euler tour of G and
independent uniform singleton port assignments.

## A bridgeless degree-two-root boundary example

The minimum-degree-three assumption cannot be replaced by two
in the assertion that a bridgeless root suffices. Take a six-cycle
of hubs and give alternating edges multiplicities three and one.
Subdivide every edge, giving each of the twelve edges its own
subdivision vertex. The resulting root is simple, bridgeless and
(2,4)-biregular. Its line graph is 4-regular. The eight line vertices
at a pair of triple-linked hubs have just two edges to the other
line vertices, corresponding to the two thin external links.
The product with H=K₂ cannot be fair by the preceding cut test.

Run `python3 line_graph_cut_control.py` to verify the cut formula
on all edge partitions of two bridgeless cubic examples and a cubic
bridge fixture, and the literal degree-two-root boundary example.
The controls check these finite cases; the proof above gives the
general statement under the stated minimum-degree assumption.
