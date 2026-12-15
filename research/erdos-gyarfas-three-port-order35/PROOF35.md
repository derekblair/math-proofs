# Closing the order-35 three-port arm obstruction
 
Let G be a simple bipartite graph with 35 vertices, exactly three vertices
of degree two in one color class (the ports), and degree three elsewhere.
That port color, denoted plus, has 18 vertices; the minus color has 17.
We show that G has a 4- or 8-cycle. This is a statement about this
particular degree sequence, not Erdős–Gyárfás in general.
 
Suppose neither length occurs, and fix a 6-cycle Q. The prior
[short-arm proof](../erdos-gyarfas-three-port-hex-localization/PROOF.md)
justifies these layer rules when Q and its immediate neighbors contain
no port. Label roots cyclically 0–5, with even roots plus. Let A_i be the
distinct layer-one neighbor of root i. Layer two has unique parents in
layer one, and its induced graph is a matching, only between adjacent
root groups. Every layer-three vertex has a unique layer-two parent.
Edges inside layer three can only join antipodal root groups. Layer one
either has no edge or a single edge between antipodal roots. In the
second case, the sole layer-two child of each endpoint of that edge is
isolated within layer two.
 
## Clean hexagon with no antipodal first-layer edge
 
The plus-class count through layer two is 12. Six cubic minus
layer-two vertices each have one parent and at most one matching edge.
Thus they produce at least six distinct plus children in layer three.
The plus class has size 18, so the layer-two matching has size six and
there are no further plus vertices. Each odd root group has exactly
two plus layer-three vertices, one per layer-two child.
 
Each minus layer-three child at an even root has one parent, must find
its other two neighbors in layer three, and hence meets both of the two
plus vertices at the antipodal odd root. Two minus children in one
even-root group would therefore create a 4-cycle. Each even-root
layer-two pair thus contains at least one port; all three do, exactly
one each. There is exactly one minus layer-three child z_i at each even
root i, descended from the nonport in that pair.
 
The minus count through layer three is 15, so there are two further
minus vertices. They are in layer four: their neighbors must be plus
and all plus vertices lie through layer three. Each plus layer-three
vertex needs precisely one layer-four neighbor after its parent and
its edge to the antipodal z_i. A layer-four vertex cannot meet both
plus vertices in one odd-root group (those share z_i, making a
4-cycle). Since each layer-four vertex is cubic, it meets one vertex
in each of the three odd-root groups.
 
Choose any even root i, its layer-two port p, and the layer-two minus
vertex B_j matched to p. Here j is adjacent to i. Let w_j be B_j's
plus layer-three child. The layer-four neighbor Y of w_j is adjacent
to a plus layer-three vertex w_{i+3} of the antipodal group. By
construction z_i is adjacent to w_{i+3}. Therefore the following
closed walk is a simple 8-cycle:
 
    z_i — w_{i+3} — Y — w_j — B_j — p — A_i — B_i — z_i,
 
where B_i is the nonport layer-two sibling of p. All vertices are
distinct by their layers or their distinct groups. Contradiction.
 
## Clean hexagon with one antipodal first-layer edge
 
Rotate/reverse labels to take the edge A_0 A_3. Both layers have five
children of each color in layer two. The minus layer-two vertices
give 10−e distinct plus layer-three vertices when the layer-two
matching has e edges. Thus e≥3 by the size-18 plus budget, and e≤4
because both ear-end children are isolated within layer two.
 
If e=3, all plus vertices are exhausted through layer three. The
ear-root-0 layer-two child has at least one minus layer-three child
z. The vertex z is cubic, has just one parent, and then needs two
neighbors in its antipodal plus layer-three group. There are only two,
both children of the one ear-root-3 layer-two minus vertex. Joining both
would give a 4-cycle. Hence e cannot be three.
 
For e=4 there are six plus layer-three vertices and just one more plus
vertex x. The four L2 matching edges must perfectly pair the two-child
groups 1–2 and 4–5, since the ear-end children are isolated and only
adjacent-root edges exist. Each pair's perfect matching is fixed up to
permuting siblings, with all port placements still enumerated.
 
Every minus child of the ear-root-0 L2 vertex still must use x: it has
one parent and at most one feasible horizontal neighbor, by the same
antipodal sibling argument. Thus x is in L4. If the ear-root-0 child
has two children, both attached to x, they form a 4-cycle with their
parent. It therefore has exactly one child z_0, and the parent is a port.
 
Let t be the number of plus L2 ports. We have t in {1,2,3}, and the plus
and minus layer-three counts are 6 and 6−t, respectively. There are t
further minus vertices beyond layer three. Their only possible
neighbors lie in plus L3 or at x (all earlier plus neighbors would
make their own distance at most three). Since their degree is three,
each has a plus L3 neighbor, so each is in L4. The exact remaining
freedom after the fixed prefix is a bipartite edge set between the
6−t minus L3 vertices plus the t minus L4 vertices, and the six plus
L3 vertices plus x, with the fixed edge z_0 x already present.
 
The source `suffix35.js` exhausts that finite suffix. It allows all
remaining port placements among the six plus L3 vertices and x, even
if more restrictive geometric rules would exclude some, then fills
the exact residual degrees. Adding an edge is refused exactly when
an existing simple path of length 3 or 7 would close a forbidden
cycle. All 55 placement seeds finish, in 1,333 DFS nodes and 5,699
cycle queries, with zero completions and no cap. This finite check
is for the displayed prefix, not an unrestricted search over
35-vertex graphs. No valid G with a clean hexagon is missed by this
model: its unique-parent layers, fixed matching up to sibling names,
and all possible remaining edges are represented.
 
## Finish by deleting ports and using the Moore bound
 
If G were free of both forbidden lengths, every hexagon would meet
the ports or their closed neighborhood. Delete the three ports and
their at most six minus neighbors. Choose any 11 remaining minus
vertices and keep the 15 nonport plus vertices. The resulting graph
has 26 vertices and 33 edges (the selected minus vertices keep degree
three). It is bipartite, simple, and contains no 4-, 6- or 8-cycle.
The [irregular Moore bound](https://doi.org/10.1007/S003730200002)
at girth 10 and mean degree 33/13 forces at least
808202/28561 > 26 vertices. Contradiction. The finite rational
comparison is included in `MooreArithmetic35.lean` with an
axiom-free Lean audit; the graph proof and suffix replay are not
Lean-verified.
 
Combining the previously excluded smaller orders, each nonsingleton
arm in the specified cubic h15 separator configuration has at least
37 vertices, so the three-nonsingleton-arm configuration has total
order at least 17+3·37=128. This is conditional on that configuration,
not a global bound for arbitrary counterexamples, and does not
exclude an arm of order 37.
 
Replay the independent suffix check with
`node suffix35.js | diff -u suffix35.log -`.
