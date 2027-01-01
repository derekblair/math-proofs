# Tight R47 protected wings at order 62

This note strengthens the two-anchor transfer for the remaining
order-62 branch of the K4-free Erdős #151 problem. It does not close
order 62 or order 61. The scalar consequences are checked separately in
Counts.lean; the graph argument below is prose.

Let G be K4-free on 62 vertices with maximum degree at most 12 and no
ambient-free 13-set. A set is ambient-free when it contains neither a
G-triangle nor an edge of G belonging to no G-triangle. Let F be an
edge-minimal triangle-Ramsey subgraph of G, so every nonisolated vertex
of F has F-degree at least 8 and every F edge lies in a triangle of F.

Use any adjacent two-anchor deletion of at most 15 vertices, counting
the anchors b and v in the deleted set D. For each anchor keep the
other anchor and an independent anti-neighbor pair in its respective
neighborhood. The anti-neighbors at b are selected from
N_F(b) excluding v and N_G(v), and vice versa, so each pair survives
the opposite deletion. Truncate a larger remaining set arbitrarily
to 47 while keeping all four anti-neighbors. An ambient-free 11-set
of this residual would extend by b and v to an ambient-free 13-set:
the retained wing at each anchor is independent, both wing edges
belong to F and so are not ambient lone, and no vertex retained in
the residual is adjacent to both anchors.

Write Q for the induced graph on residual R of size 47. The previously
established noncolorable R47 branch of ThroughEleven supplies an
ambient-free 11-set if Q is triangle-Ramsey. Otherwise take any good
edge 2-coloring of Q, i.e. neither color contains a triangle. Augment
each color by inserting all residual ambient lone edges. The two
resulting graphs are triangle-free and both have independence number
at most 10, since an independent 11-set in either would be ambient-free.
Each augmented graph has minimum degree at least 6: if a vertex has
degree at most 5, it has at least 41 nonneighbors. Use Angeltveit's
[R(3,10) ≤ 41, Theorem 1](https://doi.org/10.37236/12936) on them
and add the vertex.

Fix a protected vertex x in the anti-neighbor pair at b. Set
f = d_F(x) and c = |N_G(b) intersect N_G(x)|. All c common neighbors
were erased in forming R, since each belongs to N_G(b) but is
adjacent to x, while the retained subset of N_G(b) is independent.
The anchor b itself is another erased neighbor of x. Thus
d_Q(x) ≤ 11-c. Its residual ambient lone degree l is at most 12-f.
The sum of its two augmented degrees equals d_Q(x)+l and is ≥12.
Therefore f+c ≤ 11. This conclusion is independent of support size
and applies to **every selectable** x, not to an anti-neighbor that
cannot sit in an independent anti-neighbor pair. In particular, an
F-wing of ambient codegree ≥4 that can be selected resolves the cut.
An F-wing of ambient codegree 3 can survive only at f=8, and one of
ambient codegree 2 only at f≤9. It suffices to check one wing on
one side of any feasible pair deletion.

When f+c=11, all inequalities used above are equalities: x loses
exactly 1+c G-neighbors, Q-degree is 11-c, all 12-f permitted lone
neighbors are present, and the augmented degrees are (6,6) in
every good coloring. Let W consist of the nonlone residual neighbors
of x. Every edge xw on these neighbors is unflippable in a good
coloring; otherwise flipping drops one augmented degree to 5.
For each such edge, unflippability gives a triangle xwu in Q with
xw the unique edge of its color. All edges of this triangle are
nonlone even in G, so u also belongs to W. Direct the witness link
edge from w to u. The two star edges have opposite colors, and the
same link edge cannot witness both directions: its own color must
equal the destination star color. Each vertex of W has one outgoing
witness. A directed cycle therefore exists; it is even and has
length at least 4 (no digons). In particular when (f,c)=(8,3), W
has just four vertices, so the induced ambient graph on W must be
a C4 (any extra diagonal is forbidden by K4-freeness of G). When
(f,c)=(9,2), W has six vertices, requiring C4 or C6.

If furthermore (f,c)=(8,3), the wing bx has F-codegree 3 and the
F-link of x is cubic, all four remaining F-neighbors of x are W:
the four lost neighbors are b and exactly its three F-link
neighbors. If the C4 required on W lies in F, we get a contradiction.
Each of those three erased link neighbors needs two edges into W,
since they have no edges among each other by triangle-freeness of
the F-link. But the four surviving vertices already have two
cycle edges apiece, and so admit at most four such edges in total.
The additional requirement on the C4 is automatic when the F-link
of x is ambient-induced, but it is not automatic in general.
