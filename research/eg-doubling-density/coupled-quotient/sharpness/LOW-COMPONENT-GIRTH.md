# Exact girth-dependent cubic fraction from minimality

Call a finite simple graph G **3-core-minimal** if it has minimum degree at
least three but no proper nonempty subgraph does. Consider such a graph
with girth at least g, where g>=3. Write n=|V(G)|, L for its degree-three
vertices, H for the remainder, and ell=|L|. Then

    ell >= 4(g-1)n/(5g-3).

Consequently, if an Erdős–Gyárfás counterexample is chosen lexicographically
minimally by (order,size) among triangle-free graphs, it has at least 8n/11
cubic vertices; in the bipartite class it has at least 20n/27. In these
classes a counterexample has girth at least five and six respectively
because it avoids C4. The class is closed under deleting vertices or edges,
which is all the minimality proof needs. The unrestricted result at g=3
recovers the elementary 2n/3 bound, not the separate improved additive bound.

## Proof and stability

Deleting an edge with both endpoints in H would leave minimum degree at
least three; hence H is independent. If H is empty, the conclusion is
immediate. Otherwise, for each component C of G[L], delete all of C. Every
other low vertex retains all neighbors. The remainder is nonempty since
it contains H, so some high vertex x must have residual degree at most two.
In particular, x has at least two neighbors u,v in C. A shortest u-v path
inside C together with u-x-v gives a simple cycle. Thus |C|>=g-1.

For a connected C, write beta(C)=|E(C)|-|V(C)|+1 (the cycle rank).
Its incidences into H number exactly |C|+2-2 beta(C), since
all vertices of C have degree three in G. Set E=sum_{x in H}(deg(x)-4).
Double-counting incidences and using H independent gives the exact identity

    (5g-3)ell - 4(g-1)n
       = (g-1)E
         + 2 sum_C (|C|-(g-1))
         + 2(g-1) sum_C beta(C).

All three terms are nonnegative. In particular, with D the left side,
there are at most D/(g-1) high vertices of degree >4, and at most gD/2
low vertices outside the minimum-size components (if H is nonempty):
for |C|>=g, use |C|<=g(|C|-(g-1)).

If |C|=g-1, the witnessing shortest path uses every vertex of C, so C
is precisely a path (no chord can shorten the endpoint distance).
Only the endpoints can share a neighbor in H: another pair would have
internal distance <g-2 and give a shorter cycle. There is a unique
common endpoint neighbor x, since two would create a C4 if g>=5.
For g=3 or 4, uniqueness does not follow from girth alone and is not
needed. For g>=5 this x must be the high vertex identified by deletion,
with exactly two neighbors in C, and hence has degree four. Every
other high vertex has at most one neighbor in C. In equality, H has
degree four throughout and every low component is such a path. For
g=6, if q_X and q_Y count those P5 components whose endpoints lie on the
respective bipartition sides, 4|H_X|=2q_X+5q_Y and
4|H_Y|=5q_X+2q_Y, so both q_X and q_Y are divisible by four.

## Sharpness even when any fixed finite dyadic prefix is forbidden

For every g>=3 and integer R>=g there are arbitrarily large 3-core-minimal
simple graphs attaining equality, with no cycle of length at most R
other than g. For even g, these can be chosen bipartite. Thus for a
non-dyadic g such as 5 or 6, neither a fixed prefix of cycle exclusions
nor minimality alone can improve this coefficient. This is not a full
counterexample; no assertion is made about dyadic cycles longer than R.

**Port graph.** A tile consists of a path on g-1 low vertices and one
high owner x joined to the two endpoints, forming an internal g-cycle.
Every low vertex has one unused degree-three socket; owner x has two
unused degree-four sockets. Use four tiles indexed modulo four, and
one distinct degree-four outside vertex (hub) for each of g-3 leftover
socket positions. Choose two path socket positions a,b; for even g
choose both in the color class opposite x, possible since g>=4.
Connect one owner's external edge to position a in the next tile;
these four edges are the designated cycle in the port quotient.
Connect its second edge to position b two tiles ahead. For every
remaining position, connect its four slots to its dedicated hub.
The resulting quotient Q, forgetting internal tile edges, is a
connected loopless multigraph (parallel edges are permitted). Each
edge has a known port at each endpoint. Coverings are required to
preserve the edge label and its two ports.

**High-girth cover with one cycle above the designated cycle.**
For any desired S, Q has a finite regular cover with no cycle of
length <=S, counting also parallel-edge 2-cycles. To see this, select
a spanning tree, assign independent free-group generators to oriented
non-tree edges and identity to tree edges, and then use a finite
quotient of the free group separating all reduced words of length
<=S from identity. Such a quotient is elementary: on the finite set
of reduced words of length <=S, extend the partial right action of
each generator to a permutation. Inverse permutations agree with the
inverse partial action. A short reduced word acts nontrivially as seen
from the empty word. Use right multiplication on the finite group
generated by these permutations, so nonidentity elements have no
fixed points. A nonempty cyclically nonbacktracking closed walk in Q
has nontrivial reduced generator word: if that word were trivial,
either the walk stayed in a tree, or adjacent inverse non-tree edges
would be separated by a closed walk in the tree, forcing backtracking.
Therefore the regular voltage cover has the required girth.

Let Delta be the maximum degree of Q. Choose S so large that
S/4 > 2 sum_{j=0}^R Delta^j. Above the four-edge designated cycle each
lifted orbit cycle then contains more than this many copies of any
one designated edge label. To merge two such orbits, choose an edge
u-v in the first and an edge w-z of the same label in the second,
oriented the same way, with endpoint sets at distance >R from each
other. Such an edge exists by the ball bound and because at most one
edge of that label meets any vertex. Delete u-v and w-z and add u-z
and w-v with the same label and ports. This preserves a covering and
merges the designated cycles. It creates no cycle of length <=R:
a cycle using one new edge requires an old path between distant
endpoint sets; a cycle using both either also requires such a path or
uses two old alternative paths between original endpoint pairs, each
of length at least R by the previous girth bound. Repeat. The number
of copies per surviving designated orbit only increases, so distant
choices remain available even after the girth guarantee drops to >R.
The final covering quotient has a single directed designated cycle
through all lifted tiles.

Expand every tile using its stored ports. No simple cycle of length
<=R using intertile edges can occur: projection into the covered
quotient would be a nonempty closed walk with distinct traversed
edges (each intertile edge has its own unique quotient edge), hence
would contain a simple cycle of length <=R. Internal cycles are
precisely the g-cycles. Even g gives a bipartite coloring inherited
from the template. Each tile contributes g-1 low vertices and one
owner, and there are g-3 hubs for every four tiles, yielding the
equality count exactly.

Finally, deleting any low vertex breaks the whole low path in the
3-core peeling process, since adjacent low vertices all had degree
three. Then its owner loses both endpoint neighbors, drops 4 to 2,
and its designated arc hits a low vertex of the successor tile.
That cascade wipes all tiles and then all hubs. Deleting any high
vertex hits a low vertex to start the same cascade. Every edge has
a low endpoint, so deleting any edge also starts it. Thus the
constructed graph is 3-core-minimal. Taking the initial cover girth
S arbitrarily large gives arbitrarily large examples.

## Reference and scope

Ducoffe and Dumitru, *Towards a more structured search for Erdős–Gyárfás
counter-examples*, arXiv:2609.28594v1, especially Lemma 3.2 and Proposition
3.4, establish the underlying deletion-minimality constraints and the
unrestricted 2n/3 bound before their different doubling argument.
https://arxiv.org/html/2609.28594v1
Targeted searches for the 8/11 and 20/27 ratios did not surface an exact
antecedent; no literature priority or Lean formalization is claimed.
