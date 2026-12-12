# Diameter-four mixed hubs, exclusion at order at least 45

Let G be a finite simple graph of diameter at most four, with one vertex of
degree four, one of degree five, and all others cubic. Here we prove that if
its order is at least 45, it contains a C4 or a C8. The proof at 45 uses an
exhaustive exact C++ replay; the larger orders are excluded analytically.
Triangles and adjacency of the hubs are allowed. The complete mixed-hub theorem follows by adding the order-43 and order-41 continuations in N43-PROOF.md and N41-ENUMERATION.md and invoking the published [Theorem 5.1](https://arxiv.org/html/2609.28594v1#S5) for order at most 40. In particular every graph in scope has a dyadic cycle, and at order greater than 40 it has a C4 or C8. The smaller-order published computation is not part of this replay.

Assume neither cycle exists. Let h4,h5 be the hubs and W the complement of
the union of their closed radius-2 balls. If nonadjacent, the two balls have
sizes at most 13 and 16 (an exceptional vertex at depth2 does not enlarge
the bound), and radius-4 diameter gives intersection. Their external cut is
at most 16+20=36: ordinary vertices at each ball's depth2 have at most two
available slots, and an exceptional vertex in one ball has no edge leaving
the union. If the hubs have distance 4, their midpoint accounts for four
budgeted slots across the balls but can have at most one actual outside
neighbor, so the bound is 33 and |W| >= n−28. If distance 3, the two
internal geodesic vertices occur in both balls and each saves one slot in
its depth2 ball, so the bound is 34 and |W| >= n−27. If distance 2, both
hubs and their midpoint belong to the intersection, giving |W| >= n−26
and cut at most 36. For adjacent hubs, the union of their closed radius-1
balls contains at most seven ordinary vertices (each has at least one
hub neighbor). There are at most fourteen further vertices in the union
of radius-2 balls, each with an edge towards that radius-1 union. Thus the
combined ball size is at most 23, and its external cut is at most 28.
These bounds give W nonempty and a vertex of W with two W neighbors if
n>=45: otherwise the cut has at least 2|W| edges.

Root at x in W. Write a_i for the number of edges wholly at depth i, b_i
for the sum, over depth-i vertices, of the number of parents minus one.
Only cubic vertices occur through depth2. The depth3 degree excess t is
0,1,2,3, according to whether neither, h4 (weight 1), h5 (weight 2), or both
are at depth3. Counting slots across layers gives
  n + 14a1 + 6a2 + 2a3 + 10b2 + 4b3 + b4 = 46+t.
In particular n<=49 and handshake gives odd n. A missing term cannot
be negative.

For n49, each W root has both hubs depth3 and a perfect tree through
depth4. If y is a W neighbor of x, any hub in y's first cone is at distance
2 from y, impossible. For all other hubs, a length-three path from y at
x-depth1 to x-depth3 requires a horizontal step, absent on these layers
of x. So y sees no hub at depth3, impossible.

For n47, t>=1. A vertex with exactly one depth3 hub has no horizontals
and no b3. A W neighbor can see no depth3 hub of x at distance3, and can
see the other hub at distance3 only if its three-step route follows a
parent chain to x-depth4. Both W neighbors cannot do this: different
first branches would give two 4-edge x-to-hub paths disjoint off their
endpoints and hence an 8-cycle. If both hubs are at depth3, take a root
x with two W neighbors y,z. Both hubs must lie in the third cone since
y,z are not within two of the hubs. A length-three route from y or z to
either hub requires a horizontal at depth3 linking its own cone to the
third. There is at most one horizontal, hence at least one of y,z has
neither hub at depth3. This contradicts t>=1.

At n45, if any x has t=0 use it; all three of its neighbors belong to W
by the triangle inequality. Otherwise choose x in W with y,z in W
and label y,z as branches 0,1. The exact deficit is 1+t<=4. Therefore
a1=a2=b2=0. If b3>0 then t=3, b3=1, no horizontal and no rim surplus.
Both depth3 hubs must have all their parent paths in branch 2 (a route
via y or z puts the hub at distance2, impossible). No length-three
route from y or z to either hub is possible without a horizontal:
the only possible layer changes are +1,+1,0. This gives t=0 at y
and z, contradicting selection in this case. Thus b3=0.

The base tree through depth3 is the cubic rooted tree, with vertex IDs
0; 1–3; 4–9; 10–21, with parents grouped in natural order. Depth3 hubs
must be in branch 2 (or absent). Enumerate 2a3+b4=1+t. Each depth4
merge has exactly two parents: parents in different first cones create
C8, and parents under the same depth2 vertex create C4; each first cone
has only two depth2 vertices. Thus each merge is an unordered pair of
depth3 parent labels in the same cone under different depth2 vertices.
Enumerate multisets of such pairs, not merely sets. Distinct merge
vertices are generated even when their parent pair repeats; an invalid
C4 is then rejected by ordinary path checks. Depth3 horizontals are
enumerated as sets of pairs. Any missing rim child slot is filled by a
separate vertex. The position of both hubs is explicitly labelled by
their unequal degrees, and any remaining hub positions are all tested.
No condition that the hubs be nonadjacent is used in the code.

Normalize the ordered depth3 hub positions and the two sorted pair
lists under the complete rooted-tree relabellings fixing branch 2
and preserving the set of branches 0,1; this is a genuinely invariant
change of labels, including both x selection cases. Fixed two-neighbor
W membership is evaluated in the base, and in the t>0 case both y,z
must have t>0. Exact distance <=3 from a first neighbor to a hub is
already decided in the base, since any path involving a new rim edge
must first reach x-depth4, taking at least three steps before that edge.
All short base cycles through such a W vertex are sound pruning: a C6
at a W root forces b3>=1 because a1=a2=b2=0 there, and hence t>=3.
Indeed its two arms' first two vertices lie at respective increasing
depths (no horizontal at depth1 or second parent at depth2); their
common endpoint must be at depth3 (horizontal at depth2 absent and
unique depth1 parent). A base C6 is found by testing simple length5
paths to that root after one edge.

Only rim-rim edges remain unknown. Admit an edge iff it forms no simple
C4/C8 with current edges (search length3/7 paths before insertion).
Residual degree slots impose exact counts. When a pair of vertices is
at base distance >4 and the sum of their minimum base distances to
the rim is >=3, every eventual path of length <=4 uses exactly one
rim edge; a positive disjunction of all such eligible edges is
required. Otherwise no distance pruning is imposed; all distances
are tested at complete degree assignments. Each propagation rule
is forced by exact degrees or a single surviving positive choice.
Each branch selects the first used edge from a nonempty positive
requirement list (or an unfilled degree incidence list), forbidding
earlier choices in later children. Thus every completion is covered.
The replay closes all seven nontrivial patches, 110 labelled position
rows, 74,290 search states, and no completions even before the terminal
diameter check. These counts do not represent graph isomorphism classes.
