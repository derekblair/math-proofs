# Induced reduction for a three-port arm

Fix any forbidden set of cycle lengths, in particular all powers of two,
or the finite set {4,8,16}. An arm is a finite simple bipartite graph with
three degree-two vertices on one bipartition side and all other vertices
cubic. A cap of a connected arm G is the cubic bipartite graph H obtained
by adding a vertex z opposite the ports and joining z to all three.

**Reduction.** If an arm avoids the forbidden lengths, it contains an
induced connected arm avoiding them whose cap has no nontrivial edge cut
of size at most three. In fact every minimum-order avoiding arm has this
property. Thus it suffices to examine cubic bipartite caps H with these
edge-connectivity properties and one marked vertex z, looking for a
forbidden cycle of H not through z. The cap need not itself avoid the
forbidden lengths.

## Balance and two elementary extractions

For a bipartite graph J of maximum degree three, write
D(A)=sum_{a in A}(3-deg_J(a)), and likewise for B. Then
3(|A|-|B|)=D(A)-D(B), also on every connected component. In a disconnected
arm, each component has a multiple of three ports, so one component is
an arm and any others may be discarded.

An opposite two-pole is a connected graph with exactly two degree-two
vertices, one on each side, and all others cubic. It contains a strictly
smaller induced arm. If the terminals are adjacent, delete both. Their
other neighbors, one on each side, are distinct and become the new
degree-two vertices. They must lie in the same component, since a
component with a single deficit violates the balance identity. Retain
that component and repeat while the two terminals are adjacent. The
size decreases by at least two each time and the two new terminals
always exist. When the terminals are not adjacent, delete either one.
Its two distinct neighbors and the old other terminal now form three
distinct deficits of size one, on the same side. Balance puts all
three in one component, which is the required induced arm.

A connected nonsingleton graph with total deficit three all on one
side likewise contains an induced arm. If its deficits are three
distinct ones, it is an arm. The only alternative is a degree-one
vertex (deficit two) and one other deficit on the same side: degree
zero is impossible in a connected nonsingleton. Delete that leaf. Its
neighbor on the other side becomes a degree-two vertex, yielding an
opposite two-pole, to which the preceding paragraph applies.

## The cap reduction

In a connected cubic bipartite graph H, the deficits of an induced
shore S sum to the number k of edge crossings. A one-edge cut is
impossible because deficit difference plus or minus one is not
divisible by three. Therefore for k<=3 each shore is connected: two
components of a shore would contribute at least two crossings each.

Let H be the cap of an avoiding connected arm G. For a nontrivial
cut of at most three edges take the shore S not containing z; for a
nontrivial cut both shores have at least two vertices. S is a proper
subset of V(G). If k=2, balance forces deficit one on each side; this
is the two-pole case. If k=3, balance puts the entire deficit on one
side, and the second extraction applies. The resulting arm is a
strictly smaller induced subgraph of G and still avoids every chosen
length. Iteration proves the reduction; no new edges were used in
the retained arm. Equivalently the cap is cyclically 4-edge-connected:
in a cubic graph a tree shore with k<=3 must be a singleton, since a
connected tree shore of size s has 3s-2(s-1)=s+2 crossings.

In particular the cap is 3-vertex-connected. A cut vertex of a cubic
graph forces a bridge, which is impossible here. If deletion of x,y
disconnects H, each component has at least three edges to {x,y}.
There are at most six such edges, so there are exactly two components
and x,y are nonadjacent. Each component meets both x,y: otherwise
it receives all three edges of one and the other component all three
of the other, contradicting connectedness of H. A component has
therefore two neighbors among the edges from one of x,y and one
from the other. Add to its shore the one of x,y incident to two of
its edges. This produces a two-edge cut, contradiction. Thus the
underlying arm of a minimum avoiding cap is itself 2-vertex-connected.

## Localized squares

If the forbidden set includes 4, a minimum avoiding cap has at most
two 4-cycles. Every such cycle uses the hub z, and corresponds to
two ports with a common neighbor other than z. There is at most one
such neighbor per pair because the underlying arm has no 4-cycle.
If all three pairs have a common neighbor, then either all three
neighbors are the same x (two coincidences force the third), or all
three are distinct. In the first case z, x and the three ports induce
K(2,3), a proper three-edge-cut shore. Its complement is a
nonsingleton: if the complement were one vertex it would also join
all three ports, making a square with x in the arm. In the distinct
case the three neighbors and three ports form a hexagon, and adding
z creates a seven-vertex three-edge-cut shore. Again its complement
is nonempty, since the three neighbor vertices still need one
incident edge each, and if it were one vertex that vertex would meet
all three neighbors. Two neighbors share one of the ports, forming a
square through that remaining vertex within the arm. Both cases
therefore yield nontrivial three-edge cuts in the cap, impossible.

## Optional 4-cut refinement

Let G be a minimum-order avoiding arm for a forbidden set containing
4, and z the hub. Consider a four-edge-cut shore S of its cap, not
containing z, with |S|>2. S is connected, since two components of a
shore would need at least three crossings each. Total deficit four
forces two units on each side by balance. If one vertex carried two
units, it would be a leaf. Deleting it leaves a connected
nonsingleton with all three deficits on the opposite side, contradicting
minimality by the extraction above. Thus S has four distinct
degree-two ports, two on each side.

Its port-induced graph is a matching. Otherwise a port u is adjacent
to both opposite-side ports v,w. Remove u,v,w. The other neighbors of
v and w are distinct: equality creates a 4-cycle with u,v,w. Together
with the remaining port they give a total of three deficits on the
side of u, counting multiplicities if a neighbor was itself the
remaining port. Every component of the remaining graph has at least
one deficit (it is connected to the removed set in S), and hence
the remaining graph is connected by balance. It is not a singleton,
since it contains both distinct neighbors. The extraction above
gives a smaller avoiding arm, contradiction.

One may remove any adjacent opposite pair of ports in the resulting
four-pole. Their other neighbors become the replacements; matching
ensures they were not old ports, and they are in opposite sides.
Every component meets the removed pair and therefore has a deficit.
With two deficits on each side overall, each component is balanced
in its deficit counts. If disconnected, there are two opposite
two-poles; either gives a smaller arm, contradicting minimum order.
The resulting connected four-pole remains in the original arm, so
its port-induced graph is again a matching by the previous argument.
Iterating leaves a connected induced four-pole whose ports are
independent. This does not rule out such residual four-poles or
prove the main conjecture.

All statements above are elementary structural reductions, not a
claim of literature priority or a Lean formalization.
