# A strict OCT1 obstruction by swapping the two color pairs

Let D={4,8,16,...}. Let N be the least order of a simple dyadic-free graph
of minimum degree at least 3. Let H be a connected simple dyadic-free
half-size pole of order h, with 2h≤N, distinct degree-two portals a,t,
all other vertices of degree ≥3, and no simple a–t path of length D−2.
Assume a,t are nonadjacent; necessarily they have no common neighbor.
Actual balanced articulation sides with nonadjacent portals satisfy
these conditions by Ducoffe–Dumitru, with N=2h+1 and the cap of length
two supplied by the original cut vertex.

Suppose a single edge e=zw not incident to a,t makes R=H−e connected
and bipartite. Assume z,w have the same color and a,t have the other
color. Then:

1. If E and T denote the path-length sets of R between a,t and z,w,
   respectively, then E+2 misses D, whereas both T and T+2 hit D.
   In particular T is not a subset of E. Thus this entire chamber
   is impossible whenever the low pairs are isospectral in R or a
   graph automorphism of R exchanges the two pairs.
2. Both old odd cycle lengths D−1 and D+1 occur through e, possibly
   for different powers; the two witnessed lengths are distinct.
3. The swapped pole H*=R+at is dyadic-free, with portals z,w and
   unchanged order. Its odd terminal-path set agrees exactly with
   that of H; its even set is T in place of E. Nonetheless H* cannot
   be a balanced articulation side with the new portals.
4. If a does not have both z,w as its neighbors, a length in D is
   realized by a z–w path of R through a. The same holds for t.
   If z,w have no common neighbor, there is also a length in D
   realized by a z–w path avoiding a, and likewise avoiding t.
   These are path-existence statements, not distinct-exponent claims.

## Normalization for cubic OCT1

No edge incident to a portal can bipartize a biconnected H: deleting
it leaves a connected bipartite graph of deficit ≤4 in which the
portal is a leaf. Prune the leaf to reach deficit ≤3 and apply the
bipartite repair; the graph still has at least two vertices, so a
forest cannot realize that deficit. If deleting a single edge not
incident to either portal renders H bipartite, both endpoints must
have degree three,
since otherwise R has min degree at least two and ≤3 total defects,
contradicting the earlier small bipartite repair. R is connected when H
is biconnected. In the result above it has exactly four degree-two
vertices a,t,z,w and all other degrees ≥3.

For a biconnected cubic pole (all nonports exactly degree three), let
ordinary z be an odd-cycle transversal; H−z is connected and bipartite.
Its three z-neighbors cannot all have the same color, since then H would
be bipartite and the two-defect bipartite repair supplies a smaller
counterexample. Call its unique minority neighbor w, and put z in the
color opposite its two majority neighbors. Then H−zw is bipartite and
z,w are in the same class. If w is a portal, H−zw has one portal of
degree one and total deficit four; pruning that leaf removes two units
and adds at most one to its other neighbor, so the nonempty 2-core
has ≤3. It is nonempty because the graph is connected with order ≥3
and deficit four, whereas a forest on ≥3 vertices has deficit ≥5.
This is impossible. Hence z,w are both ordinary, distinct from a,t.

In the resulting cubic R, let d_A,d_B be the counts of four low
vertices in the color classes. Counting edges on each side gives
3(|A|−|B|)=d_A−d_B. With d_A+d_B=4, necessarily d_A=d_B=2.
Since z,w are same-colored, a,t are both in the opposite class.
This proves applicability to every cubic biconnected OCT1 pole,
even if z is adjacent to one portal through a majority edge.

## Two strict repairs

**Four-leaf hub.** Add one fresh vertex c adjacent to a,t,z,w.
This is simple, has minimum degree three, and order h+1<N, since
in this chamber h≥4 and 2h≤N. Every forced dyadic cycle visits c
and gives a simple path in R between two distinct leaves, plus two
edges. If the leaves have opposite colors, the cycle is odd. If they
are a,t, the cycle is forbidden by the old S_H+2-miss. Thus there is a
z–w path in R of length D−2, giving an old odd cycle of length D−1
on restoring e.

**Same-color identification.** Identify z,w in R to a single vertex
(same-color, hence no loop); suppress any resulting duplicate edges.
They have at most one common neighbor by the absence of a C4.
The result is bipartite. The fused vertex has degree ≥3 (both originals
have degree two, and at most one neighbor is duplicated). Cap a,t by the
edge at, which is absent in R. This only creates a monochromatic edge;
a cycle using it is odd. If the one possible common neighbor is a,t,
then a and t do not both gain full degree from the cap, but only that
single neighbor can remain a degree-two defect. If it is neither a nor
t, its degree can likewise fall to two, and it is the only possible
defect. Thus either use the resulting graph directly or double at the
sole defect: order ≤2(h−1)−1<N in either case. A forced dyadic cycle
avoids the monochromatic cap edge and must pass through the fused vertex
with incident edges admitting distinct preimages, for otherwise the
same cycle would exist in R. This lifts to a simple z–w path of
the same length D in R. If the cycle uses the edge to the one common
neighbor, that edge can be assigned either preimage; this cannot
obstruct lifting (indeed it also supplies a cycle lift, so a dyadic
witness cannot need such an edge). Restoring zw gives the odd cycle D+1.

The same parity argument gives E⊆S_H and establishes the disjoint
hit/miss claim. A stronger path-level interpretation uses coloring:
every even a–t path in H stays in R; every odd one traverses zw.
Deleting zw from an odd a–t path leaves two vertex-disjoint R paths
pairing {a,t} with {z,w}, and adding at instead forms an odd z–w path
in H* of exactly the same length. This is reversible. All old cycles
of H* not in R use the monochromatic at edge and are odd. Thus its
terminal spectrum has exactly the original odd part and even part T.

## Through and avoid comparators

To force a path **through** a, delete a from R and put an edge between
its two former neighbors. The edge was absent because the neighbors
have the same color. Put zw back as a second monochromatic edge.
These two inserted edges are distinct unless both former neighbors are
z,w, the exceptional terminal triangle. Neighbors of a have their
original R degrees restored; restoring zw therefore leaves t alone
as a degree-two defect. The single-defect double after deleting a has
order 2h−3<N. A dyadic cycle must use both inserted edges (one alone
is odd and none were available in R). Cut it at zw and expand the
other edge through a, giving a simple z–w path of length D in R
which goes through a. This includes the case that a is itself adjacent
to one of z,w; expansion introduces only the deleted vertex.

To force a path **avoiding** a when z,w have no common neighbor, first
identify z,w in R, then delete a and put an edge between its two
distinct former neighbors in the quotient. Those neighbors stay
distinct by the no-common-neighbor clause, and the edge is again
monochromatic and new. The fused vertex already has degree four, and
the suppression restores all affected degrees. At most t remains
a defect. Double there or use directly: both sizes are <N. A
dyadic cycle must avoid the inserted edge; if it did not switch
preimages at the fused vertex it would already exist in R−a.
The switch therefore lifts to a simple z–w path of length D avoiding a.
The same arguments apply with a,t interchanged.

## Two-cut corollary in the cubic chamber

An adjacent 2-cut {u,v} of R cannot separate the same-color groups
{a,t} and {z,w} into different nontrivial components. In such a cut
both u,v are outside the four lows and have degree three, so after
accounting for uv both send exactly one edge into each component
(biconnectivity of R follows by the bipartite ≤3 repair, or by the
same argument as in the existing four-low core theorem). The component
containing a,t has total deficit exactly four, from the two low
portals and its two edge entrances counted with multiplicity.
As above, cubic degree balance forces its deficits split 2:2.
Both entrances must therefore land in the color opposite a,t,
making u,v same-colored, contradiction.

## Actual infinite control family, not dyadic-free witnesses

For each odd n≥9 let R have vertices A_i and B_i, i in Z/nZ, and
edges A_i B_j when i−j is 0,1,3, except remove A_2 B_2 and
A_(−2) B_(−2). These are subcubic bipartite biconnected C4-free
graphs: the six nonzero ordered differences of {0,1,3} are distinct
modulo n, and the edges of differences 1 and 3 alone form a spanning
cycle (index advance 2 modulo odd n). Exactly the indicated four
endpoints have degree two, and A_2,A_(−2) have no common neighbor.
The involution A_i↔B_(−i) exchanges low pairs.

Add the unique monochromatic edge B_2 B_(−2) to obtain an actual
biconnected OCT1 pole H; the new edge creates only odd cycles, so
H is still C4-free. But the six-edge path
A_2 B_1 A_1 B_0 A_0 B_(−3) A_(−2)
and its color-flipped mate are uniform across the family. Thus this
family explicitly fails the necessary balanced-side test at D=8;
it demonstrates a real graph class, not just an abstract equality
of spectra. It is not claimed that these graphs avoid longer powers.

Primary articulation baseline: Ducoffe–Dumitru, Theorem 2.3,
https://arxiv.org/html/2609.28594v1#S2 . Their Lemma 2.1 is the
separate original D+1 edge observation (includes triangles); the
D−1 result here is from the four-leaf hub and the S_H+2 miss.
