# Isolation of the second-contraction exceptional triangles

Use the preceding two facial-triangle contractions, marking newly contracted
two-mark triangular cores as supermarks. Assume the original simple cubic
polyhedral projective map has no 4-, 8- or 16-cycle. The only possible
facial triangle in the second core has two supermarks and one ordinary
vertex. Its route through each supermark uses both marked ports, yielding
the exceptional lifted interval [9,15].

## Disjointness and an exact third contraction

Every supermark belongs to at most one such triangle. Its two marked
ports are fixed, so an exceptional triangle through it must use its two
fixed neighboring vertices; in a simple graph this specifies the triangle
completely. Any two distinct facial triangles meeting at an ordinary
vertex of a cubic embedding must share an edge, which would also give
a common supermark. Thus all remaining facial triangles in the second
core are vertex-disjoint.

Contract them simultaneously into third marks. No new parallel edge
can arise. If two edges joined two contracted triangular faces, in the
second core the two connecting edges and one internal edge of each
triangle form a simple 4-cycle. It uses at least one supermark in each
triangle, because each exceptional triangle has only one ordinary
vertex. Each of these supermarks uses its ordinary port on the exit edge
and a marked port on the internal edge; its original route interval is
[2,6]. With s supermarks on the 4-cycle we have 2<=s<=4 and the total
lift interval [4+2s,4+6s] contains 16. If two edges joined a contracted
triangle to one other vertex in the second core, they form a triangle
using one internal edge and hence at least one supermark from the
contracted triangle. This supermark uses its ordinary port, so by the
second-core triangle classification it cannot be the exceptional
[9,15] pattern: it lifts to C8 or C16. Loops cannot appear because
a triangle has no other internal edges in a simple graph. The quotient
remains simple, cubic and polyhedrally cellular by the same face
contraction argument as in the first two rounds. A surviving boundary
has length at least four before the contraction, loses at most half its
edges, and cannot give a two-edge boundary since the resulting edges
would be parallel. Facial intersections at an identified vertex are
covered by the surviving common external edge.

## Literal original port intervals and separation

Each third mark expands to an original 15-vertex gadget comprising two
7-vertex supermark gadgets and one ordinary vertex. Its three exit
ports are:
- X and Y, the ordinary ports from the two supermark gadgets;
- Z, the remaining ordinary vertex.

Internally the two supermarks connect by one edge between marked ports.
Their other marked ports each connect to Z by an edge. Exhaustive
simple-path enumeration in this explicit 15-vertex graph gives all
internal route lengths [5,14] between X and Y, and [3,14] between X,Z
or Y,Z. Its internal simple cycle lengths are 3, 5, 6, 7, and 9 through
15; in particular no C16 is wholly internal (indeed it has only 15
vertices). It follows that an exterior simple original path between two
gadget ports, internally disjoint from the gadget, forces a C16 if its
length lies in [2,11] for X,Y and [2,13] for X,Z or Y,Z.

For more general cycles in the third core, add the independent internal
route intervals to the base core length. The complete list of local port
types is O=[0,0] (ordinary), M=[1,2] (first-round mark), S=[2,6] or
[3,6] (supermark), and E=[3,14] or [5,14] (third mark). Choices in
different gadgets are independent and concatenating simple routes on
a simple base cycle gives a simple original cycle. The sum is an
interval with no missing integers. The executable checks every
multiset of these six types for each length 3 through 10.

The separation bounds also follow analytically. If [L,U] is the total
interval on a length-d core cycle, every port interval [a,b] has b>=2a,
with additional slack b-2a>=4 for an E, and >=8 for a short E.
Thus U>=2L-d+4 whenever there is an E, and >=2L-d+8 if one E is short.
When d<=6 (any E) or d<=10 (a short E), both estimates yield
U>=2L-2. Also U>=d+14>=17. If L<=16 we obtain 16. If 17<=L<=32 we
obtain 32. If L>=33, the first bound gives U>=64 and the trivial
L<=6d<=60 gives 64. In the d<=5 subcase L<=30, so 64 is not needed.

* Every simple third-core cycle of length 3--5 containing a third mark
  lifts to C16 or C32.
* At length 6 exactly four relaxed multisets do not lift to C16 or C32.
  All four lift to C64. This is why a no-C64 hypothesis is necessary
  for the next separation statement as proved by interval tests.
* If the original graph also has no 32- or 64-cycle, every third-core
  simple cycle meeting a third mark has length at least seven. Any such
  cycle using the third mark's Z port has length at least eleven.
  Therefore through the two face angles containing Z the facial
  lengths are at least eleven, and through the remaining angle the
  facial length is at least seven.

To see the distinction is genuine for local reasoning, join six
disjoint copies of the 15-vertex gadget in a plain ring via their
X,Y ports, leaving their six Z ports open. Any simple cycle is internal
to one gadget or traverses all six inter-gadget edges (its chosen
inter-gadget edges have even incidence at each vertex of a plain ring).
The latter lengths are exactly [36,90]; no cycle in the patch has
length 4, 8, 16 or 32, but C64 occurs. This is an open-port local patch,
not an asserted closed cubic projective counterexample.

This packet provides a disjointness and isolation theorem for the
exceptional type, not elimination of all such types, nor a general
resolution of the Erdős–Gyárfás conjecture. Run the Python verifier
with ordinary assertions enabled.
