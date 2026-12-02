# Geodesic collar at projective edge-width 15

Let G be a finite simple 3-connected cubic graph polyhedrally embedded
in the real projective plane, with edge-width exactly 15. Assume G
has no simple cycle of length 4, 8, 16, or 32. Fix any shortest
essential cycle C and number its 15 vertices cyclically.

A path P of j edges with distinct endpoints on C and interior
disjoint from C completes along the two arcs of C to two simple
cycles, provided P does not itself use an edge of C. Their mod-two
homology classes sum to the essential class of C. Thus one resulting
cycle is essential and the other contractible. Write d for the
length of the C arc used by the contractible cycle. Their lengths
are j+d and 15+j-d. The latter is at least 15, so d≤j.
For j≤7, d is automatically the shorter cyclic distance; for j=8,
d=8 would give a forbidden contractible 16-cycle. For j=1,
d≤1 would make P the existing C edge by simplicity, impossible.
This also proves C induced.

Excluding 4, 8, 16 and 32 in both expressions leaves these exact
arithmetic possibilities (not an assertion that each occurs):
```
j       2  3  4    5      6        7          8
d       -  3  1,2  1,2,5  1,3,4,6  2,3,4,5,7  1,2,3,4,5,6
```

Each vertex of C has one neighbor off C. Call these vertices N1.
The length-two exclusion makes all 15 neighbors distinct. An edge
within N1 spans seats at cyclic distance exactly 3, since joining
both seat spokes gives j=3. If some N1 vertex had two N1 neighbors,
their distinct offsets from its seat would be ±3. Their mutual
distance is 6, but the resulting four-edge path between their
seats permits only distance 1 or 2. Thus G[N1] is a matching.

A second-layer vertex w has at most two N1 neighbors. Any two of
its N1 neighbors span seats at distance 1 or 2, via their
four-edge outside chord. If there are three, their seats are
consecutive i,i+1,i+2: rotate one to zero; the other two belong
to {−2,−1,1,2}, and the only pairs at distance≤2 are {−2,−1},
{−1,1}, {1,2}. Let u_i denote the N1 neighbor of seat i.
The 5-cycle D consisting of the rim edge i–(i+1), the corresponding
two spokes, and u_i–w–u_(i+1) is contractible by the preceding
length rule. Its intersection with C is exactly that rim edge.
The rest of C is outside D's contractible disk because it is
disjoint from its boundary except at its endpoints and C is essential.
The spare edge of w also goes outside: the path w–u_(i+2)–(i+2)
does not meet the boundary again and ends outside. At the two
seats on D the third edges are the continuation of C. Thus
the only possible attachments of a strictly interior component
to D are u_i and u_(i+1). An interior component would contradict
3-connectivity. An interior chord would have to join those
same two spare vertices and would make a 4-cycle with their
two spokes and the rim edge. There is no such chord. Consequently
the disk is a face. The same reasoning with i+1,i+2 gives a
distinct pentagonal face, sharing the spoke at i+1 and the edge
u_(i+1)–w. A polyhedral embedding forbids two different faces
sharing two edges. This excludes three neighbors.

In particular a length-three outside chord gives an induced
contractible 6-cycle closed by three consecutive rim edges.
It is induced because a chord between rim seats is prohibited,
and a chord from either off-rim vertex to a different rim seat
would repeat an N1 neighbor. Its two endpoint seats have
no spare edge entering its disk (the remainder of C is exterior).
If neither internal rim seat sends its spare edge into that disk,
only the two N1 vertices can attach there. The same 3-connectivity
argument makes this disk a face.

## Scope and dependencies

This is an ambient local restriction, not a proof of the width-15
case, a closure of any of the partial C32 projection patterns,
or a counterexample. The essential/contractible split uses the
standard projective-plane mod-two cycle and sphere-cover facts;
see [Culus §3](https://arxiv.org/pdf/2610.26403). The accompanying
Lean module checks the arithmetic table and the cyclic-distance
obstruction, not the graph embedding or connectivity argument.
