# The eight-unmarked projective case with at least five quotient triangles

Assume a finite connected simple cubic projective-plane map is polyhedral and has exactly eight vertices outside its facial triangles. Contract its facial triangles as in [PR #169](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md). If the quotient has at least five facial triangles, the original map has a 4-, 8-, or 16-cycle.

Assume those cycles are absent. A quotient cycle of length \(d\) with \(j\) unmarked vertices (U) lifts to every integer from \(2d-j\) through \(3d-2j\). Write \(T\) for quotient triangles, \(f=8-T\) for U not on them, \(Q,P,B,S,R\) for the square, pentagon, hexagon, heptagon, octagon counts, and \(m\) for the number of long faces of degree at least nine. Let \(I\) count triangle–pentagon edges, and \(\lambda=\sum_{\rm long}(d-9)\).

The quotient triangles are disjoint and each has one U. If a face of length \(d\) contains \(j\) U, at least \(j-f\) of its U lie on triangles. Each such triangle attaches along a U–mark edge and the attachments are vertex-disjoint. Thus \(j-f\le d-j\). Each attached triangle adds one edge to the boundary without changing its U count. When a face contains two or more such U, any chosen two of the associated triangles can be added simultaneously.

For \(f\le3\) the square needs three free U, every pentagon is light (zero or one U), an octagon is impossible, and every hexagon needs at least two free U. Those claims follow from the two-face lifting tests in the seven-unmarked proof, or the contact bound for octagons: five U must all be free, and six or seven U violate the contact bound. A three-U hexagon contains at most one triangle U. Two three-U hexagons are U-disjoint because otherwise they give a 10-cycle with four or five U. A two-U hexagon meeting a three-U one must use a pair contained in it. Heptagons require at least three free U. Two light pentagons cannot meet and a light pentagon cannot meet any hexagon, by their 8- and 9-cycle boundaries. A triangle–pentagon edge is on the triangle's sole mark–mark edge and the pentagon needs a free U. This gives \(I\le T\) and at most two such edges per free U not on a hexagon. In particular a pentagon cannot supply a second face incident to a triangle's U.

Use Euler and the bipartite density bound in the projective dual, taking triangles and pentagons in the same part:
\[
\begin{aligned}
P&=6-3T-2Q+S+3m+\lambda,\\
3P&\le -T+2Q+2B+2S+2m+2I-2,\\
7m&\le 8T-20+8Q+2B-S+2I.
\end{aligned}
\]
There are no octagons or heavy pentagons in these identities. For each long face other than a six-U 9-face the U cap is at most \(1+2(d-9)\). Indeed length 9 otherwise has at most one U, length 10 at most three, length 11 at most five, and length 12 at most seven by the contact inequality and cycle intervals. Larger degrees satisfy the cap automatically. A six-U 9-face is possible only if \(f=3\), and then it uses all three free U and three triangle U. At most one can occur, by the common-vertex restriction. It is excluded by any square, via the two-face boundary \((11,7)\) or \((11,8)\), and also by any heptagon using all three free U, by intersection in three vertices.

## Six or more triangles

Here \(Q=S=0\). If \(B>0\), all hexagons use both free U, so \(T=6,B\le2,I=0\), and each hexagon meets at most one triangle. Otherwise attaching two triangles to that hexagon gives an 8-cycle with at most four U. The long-face bound gives \(m\le4\). In the quotient, each pair of long faces can occur together at at most two triangle corners, namely the endpoints of their common edge. If \(J\) is the triangle–hexagon incidence, this yields \(3T-2(I+J)\le m(m-1)\), because a triangle with \(x\) short neighbors contributes at least \(3-2x\) long-neighbor pairs. Here the left side is at least 14 and the right side at most 12.

If \(B=0\), then \(I\le\min(T,2f)\), the same corner bound holds with \(J=0\), and all \(2T\) external triangle-U incidences are on long faces. The elementary integer bounds give the following maxima for long U incidences \(m+2\lambda\):
\[
\begin{array}{c|c|c}
T & \text{possible }m\text{ after corner and dual bounds} & m+2\lambda\text{ at most}\\
6&4,5&8\\
7&5&7\\
8&6&6
\end{array}
\]
For \(T=6\), \(m=4\) gives \(P\le2,\lambda\le2\), and \(m=5\) gives \(P\le3,\lambda=0\). For \(T=7\), \(P\le1,\lambda\le1\). For \(T=8\), \(P=0,\lambda=0\). Each maximum is below \(2T\).

## Five triangles and one square

The square contains all three free U. It excludes hexagons by two-face 8-cycles with at most four U and excludes heptagons by shared free U. Thus all ten external triangle-U incidences need long faces. Each light pentagon neighboring a triangle contains a distinct free U for each distinct such pentagon. That free U already lies on the square and pentagon and must also lie on a long face. Hence the long faces need at least \(10+\lceil I/2\rceil\) U incidences.

The dual gives \(m\le5\), and \(m\le2\) is impossible because two long faces cannot both contain all five triangle U. A large 9-face is excluded by the square. When \(m=5\), \(P\le5,\lambda\le1\), so total long U capacity is at most seven. When \(m=4\), \(P\le4,\lambda\le3\); to reach capacity ten requires \(P=4,I=5\), whence at least three extra free incidences are required.

For \(m=3\), each long face contains at least three triangle U: any of the five missing from it must lie on both of the other two, which share at most two. Thus its length is at least ten. The dual gives \(P\le3,\lambda\le5\), leaving the degree lists \((10,10,10),(10,10,11),(10,10,12),(10,11,11)\). The first has insufficient U capacity. The second has \(P=2,I\ge3\) and capacity 11, below the at least 12 required. The third has \(F=12\), too few to support the 12-face. In the last list \(F=12\), so each 11-face must neighbor all five triangles. But the unique common edge of the two 11-faces can supply at most two triangle corners.

## Five triangles and no square

Every heptagon uses all three free U, so \(S\le1\). If there is a five-U heptagon it also contains two triangle U. It excludes three-U hexagons: the shared U count is either too high or their 11-cycle has six U. It excludes light pentagons through its free U by a 10-cycle with five U, so \(I=0\). The remaining free incidences allow at most three hexagons. The long-face bound gives \(m\le3\), and at least three triangle U need two long faces each, forcing \(m=3\). Then \(P\le2,\lambda\le1\). No large 9-face survives the heptagon, so the capacity is at most five, less than the eight needed.

Otherwise no heptagon supplies a triangle U. At most one hexagon does so, since two such would both use two of the three free U and would have to be U-disjoint. If \(B=0\) then \(I\le5\). If \(B>0\), either two free U appear on hexagons, giving \(I\le2,B\le2\), or all three do, giving \(I=0,B\le4\). Thus \(m\le4\), and at least four triangle U need two long faces each, so \(m\ge3\).

If \(B=0,S=1\), there is no large 9-face. For \(m=3\) the bounds give \(P\le3,\lambda\le2\), and for \(m=4\) they give \(P\le4,\lambda=0\). Both have capacity below ten. If \(B=0,S=0,m=4\), \(P\le3,\lambda=0\), so all long faces have length nine. At most one is large, and the triangle-U capacity is at most six. If \(B=0,S=0,m=3\), every long face needs at least three triangle U by the common-pair argument above. Here \(P=\lambda\le3\). With no 9-face there are three 10-faces, with capacity nine. With a large 9-face the other two lengths are \((10,10)\) or \((10,11)\). The first again gives at most nine triangle U incidences. The latter gives \(P=3,F=11\), precluding the 11-face.

If \(B>0,m=4\), the bound on \(I+B\) forces \(S=0,I+B=4\). Then \(P=3,\lambda=0\), and at most one large 9-face gives at most six triangle U incidences, below nine. Finally, if \(B>0,m=3\), each long face must contain at least two of the four or more triangle U not supplied by hexagons. Thus any 9-face must be large. The dual gives \(3P\le7+2S\), and \(P=S+\lambda\), so \(\lambda\le2\). The lengths must be \((9,10,10)\), with exactly one large 9-face. Its all-free U set forces \(S=0\). The nine triangle-U slots require a hexagon to supply one triangle incidence, and \(P=2\) forces \(I+B=4\). If only two free U occur on hexagons, there are two hexagons using that same pair, which the large 9-face also contains. If all three free U occur, there are four hexagons demanding at least eight free incidences, but the 9-face has already used one of each, leaving only six. Both are impossible.

This closes the eight-unmarked cases with at least five quotient triangles. The other eight-unmarked cases remain open in this packet.

The exact long-palette and incidence budget controls are in eg-projective-eight-unmarked-five-triangles-check.js. Other packets in this run close T=0 and T=4 without a graph census.

