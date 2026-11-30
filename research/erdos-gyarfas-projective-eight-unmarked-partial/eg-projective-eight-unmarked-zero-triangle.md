# Eight unmarked vertices and no quotient facial triangles

A finite connected simple cubic polyhedral map on the projective plane with eight vertices outside facial triangles has a 4-, 8-, or 16-cycle if its simultaneous facial-triangle quotient has no facial triangle. Assume the three cycles are absent. Mark the contracted vertices and write U for the eight others. The quotient is simple, cubic and polyhedral by the [contraction lemma](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md). A quotient cycle \((d,j)\) with length \(d\) and \(j\) U lifts to all lengths from \(2d-j\) to \(3d-2j\).

## Palette and counts

Allowed U counts for squares, pentagons, hexagons, heptagons and octagons are respectively \((3),(0,1,4,5),(2,3,6),(3,4,5,7),(5,6,7)\). These are the direct interval tests, since an all-U 8-cycle is itself a target. Two faces meeting at any vertex share one edge, and their union boundary loses no vertices and has length the sum minus two. Polyhedrality limits overlap to two vertices, and a pair of vertices lies on at most two faces.

Write \(Q,P,B,S,R,m\) for the face counts through the octagons and the number of long faces. Let \(h_4,h_5\) count the heavy pentagons with four or five U, and \(B_2,B_3,B_6\) the hexagon subtypes. Call zero- and one-U pentagons light. No light pentagon meets any pentagon or hexagon by the two-face interval and shared-edge tests. Two squares cannot overlap on U, since their 6-cycle would have four or five U. As a square has just one mark, they cannot meet along a mark–mark edge either. Thus \(Q\le2\).

Let \(a,b\) count pentagon–pentagon and pentagon–hexagon edges and set \(C=\sum_{\mathrm{long}}(4d-30)\). Euler and pentagon incidences give
\[
P=6-2Q+S+2R+\sum_{\rm long}(d-6),\qquad
C\le14Q+2S-2R-30+2a+b.
\]
There is at most one six-U hexagon. If it exists, it excludes five-U pentagons and any four-U pentagon uses both U outside that hexagon, so \(h_4\le2\). Without a six-U hexagon, \(h_5\le2\) because the complements of distinct five-U pentagons are disjoint triples. Any two-U hexagon is disjoint from all pentagons. A three-U hexagon neighboring a four-U pentagon shares one U and uses two outside. One neighboring a five-U pentagon shares two U and uses one outside. Distinct three-U hexagons are U-disjoint: shared U would make their 10-cycle have four or five U. Thus the numbers of three-U hexagon neighbors at a four- or five-U pentagon are at most two and three respectively. A square and five-U pentagon must be U-disjoint, since a common edge would be U–U and give \((7,6)\); thus \(Q=1\) implies \(h_5\le1\). A square shares either zero or two U with a four-U pentagon, again by \((7,6)\).

## At most one square

Use \(2a\le h(h-1)\) and \(b\le \min(2h_4+3h_5,h B_3)+B_6h_4\), where \(h=h_4+h_5\). Unmarked face incidences are at most 24, so
\[
4h_4+5h_5+2B_2+3B_3+6B_6+3Q+3S+5R\le24.
\]
The exact small integer check gives the respective upper bounds \(0,-18,4,-6\) for \(C\) at \((Q,B_6)=(0,0),(0,1),(1,0),(1,1)\). Thus no long face occurs. For \(Q=0\), the only nonnegative profile has six four-U pentagons and no other short incidences, so \(P=6,F=6\). For \(Q=1\), there are no heptagons or octagons on the surviving profiles. The five possible relaxed rows \((h_4,h_5,B_3,B_2)\) are
\[
(3,1,1,0),(4,0,1,0),(4,0,1,1),(4,1,0,0),(5,0,0,0).
\]
Euler gives \(P=4\), excluding the last two. One hexagon would have only five potential neighbors. In the two-hexagon row the two-U hexagon cannot meet the square. Their 8-cycle on meeting would have at most four U, and an all-mark shared edge is impossible for the square. Hence that hexagon lacks a sixth neighbor too.

For the \(Q=0\) equality profile, all faces are pentagons and there are ten vertices, two marked. The simple dual triangulation is \(K_6\). Choose a dual vertex \(*\) and cyclically label the other five vertices by indices modulo five in its link. The five dual faces at \(*\) are \(A_i=\{*,i,i+1\}\). The remaining five triangles use exactly one consecutive pair each, since there are five consecutive edges, each needing one further incidence, and any three of the five cyclic labels contain a consecutive pair. The five possible triangles of that kind are \(B_i=\{i,i+1,i+3\}\), so they all occur. The resulting primal adjacency contains \(A_iA_{i+1},A_iB_i,B_iB_{i+2}\), with subscripts modulo five. The cycle \(A_0,A_1,B_1,B_4,B_2,B_0\) and its rotations give a 6-cycle through every vertex. A 6-cycle through a marked vertex uses one or two marks and lifts to 8. This is a direct argument for the equality profile.

## Two squares

The two square U sets are disjoint and leave a pair \(O\). There is no octagon. A five-U octagon must avoid both squares by their 10-cycle on intersection. A six-U octagon may share at most one with each square, and a seven-U one at most two with each, both too few even with \(O\). There is no five-U pentagon. Each four-U pentagon uses either two U each from both squares (double type), or two from one square and both of \(O\) (single type). At most two can use the pair \(O\). Each uses one U–U edge per incident square, and there are four such edges in total, so at most three heavy pentagons occur and \(a\le3\).

Let \(c\) count square–pentagon edges. At each square, the two U–U edges each include a different outer U adjacent to its mark. A heavy pentagon on such an edge makes its outer U unavailable for a light pentagon, since light pentagons cannot meet heavy ones. The light square contacts use U–mark edges, so heavy and light contacts together are at most two on each square. Thus \(c\le4\).

A two-U hexagon must use \(O\). A three-U hexagon uses at least one of \(O\) and at most one from either square. If it uses just one of \(O\), it excludes any two-U hexagon by \((10,4)\); if it uses both, it permits at most one two-U face on the same pair and no other three-U hexagon. If a six-U hexagon occurs, it uses exactly two U from each square and both of \(O\). It excludes a two-U hexagon by \((10,6)\); any three-U hexagon must use both U outside it, since \((10,7)\) is forbidden, and there is at most one. Thus always \(B\le2\).

Retain the edges of the simple dual from squares and pentagons to the other faces. Its sphere double cover gives the bipartite density bound \(e\le2v-2\) on the projective plane. Internal edges are exactly the \(a+c\) edges, so \(3P\le-6+2B+2S+2m+2(a+c)\). Combining with Euler gives
\[
7m+3\lambda\le -12+2B-S+2(a+c)\le6,\qquad
\lambda=\sum_{\mathrm{long}}(d-9).
\]
Hence \(m=0\), \(P=2+S\), and \(F=4+2S+B\).

Only four- and five-U heptagons are possible. A three-U one would need to avoid both squares; a seven-U one would share at least three U with one. A four-U heptagon takes both of \(O\) and one U from each square. Thus at most two occur. There is at most one five-U heptagon, since two would share exactly two U and give \((12,8)\). Every heptagon avoids light pentagon neighbors by their 10-cycle test. If a six-U hexagon occurs, it excludes four-U heptagons by \((11,8)\) and five-U ones by excessive overlap. Hence \(S=0,F\le6\), already too few for any hexagon. In what follows there is no six-U hexagon.

If a five-U heptagon takes one of \(O\), it takes two U from each square. Then both heavy pentagon types are excluded: a double type shares at least one U from each square, and a single type shares the \(O\) vertex and at least one square U. Either intersection gives a forbidden 10-cycle or exceeds two. Thus all pentagons are light and all heptagons have at most \(1+B+S\le6\) possible neighbors.

If a five-U heptagon takes both of \(O\), any three-U hexagon is impossible, since it would meet the heptagon and give \((11,6)\) or \((11,7)\). There is at most one two-U hexagon, sharing \(O\). If \(S=1\), this leaves \(F\le7\). Otherwise there is precisely one four-U heptagon, which also contains \(O\), so there is no two-U hexagon and no third heptagon. Each member of \(O\) has just its two heptagon incidences and no possible third face. It lies on no square or long face, no light pentagon may meet these heptagons, and no single-type heavy pentagon may be the third face containing \(O\).

With no five-U heptagon, consider \(S=0,1,2\). At zero, \(F\le6\) rules out any hexagon and then \(F=4\) rules out a square. At one, its heptagon requires \(B=2\) to have at least seven other faces. A two-U hexagon cannot be among the two: its pair is already used by the heptagon, and any three-U hexagon meeting its pair must contain that pair, which would then lie on three faces. The two three-U hexagons use one of \(O\) each and are disjoint on U. Each member of \(O\) then has just its heptagon and hexagon incidences. No square, long face, other hexagon or heptagon can supply its third incidence. A light pentagon cannot supply it because it would meet a hexagon. A heavy one would be of single type, use both of \(O\), and meet each of the two hexagons there. It would then need two further U in one square avoiding both hexagons. Each square already uses two distinct U on the two hexagons, so this is impossible.

At \(S=2\), both heptagons contain \(O\), which precludes a two-U hexagon and any single-type heavy pentagon. The two \(O\) vertices each need a third face, which cannot be a light pentagon (it would meet a heptagon). They must lie on distinct three-U hexagons. These hexagons use one square U from each square. Each intersects each heptagon in exactly two U, including its member of \(O\), because one intersection would give \((11,6)\). The heptagons' four chosen square U are distinct since they share the pair \(O\). Thus the hexagons use exactly these four square U, saturating both selected square vertices on each square at three incidences. A double-type heavy pentagon cannot then pick two U from either square. All pentagons are light, and each heptagon has only \(1+B+S=5\) possible neighbors, a contradiction.

This exhausts the zero-triangle case. The coefficient and relaxed profile checks are in eg-projective-eight-unmarked-zero-triangle-check.js. No external graph census is used.

