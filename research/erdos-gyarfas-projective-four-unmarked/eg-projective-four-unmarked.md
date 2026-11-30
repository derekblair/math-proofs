# Projective cubic maps with at most four vertices outside facial triangles

**Theorem.** Every finite connected simple cubic graph polyhedrally cellularly embedded in the real projective plane, with at most four vertices outside facial triangles, contains a simple cycle of length 4, 8, or 16.

Suppose the three cycle lengths are absent. Use the [facial-triangle contraction in PR #169](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md) to form a simple cubic polyhedral projective quotient \(H\). Mark each contracted triangle. At most four quotient vertices are unmarked. A simple \(l\)-cycle of \(H\) with \(u\) unmarked vertices lifts to all integral lengths from \(2l-u\) through \(3l-2u\).

Two faces sharing a vertex in a cubic polyhedral map share one edge, and their intersection is precisely that edge. Their union has a simple boundary of length equal to the sum of their lengths minus two, containing all vertices of the two faces. Also a \(d\)-face has \(d\) distinct neighbors.

## Quotient face restrictions

The permitted numbers of unmarked vertices on a quotient facial triangle, square, pentagon, hexagon and heptagon are, respectively,
\[
\{1\},\quad\{3\},\quad\{0,1,4\},\quad\{2,3\},\quad\{3,4\}.
\]
A facial triangle with no marks would be an original uncontracted facial triangle, so it is absent. These sets follow by checking the lifting intervals. A quotient 8-cycle always lifts to 16, so no two pentagons are adjacent. The quotient facial triangles are vertex-disjoint. Otherwise they would share an edge and produce a 4-cycle with at least two marks, which lifts to 8.

Write \(T,Q,P,B,S\) for the numbers of triangles, squares, pentagons, hexagons and heptagons of \(H\). The other faces are called long, of lengths \(d\ge9\). In particular \(T\le4\) and \(S\le4\), since each unmarked vertex is incident to three faces and every heptagon uses at least three. Euler gives
\[
P=6-3T-2Q+S+\sum_{\mathrm{long}}(d-6).
\]
The pentagons have no common edges, so their combined \(5P\) incidences must be supplied by their nonpentagonal neighbors.

## There are no squares

Two squares each use three unmarked vertices. If those sets were the same, the faces would share at least three vertices, impossible. Otherwise they share two unmarked vertices and their union is a 6-cycle with four unmarked vertices, which lifts to 8. Thus \(Q\le1\).

If there is a square, it intersects every hexagon and every heptagon in at least one unmarked vertex. Its union with a hexagon gives a quotient 8-cycle. Its union with a heptagon gives a 9-cycle with three or four unmarked vertices, which lifts to 16. Consequently \(B=S=0\). A triangle through one of the square's unmarked vertices would form a 5-cycle union boundary with three unmarked vertices, lifting to 8. Therefore \(T\le1\).

The pentagon incidence bound in this case is \(5P\le3T+4+\sum d\). Combining with Euler gives \(\sum_{\rm long}(4d-30)\le18T+14-30\). Each long face costs at least six. The sole possibility has \(T=1\) and no long faces. Then \(P=1\) and there are only three faces, too few for the square to have four distinct neighbors.

## At least two quotient triangles

A hexagon and pentagon cannot be adjacent. Their union would be a 9-cycle with at least two and at most four unmarked vertices, giving a 16-cycle. Thus with no squares,
\[
5P\le3T+7S+\sum_{\mathrm{long}}d,\qquad
\sum_{\mathrm{long}}(4d-30)\le18T+2S-30.
\]
Because \(S\le4\), this forces \(T\ge2\). A heptagon cannot meet a triangle because the union would be a quotient 8-cycle. A heptagon uses at least three of the at most four unmarked vertices, and the triangles use distinct unmarked vertices. Thus \(S=0\) now.

Call an unmarked vertex free if it lies outside the \(T\) quotient triangles. A pentagon with four unmarked vertices meets every triangle and gives a 6-cycle with four unmarked vertices, lifting to 8. A pentagon with zero unmarked vertices cannot be adjacent to a triangle, because their 6-cycle has one unmarked vertex and lifts to 16. The same applies if its only unmarked vertex lies on a triangle, by taking their forced adjacency. Therefore any pentagon adjacent to a triangle has exactly one unmarked vertex, which is free. At most one pentagon uses each free vertex because pentagons cannot be adjacent. Each pentagon touches at most two disjoint triangles along distinct nonconsecutive boundary edges. The triangle-to-pentagon incidence budget is therefore at most \(2(4-T)\). This improves the long-face cost to
\[
\sum_{\mathrm{long}}(4d-30)\le 15T+2(4-T)-30.
\]

A hexagon with two unmarked vertices cannot contain a triangle's unmarked vertex, since their union boundary has length seven and two unmarked vertices and lifts to 16. A hexagon with three unmarked vertices can meet at most one triangle. In fact, attaching two disjoint triangles along their respective edges to a hexagon gives a simple quotient 8-cycle. Thus every hexagon uses at least two free vertices.

## Eliminate the three possible triangle counts

- \(T=2\). The long-face budget is four, so there are no long faces and Euler gives \(P=0\). Every hexagon uses the same two free vertices, and at most two faces can contain both by polyhedrality. There are at most four faces in total, too few for any hexagon. With no hexagon there would be two faces and two vertices by Euler, impossible in a simple cubic graph.
- \(T=3\). There is at most one free vertex, so there is no hexagon. The long-face budget is 17. The long list is empty, a single \(d\in\{9,10,11\}\), or two lengths \((9,9)\) or \((9,10)\). The empty list gives a negative pentagon count. A single long face gives \(d-5\) total faces. The two pairs give eight and nine total faces respectively. In every nonempty case the largest face has too few potential neighbors.
- \(T=4\). There are no free vertices or hexagons. All three distinct neighbors of every triangle are long. There must be at least four long faces. Indeed, if there were exactly three, all four triangles would have those same neighbors. Pick two of those long faces. At a corner of each triangle, the two long faces meet on the external edge leaving that corner. The unique edge common to the two long faces has only two ends, and the four triangle corners are distinct. This is impossible. At the unmarked vertex of each triangle, its two other incident faces are distinct long faces. The long faces must therefore accommodate eight unmarked incidences. A 9-face can accommodate at most one and a 10-face at most three, by their lifting intervals. A longer face accommodates at most four. For every \(d\ge9\) this capacity is at most \(1+(4d-36)/2\). With long-face cost at most 30 and \(m\ge4\) long faces, the total capacity is at most \(15-2m\le7\), a contradiction.

Every possibility has been eliminated. The companion exact integer checker is /agent_notes/research/eg-projective-four-unmarked-check.js. This extends the [published draft's three-unmarked theorem](https://github.com/derekblair/math-proofs/blob/06acdb8f505ff0236956537e3eaa98f8469d2419/research/erdos-gyarfas-projective-at-most-three-unmarked/PROOF.md). The expansion argument and topology are written and require no external cubic census.


A literal control in /agent_notes/research/eg-projective-four-unmarked-literal.js starts from the dual of the six-vertex projective triangulation. Two rounds of triangle expansion give a 28-vertex cubic polyhedral projective map with exactly four vertices outside its eight facial triangles. Its 12-vertex quotient has a facial triangle and adjacent unmarked vertices. The checker validates edge and vertex links, Euler characteristic one, facial intersections, and explicit cycles of lengths 8 and 16. It finds no 4-cycle in this example.

