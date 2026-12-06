# A sharper order bound after contracting facial triangles

**Theorem.** Let \(G\) be a finite connected simple cubic graph polyhedrally cellularly embedded on a closed surface of Euler characteristic \(\chi\). Let \(u\) be the number of vertices outside the facial triangles. If \(G\) has no simple cycle of length 4, 8, or 16, then
\[
 |V(G)|\le 68u-90\chi.
\]
The earlier budget in the [three-unmarked packet](https://github.com/derekblair/math-proofs/blob/06acdb8f505ff0236956537e3eaa98f8469d2419/research/erdos-gyarfas-projective-at-most-three-unmarked/PROOF.md) gave \(178u-90\chi\).

## Face budget

Contract the disjoint facial triangles to marked vertices of the cubic polyhedral quotient \(H\), as in the [contraction lemma](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md). A simple quotient cycle of length \(l\) with \(j\) unmarked vertices lifts to all integer lengths in \([2l-j,3l-2j]\). A clean face is one whose vertices are all marked. Under the cycle exclusions, clean faces are pentagons or have length at least nine. Two adjacent clean pentagons would yield a fully marked quotient 8-cycle. If \(P\) counts clean pentagons, the incidence inequality \(5P\le\sum_f d_f\) over all other faces and Euler's identity \(P=6\chi+\sum_f(d_f-6)\) give
\[
 \sum_f(4d_f-30)\le-30\chi.
\]
Here and below these sums omit the clean pentagons. Since \(d-5=(2/3)(4d-30)+15-5d/3\) and \(|V(H)|=10\chi+2\sum_f(d_f-5)\), this yields
\[
 |V(H)|\le-30\chi+2\sum_{f\ \mathrm{dirty}}\max(0,15-5d_f/3).
\]

Allocate each positive dirty-face term \(\delta(d)=15-5d/3\) equally to that face's unmarked vertices. The allowed unmarked counts for dirty faces of lengths 3 through 8 are
\[
 \{1\},\ \{3\},\ \{1,4,5\},\ \{2,3,6\},\ \{3,4,5,7\},\ \{5,6,7\},
\]
respectively. These follow from the lifting intervals, and a length-three facial boundary with zero marks could not have survived the contraction. Quotient facial triangles are disjoint. Two meeting would give a simple 4-cycle with at least two marks.

At any quotient vertex there are three distinct incident faces, and each pair shares one edge through that vertex. Two adjacent faces have a simple union boundary containing all their vertices, of length equal to the sum minus two. The union of all three faces at a vertex also has a simple boundary, of length equal to their three lengths minus six. Of their vertex union exactly the common corner is removed from its boundary. Indeed their three pairwise shared edges are distinct and meet at that corner. The third disk glues to the union of the first two along two consecutive edges, and polyhedral face intersections exclude any further identifications.

## Unmarked vertices outside quotient triangles

There is at most one pentagon with exactly one unmarked vertex through a given unmarked vertex. Two would give a quotient 8-cycle with one unmarked vertex, lifting to 16. Likewise two incident squares would give a 6-cycle with four or five unmarked vertices, lifting to 8. If a square is present, a hexagon with two unmarked vertices cannot also be incident there. Their union would have length eight and at most four unmarked vertices, lifting to 16. The initial charge at a vertex outside facial triangles is thus at most
\[
 20/3+25/9+5/3=100/9
\]
if a square is present, and at most \(20/3+2(5/2)=35/3\) if there is no square. The terms cover a one-unmarked pentagon, a square if present, and the worst remaining positive incidence rates. There are only three incident positions.

## Unmarked vertices on quotient triangles

Let \(v\) lie on a quotient facial triangle. Its triangle assigns charge 10. A touching square would give a 5-cycle with three unmarked vertices, and a touching pentagon would give a 6-cycle with one, four, or five unmarked vertices. Both are forbidden. A hexagon at \(v\) must have exactly three unmarked vertices, because the other possibilities, two or six, yield a forbidden 7-cycle when the triangle and hexagon are joined. A heptagon at \(v\) must have five or seven unmarked vertices, since attaching the triangle gives a quotient 8-cycle and the three- and four-unmarked possibilities lift to 16.

There cannot be two hexagons at \(v\). With the triangle they give a simple 9-cycle whose unmarked count is three or four, according to whether the shared external edge of the hexagons has one or two unmarked endpoints. Both counts lift to 16. Nor can a hexagon and heptagon coexist at \(v\). With the triangle the boundary has length ten. If the heptagon has five unmarked vertices, the union boundary has five or six. If the heptagon has seven, the two endpoints of its shared edge with the hexagon are unmarked, and the union boundary has seven. All three cases lift to 16.

A touching octagon cannot have five unmarked vertices. Its union with the triangle would give a quotient 9-cycle with five unmarked vertices, lifting to 16. A hexagon and an octagon with six or seven unmarked vertices cannot coexist at \(v\). With the triangle their union boundary has length eleven. If the octagon uses \(a\in\{6,7\}\) unmarked vertices and its shared edge with the hexagon has \(b\in\{1,2\}\) unmarked endpoints, that boundary has \(a+2-b\in\{6,7,8\}\) unmarked vertices. All three counts lift to 16.

If there is no hexagon at \(v\), the charge is at most \(10+2(2/3)=34/3\). If there is a hexagon, the third face has length at least nine, so the charge is at most \(10+5/3=35/3\). Thus every unmarked vertex has charge at most \(35/3\). It follows that
\[
 |V(H)|\le (70/3)u-30\chi.
\]
Each marked quotient vertex represents three original vertices. Hence \(|V(G)|=3|V(H)|-2u\le68u-90\chi\), as asserted. The proof uses no restriction on edge-width or facial lengths.

The arithmetic control is /agent_notes/research/eg-marked-order-bound-check.js. The topology, local face unions, and incidence budget are written. This packet does not rely on an external cubic census.

