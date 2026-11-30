# Eight unmarked vertices and three quotient triangles

Every finite connected simple cubic graph with a polyhedral cellular
embedding in the projective plane and exactly eight vertices outside
facial triangles contains a simple cycle of length 4, 8, or 16 if its
facial-triangle quotient has exactly three facial triangles.

Assume otherwise. Use the [contraction and lift](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md)
and the structural facts also audited in this packet. A length d core
cycle with j U lifts [2d−j,3d−2j]; write (d,j). The three disjoint
quotient triangles each have one U. The five other U are free.
A facial pair meets along no more than one edge, and at a vertex
it must share that edge. Its union disk boundary includes every
vertex and has degree the sum minus two. Attaching two disjoint
face disks to a third likewise gives a simple boundary.

## Palette and budgets

A square uses three free U and cannot meet a triangle. It is unique
if present (two would share free U and give (6,4/5)). A heavy pentagon
(4/5 U) uses only free U, since its touching the triangle at any such
U would yield (6,4/5). It cannot neighbor any triangle: for P4,
any union has (6,4/5); P5 cannot share its UU edge with a triangle.
There is at most one heavy pentagon (two would share at least
three of five free U). Since no light pentagon can neighbor any
pentagon (the union C8 requires at least five U; an all-marked
edge on P4 is impossible and P5 has only UU edges), there are
no pentagon–pentagon edges. Let I count triangle–pentagon edges.
These all meet light one-U pentagons, using their free U and the
triangle's unique marked–marked edge, so I≤3 and each usable
free U supplies at most two such edges. A light pentagon never
meets a hexagon: their union is (9,j) with j≤4 and j≥2.

A hexagon uses two or three U; the sixth-U type could not contain
a triangle U ((7,6)) and there are only five free U. A two-U
hexagon uses only free U ((7,2) otherwise), and a three-U hexagon
cannot contain two triangle U (attaching both gives (8,3)).
Thus every hexagon uses at least two free U. At most one hexagon
contains any given triangle U (their union with that triangle is
a 9-cycle with 3/4 U, or they share at least three vertices).
Any two three-U hexagons meeting at U, or a three-U hexagon and
a two-U hexagon intersecting in exactly one U, yield a forbidden
(10,4/5), unless polyhedrality already excludes the intersection.
In particular there are at most two hexagons carrying triangle U;
their two free pairs must be disjoint. If a three-U hexagon with
triangle U uses free pair A, another hexagon meeting A must
use precisely A as its free set; otherwise their 10-cycle includes
at least four U.

A heptagon of 3/4 U uses only free U, by its union with a triangle
at U. A heptagon of five U contains at most two triangle U
(disjoint marked partners on the heptagon), so at least three
free U. No H7 exists: it has no marks and there are only five
free U. An H5 is unique because two would intersect in at least
two U, giving (12,8), or in too many vertices. Such a face
excludes any light pentagon through one of its free U by (10,5).
It excludes every B3 that intersects it in U (then either
at least three intersections or a forbidden (11,6/7)).
A B2 that meets H5 at U must have both U on it; a single
overlap would yield (11,6).

An octagon has 5,6 or 7 U. An R5 has only free U ((9,5)
otherwise), an R6 contains at most one triangle U (attach two
to get (10,6)), and an R7 has at most one triangle U by
its sole available mark, hence is impossible. In either
remaining case the octagon contains all five free U and
is unique. A 9-face has at most one U: j=6,7 would include
a triangle U and extend to (10,6/7); j=8 has just one
marked partner for at least three triangle U. A 10-face
has at most three U: j=4..7 gives C16, and j=8 has two
marks for at least three triangle U.

Let Q,P,B,S,R,m denote the numbers of squares, pentagons,
hexagons, heptagons, octagons and long faces (d≥9), and
E=Σlong(d−9). Euler gives \(P=-3-2Q+S+2R+3m+E\).
In the simple projective dual, keep only edges between its
triangle/pentagon side and the other faces. The edge count
is \(9+5P-2I\); the bipartite bound obtained from the sphere
double cover is twice the vertex count minus two. Thus
\[
 7m+3E\le4+8Q+2(I+B)-S-4R. \tag{1}
\]
The external face incidences at the three triangle U total
six; P,Q never supply any of them. A single long face can
supply at most three (once per vertex).

## One square

It contains three of the five free U. It excludes any octagon
by intersection in at least those three free U. An H3/H4
needs at least three free U outside Q (otherwise it meets Q
and gives a forbidden (9,j≤5)); there are only two. Any
H5 must meet the square, contain a triangle U, and have
6/7 U on the union boundary with Q (these faces have at least
one common U). Attach Q and the triangle to H5 along
separate edges, giving (10,6/7). Thus S=R=0.

Every B requires at least two U outside Q (Q+B union C8
otherwise contains at most four). A B3 containing a triangle
U cannot meet Q: adjoining Q and its triangle to B3 gives
(9,5), since it would share precisely one U with Q. Every
B therefore uses the same two outside-Q free U, so B≤2
and at most one B supplies a triangle U.

If all P are light, the square's two UU edges each need
a distinct long face of degree at least 10 (every B has
at most one square U). Thus m≥2,E≥2; (1) gives
\(7m+3E\le22\), forcing m=2,E=2, two 10-faces.
Their U cap six is less than four square-edge incidences
plus at least five external triangle-U incidences.

A heavy pentagon must be P4 with two Q-U and both the
outside free U (P5 would contain all three Q-U). Hence
it excludes every B, each meeting it at two free U
with (9,j≤5). The third free U on Q is the only support
of any light P meeting T; I≤2. The square still needs a
long neighbor of degree at least ten on its other UU edge.
Then E≥1 and \(7m+3E\le16\) give m≤1, insufficient with
no B,H,R furnishing external triangle-U incidence.

## No square, an octagon

Both R5/R6 contain all five free U, so any H or heavy P
would share at least three U with it. For R5, if β free U
are used by B then B≤β (each has two free U; each such U
has at most two remaining slots because it is on R5) and
\(I\le\min(3,2(5-\beta))\). Thus I+B≤6 and (1) gives
m≤1. R5 supplies no triangle U and B at most two, leaving
at least four of the six external incidences for long faces.

R6 forbids P1 at all free U by (11,6), so I=0. It has one
triangle U. Then B≤5 and (1) gives m≤1; two hexagons
supplying triangle U are necessary. Their two free pairs
are disjoint. Any other hexagon must use one of those
pairs (only one free vertex remains outside them), as
otherwise it meets a pair and yields (10,j≥4). At most two
faces use either pair, so B≤4. Equation (1) forces E=0
if m=1, and one 9-face cannot supply the remaining three
external triangle-U incidences.

## No square or octagon, no H5

For light pentagons, β free U on hexagons gives
\(I\le\min(3,2(5-\beta))\), \(B\le\lfloor3\beta/2\rfloor\),
and B≤2 for β=2 (a common free pair); for β=0 there is
no B. Thus I+B≤8, with equality only β=4,B=6,I=2.
For a heavy P4, I≤2, B≤5; if I>0 the sole omitted free U
lies on P1 and cannot lie on a hexagon, so B≤4 since
only two slots remain at each of its four U. Hence I+B≤6.
For heavy P5, I=0,B≤5. In particular always \(m≤2\)
by (1). With no H5, the only short faces supplying
triangle U are the B3, say k=0,1,2 of them.

If k=0, all three triangle U must be on both long faces
(impossible by their intersection limit). If k=1, both
long faces have at least two triangle U, so their degrees
are ≥10. By (1) this requires exact equality
\(7m+3E=20,\ I+B=8,\ S=0\). Thus β=4,B=6,I=2.
But the anchored B3 uses one free pair, and any other B
must use exactly it or the complementary pair in the
four free U used on hexagons. Hence B≤4. If k=2, those
anchors already use four disjoint free U; each other B
lies on one of their pairs (there is only one extra free
U). So B≤4,I≤2. Equation (1) forces E=0 if m=2,
and their combined U capacity two falls short of the
four external incidences not supplied by the anchors.
If m≤1, even a larger lone face has capacity three on
the triangle U, still insufficient.

## No square or octagon, with H5

Let h count the triangle U on H5. If h≤1, it contains at
least four free U and hence prevents any B3 by overlap,
so at least two triangle U need both long faces (m=2
and both d≥10). But \(7m+3E\le20-S<20\) by the same
I+B≤8 bound above.

Thus H5 contains two triangle U and three free U. Call
its free set A of size three, with remaining free pair O.
A B2 must use an internal pair in A or the pair O.
There can be at most three B2 in A (two remaining slots
at each vertex), and at most two on O (a shared pair).
If any B uses O, I=0 (H5 and B then block P1 at all
free U). Otherwise I≤3 and B≤3. The only possible
B3 is disjoint from H5 and necessarily uses O plus the
unique triangle U outside H5. These facts give I+B≤6
and hence \(7m+3E≤15\) from (1).

Without a B3, four external triangle-U incidences require
long faces. A lone face contributes at most three; with
two long faces the budget gives E=0 and capacity two.
With B3 present, I=0 and B≤5 give \(7m+3E≤13\).
There is at most one long face, and since H5 and the
anchor B3 supply exactly three incidences, this long
face must meet all three triangle U.

Each of the two triangles touching H5 at its U now needs
one more neighbor, which must be a hexagon or another
heptagon. It cannot be the anchor B3: any hexagon of
three U already containing one triangle U cannot meet a
second triangle (attach both to form (8,j≤4)). Nor can
it be a B2 in A, whose shared edge with H5 is UU: such a
B2 would share an MM edge with the triangle (it uses
only free U), meeting the triangle's H5 edge at a mark.
The two neighbors of the triangle at that corner would
share an external edge through that mark, contrary to
their unique UU edge. The only possible extra neighbors
are therefore a B2 on O or a four-U heptagon. A
three-U heptagon cannot meet any triangle because its
attached 8-cycle has at most four U. A four-U heptagon
must use O (it is entirely free and can meet H5 in
at most two U) and it can meet at most one triangle
(three marks supply at most one disjoint MM edge).
A B2 can also meet at most one triangle (attach two
to obtain (8,j≤4)). Thus the two extra neighbors would
require two distinct faces containing O, in addition
to B3 which already contains O. A pair lies on at most
two faces, contradiction.

This closes T=3. The other claims in this packet still
leave the exactly eight-unmarked T=1 and T=2 cases open.
The arguments are written, not Lean-formalized.
