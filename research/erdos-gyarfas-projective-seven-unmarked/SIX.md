# Six unmarked vertices in a cubic projective map

**Theorem.** Every finite connected simple cubic graph polyhedrally
cellularly embedded in the real projective plane with at most six
vertices outside its facial triangles contains a simple cycle of
length 4, 8 or 16.

Assume otherwise. The [companion five-unmarked result](FIVE.md) reduces this
to exactly six unmarked vertices. The [companion triangle-heavy
lemma](HEAVY.md) closes the case of at least four quotient facial triangles.
This proof closes all other cases. We use the pinned
[surface-independent contraction lemma](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md)
to shrink the original facial triangles to marked vertices of a
simple cubic polyhedral quotient. A simple quotient cycle of length
d with j unmarked vertices (U) lifts every original length in
[2d−j,3d−2j]. Thus a surviving quotient C8 needs at least five U
(not necessarily all six).

## Geometry and incidence

The raw allowed U counts of face lengths 3 through 11 are
\[
(1,3), (3), (0,1,4,5), (2,3,6), (3,4,5),
(5,6), (0,1,6), (0,1,2,3), (0,1,2,3,4,5).
\]
The all-U triangle is impossible as a face (its original boundary
would be an original facial triangle already contracted). Distinct
facial triangles are disjoint: two meeting would give a quotient
C4 with at most two U, which lifts C8. Call U outside the quotient
facial triangles free.

Two distinct faces meeting at a vertex in a cubic polyhedral map
share just one edge. Their union is a disk with a simple boundary
of length the sum minus two, retaining every vertex. At a cubic
corner, the three incident faces have pairwise intersections exactly
the incident edges. Their union is a disk, of boundary length the
sum minus six, losing from its boundary only the common corner
among the vertices of the three faces. Two disjoint facial disks
attached to a third face along disjoint edges likewise give a disk,
with boundary length the sum minus four. These observations follow
by gluing disks along an edge or along two consecutive edges;
polyhedrality precludes extra identifications. A pair of vertices
is contained in at most two faces: if there are two, their common
edge must join that pair. In particular a d-face has d distinct
neighboring faces. Finally, two faces' total U counts sum to at most
eight, since there are six U globally and at most two in common.

Let T,Q,P,B,S,R count triangles, squares, pentagons, hexagons,
heptagons and octagons. The remaining m faces have lengths d≥9.
Let a count pentagon–pentagon edges, b pentagon–hexagon edges,
and I triangle–pentagon edges. Euler and the pentagon incidence
inequality give
\[
P=6-3T-2Q+S+2R+\sum_{\rm long}(d-6),
\qquad
C:=\sum_{\rm long}(4d-30)
 \le15T+I+14Q+2S-2R-30+2a+b. \tag{1}
\]
Indeed 5P is at most I+4Q+b+7S+8R+Σd+2a. Always I≤3T.

We repeatedly use these elementary restrictions:

1. A pentagon with four or five U (heavy) cannot contain a triangle
   U, because its union with that triangle would yield a 6-cycle
   with four or five U, lifting C8. In fact a four-U pentagon
   cannot meet any triangle: even the triangle's new U would
   only raise the union count to five. Two pentagons meeting
   need ≥5 U on their union C8. They must both be four-U
   pentagons: a four-U pentagon has no MM edge and cannot share
   any U with a one-U pentagon while yielding ≥5 U; a five-U
   pentagon has only UU edges and cannot share with a light
   pentagon (0/1 U), while two heavy pentagons, one five-U,
   would share at least three vertices. Two four-U pentagons
   must share exactly two U and have disjoint two-U complements,
   so there are at most three when two or more exist, and a≤3.
   If T>0 they cannot jointly cover all six U, so a=0.
2. A hexagon with six U cannot meet a pentagon: it shares ≥3
   vertices with any heavy pentagon and cannot share a UU edge
   with a light one. A two- or three-U hexagon cannot meet a
   light pentagon, because their 9-cycle with 2–4 U lifts C16.
   A two-U hexagon cannot meet a four-U pentagon: a surviving
   union C9 would need six U, so the shared edge would be MM,
   which does not exist on the pentagon. A three-U hexagon
   meeting a four-U pentagon needs both U outside the pentagon;
   there are at most two such hexagons sharing that pair.
   A five-U pentagon requires a neighboring hexagon to be a
   three-U hexagon using the sole omitted U (a shared UU edge
   lies on the pentagon). Two such hexagons meeting at that
   U share three vertices or form a 10-cycle with four or
   five U, forbidden. Thus b≤6 (at most two for each four-U
   pentagon, or one for the unique five-U pentagon). For T>0
   there is at most one heavy pentagon; hence b≤2 then.
3. A square U cannot lie on a triangle: union (d,j)=(5,3)
   lifts C8. The two faces cannot meet at all, as the square
   has only one mark. Two squares are U-disjoint: an overlap
   yields union (6,4) or (6,5), lifting C8. Thus Q≤2 and
   Q=2 forces T=0. An octagon cannot coexist with a square:
   they meet on U and their union (10,5) or (10,6) lifts C16.
   A heptagon meeting a square must have all six U on their
   union (a surviving (9,j) here requires j=6). Thus if Q=1
   every heptagon contains all three U outside the square.
   This holds for disjoint heptagons too, which would need
   at least three U disjoint from the square. In particular
   S≤1. If Q=2 the two squares partition the U, so the same
   property applied to each square would force each heptagon
   to contain all six U, impossible.
4. A two-U or six-U hexagon cannot contain a triangle U:
   (7,2) lifts C16 and (7,6) lifts C8. A three-U hexagon
   cannot contain two triangle U, since attaching both
   disjoint triangles gives (8,3), which lifts C16. For one
   triangle U, at most one hexagon contains it: both would
   be three-U, and the three-face corner boundary with the
   triangle would have length 9 and three or four U, lifting
   C16. Whenever T>0 no six-U hexagon exists at all. All
   hexagons then have at least two free U.
5. A heptagon of three or four U uses only free U, because
   (8,3)/(8,4) lift C16. A five-U heptagon uses at most two
   triangle U: for each such U its triangle shares an edge
   containing a mark, and contacts to disjoint triangles use
   different marked endpoints; only two marks are available.
   Thus every heptagon uses ≥3 free U. A five-U octagon cannot
   contain a triangle U since (9,5) lifts C16. An octagon
   with six U uses at most two triangle U by its two marked
   endpoints.
6. If there are no heavy pentagons, a pentagon meeting a
   triangle needs one free U: otherwise the union with that
   triangle or the triangle containing its U gives (6,1),
   lifting C16. At most one pentagon uses any free U (light
   pentagons cannot meet). Each pentagon meets at most two
   disjoint triangles along its boundary. Also each triangle has at
   most one pentagon neighbor: their shared edge must be its unique
   mark–mark edge, since its U is not on the pentagon. In particular
   I≤T. A free U used by
   a hexagon cannot support a light pentagon, by item 2.
7. When T>0, Q=R=0 and all pentagons are light, the simple
   projective dual bipartite subgraph from triangles/pentagons
   to hexagons/heptagons/long faces has 3T+5P−2I edges.
   The sphere double cover gives the usual bound of twice
   its vertex count minus two. Combining this with
   P≥6−3T+S+3m yields
   \[
      7m\le8T-20+2I+2B-S. \tag{2}
   \]
   The same reasoning applies with a square and no heptagon
   or octagon: P≥6−3T−2Q+3m, so the upper bound is
   \(8T-20+8Q+2I+2B\).

## T=0

Without a square, (1) has right side at most 12−30+6+6<0
(S≤6 by the eighteen U incidences). With one square, S≤1
and it is at most 14+2−30+6+6<0. With two squares, S=R=0
and neither hexagon type is possible. A two-U hexagon meets
one square at U, and that C8 has at most four U. A three-U
hexagon shares ≥2 U with one square, and the same holds.
A six-U hexagon would share all three U of either square.
Thus b=0 and C≤28−30+6=4, so no long faces. Euler gives P=2;
the four faces cannot supply four neighbors to any square.

## One square, T>0

There is only one square and R=0. A heptagon would use all
three U outside the square, including a triangle U (the
square and all triangles are disjoint). It must then be a
five-U heptagon. The square and that triangle attach along
disjoint edges to the heptagon; their union is a 10-cycle
with six U, lifting C16. Thus S=0.

Every hexagon uses ≥2 of the three U outside the square, and
at most one square U: a two-U hexagon meeting the square at
U gives a forbidden C8 with ≤4 U; a three-U hexagon cannot
share two square U for the same reason. For T=1, (1) gives
C≤4 (a=0,b≤2), so no long face and P=1. At most one hexagon
contains the triangle U; all other hexagons contain both
outside-square free U, so there are at most two such other
hexagons. The at most six faces cannot supply a hexagon
six neighbors; without hexagons the square cannot have four.

For T=2 or 3, a heavy pentagon is impossible: T=3 leaves
only three free U, and T=2 leaves four, including all three
square U, which no pentagon can share with the square.
If T=2 any hexagon contains the sole outside-square free U
and exactly one triangle U; two such hexagons would have
distinct triangle U and join to a 10-cycle with ≥4 U, lifting
C16. Hence B≤1. If T=3, B=0 since only triangle U lie outside
the square, and each hexagon needs ≥2 U there.

Each of the square's two UU edges touches a distinct long
face: not a triangle, not a light pentagon, and not a hexagon
using at most one square U. Such a long face has length ≥10,
since a 9-face with ≥2 U would have six U and share three
with the square. For T=2, (1) gives C≤20 and forces exactly
two 10-faces. They have combined U capacity six, but need
four U incidences from the square's two UU edges plus ≥3
from outside the two triangle U (at most one supplied by B).
For T=3, item 6 gives I≤3. The square variant of (2)
gives 7m≤12+2I≤18. Thus there are at most two long faces;
they have U capacity at most eight together, but need four
from the square edges plus six at the three triangle U.

## No square, T=1

There is no pentagon adjacency. With no heavy pentagon b=0
and S≤5 (each heptagon uses ≥3 of the fifteen free-U
incidences). Then C≤18+10−30<0. If there is a heavy pentagon,
it already uses ≥4 free incidences, so S≤3 and b≤2. The
bound remains negative.

## No square, T=3

Here the three free U forbid heavy pentagons. There is no
octagon: a five-U octagon would use only free U, and a six-U
octagon would contain three triangle U despite only two
marked endpoints. Each heptagon uses all three free U:
a four-U heptagon needs four free (impossible), and a
five-U one uses exactly two of the triangle U. Thus S≤1.

If B>0, I≤2 because at least two free vertices are then
unavailable to pentagons. Also B≤4 by free-U incidence.
If B=0, I≤6. By (2), m≤2 in either case.

Suppose there is no five-U heptagon. Then no heptagon supplies
an incidence at a triangle U. If also no hexagon supplies one,
each of the three triangle U must lie on at least two long
faces: with m≤2 these would share ≥3 vertices. If some hexagon
supplies a triangle U, it has exactly two free U. Any other
hexagon with a different free set intersects this pair in
one or two vertices; the union of their free sets has at
least three, and their union 10-cycle has ≥4 U, lifting C16.
Thus they must all use the same free pair; B≤2. And at most
one supplies a triangle U: two such have different triangle
U and four total U, again forbidden on their 10-cycle.
Then (2) with I≤2 and B≤2 gives m≤1, too few to supply the
remaining five triangle-U incidences.

If there is a five-U heptagon, it excludes any three-U
hexagon: they share ≥3 vertices, or their union has six U
and length 11, lifting C16. It also excludes any pentagon
through its free U: their 10-cycle has five U and lifts C16.
All free U lie on the heptagon, so I=0. B≤3 (at most six
free incidences remain after the heptagon, and each hexagon
uses two). Thus (2) gives m≤1. The heptagon supplies only
two external triangle-U incidences, the hexagons none, and
one long face cannot supply the remaining four on three
triangle U.

## No square, T=2

Here there are four free U. An octagon would use all six U
since a five-U octagon cannot meet a triangle at U. Attach
both disjoint triangles to it: the resulting 10-cycle has
six U, lifting C16. Thus R=0.

A heavy pentagon would use all four free U. This excludes
all heptagons (which need three free U), and all light
pentagons through a free U (no pentagons can meet when
T>0). Then I=0. A three-U hexagon adjacent to the heavy
pentagon would need both U outside it (the two triangle U)
by item 2, impossible. Thus b=0 and C≤0, whence m=0.
Euler then gives P=0, contradicting the heavy pentagon.

So all pentagons are light. Let β be the number of free U
lying on hexagons. Then \(B\le3\beta/2\) by free incidences
and \(I\le2(4-\beta)\) by item 6. With B>0, β≥2 and so
I+B≤7; with B=0, I≤6. Inequality (2) gives m≤1.

If there is a five-U heptagon, it excludes all three-U
hexagons (shared three vertices or a forbidden 11-cycle
with six U), and any two-U hexagon with a U outside it
(a forbidden 11-cycle with six U). A five-U heptagon is
unique and excludes any pentagon through its free U (their
10-cycle has five U). Both triangle U must lie on it, since
otherwise one would need two external incidences from long
faces and m≤1. It then contains exactly three free U; at
most six incidences remain there, so B≤3 and I≤2. By (2),
7m≤−4+4+6−1=5, so m=0, leaving one missing face incident
to each triangle U.

Without a five-U heptagon no heptagon supplies any external
triangle-U incidence. Thus both triangle U must each be in
a three-U hexagon and the lone long face. Their respective
hexagons have two disjoint free pairs: if they met at free
U the resulting 10-cycle would have at least four U, lifting
C16. These pairs exhaust the free U, so I=0. Each other
hexagon must use exactly one of the two free pairs: if its
free set differs from an anchor pair it meets, the union
has at least three free U plus the anchor's triangle U and
length 10, lifting C16. There are at most two faces per pair,
so B≤4. Now (2) gives m=0, contradiction.

This exhausts the low-triangle cases. Arithmetic is replayable;
the surface and face-union arguments are written, not Lean formalized.
