# Triangle-heavy projective quotients with at most two free unmarked vertices

Let G be a finite connected simple cubic graph polyhedrally cellularly
embedded in the projective plane. Let u count its vertices outside
facial triangles. Assume G avoids C4, C8, C16. Contract all its
facial triangles using the surface-independent [contraction
lemma](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md).
In the simple cubic polyhedral quotient let T count facial triangles,
and define f=u−T. Then if f≤2 the two structural inequalities below
hold. They imply that **u≤6 and T≥4 is impossible**, resolving the
triangle-heavy branch at u=6, not the remaining T≤3 branch.

A quotient cycle of size l with j unmarked vertices (U) lifts every
integer length from 2l−j to 3l−2j. In particular, unlike at u≤4,
a quotient C8 may survive, specifically at j=5,6,7.
A quotient face sharing a vertex with another face shares exactly
one edge, by cubicity and polyhedrality. Their union is a disk
bounded by a simple cycle of length the sum minus two, retaining
all their vertices. Two disjoint triangular faces attached to
one face give a simple boundary two edges longer than that face.

## Free vertices control the palette

The permitted U counts of quotient faces of lengths 3 through 8,
for arbitrary u, are
\[
 \{1\},\ \{3\},\ \{0,1,4,5\},\ \{2,3,6\},\
 \{3,4,5,7\},\ \{5,6,7\}.
\]
Here the raw cycle rule also allows an all-unmarked 3-cycle,
but no facial triangle of this type can survive contraction.
The quotient facial triangles are pairwise disjoint: two meeting
would give a 4-cycle with at most two U, hence C8. The free U
are exactly the f unmarked vertices outside these triangles.

A face containing a triangle U meets that triangle along an edge
with exactly one U. If the face has length d and j U, at least
j−f of its U lie on different triangles. Their contact edges have
disjoint endpoints, each using one of its d−j marks, so
\[
j-f\le d-j.
\]
Moreover the two-face union has the same j U, since the triangle's
only U is already on the face, and length d+1. Thus if the route
interval (d+1,j) includes a target, all j U must be free.

- A square must have three free U, since the square plus triangle
  has interval (5,3) lifting C8. Hence none occurs.
- A pentagon with four or five U must have all U free, since
  (6,4) and (6,5) lift C8. Thus all pentagons have zero or one U.
  They are pairwise disjoint: if two meet their 8-cycle contains
  at most two U, lifting C16.
- A six-U hexagon must use only free U, since (7,6) lifts C8.
  A two-U hexagon also must use only free U, since (7,2) lifts
  C16. A three-U hexagon cannot contain two triangle U: attach
  the two disjoint triangles, giving (8,3), which lifts C16.
  Thus each surviving hexagon uses both free U, and there are
  at most two hexagons (only two distinct faces can contain
  the same two vertices). Every hexagon meets at most one
  triangle: attaching two would give (8,j) with j≤4, because
  a three-U hexagon already contains one triangle U, and a
  two-U hexagon can acquire at most two U. In the three-U
  case, if the two attached triangles do not include its known
  triangle, attach that known triangle and either of the two.
- A three- or four-U heptagon must use only free U: (8,3)
  and (8,4) lift C16. A five-U heptagon cannot have at least
  three triangle U because it has just two marks; an all-U
  heptagon has no marks and cannot have even one triangle U.
- A five-U octagon must use free U only, since (9,5) lifts
  C16. Six and seven U violate \(j-f\le8-j\).

Let P,B,m count the pentagons, hexagons and length-at-least-nine
faces. Let I,J count the triangle–pentagon and triangle–hexagon
edges, respectively. Pentagons and hexagons cannot meet:
their 9-cycle has between two and four U, lifting C16.
A pentagon meeting a triangle needs one free U, since otherwise
their union gives (6,1), which lifts C16. If its single U lies
on another triangle instead, their separate union gives that
same forbidden interval. At most one pentagon uses each free U
and each touches at most two triangles, their contact edges
being disjoint. Hence I≤2f, and J≤B≤2.

If B>0, the hexagon's free U are all the free U and none can
belong to a pentagon, by the exclusion of pentagon–hexagon
adjacency. Thus I=0 in this case. In particular always
\[
 I+B\le2f,\qquad I+J\le2f.
\]

## Two global inequalities

Use the simple projective dual and keep only edges going from
the triangles and pentagons to the hexagons and long faces.
This bipartite graph has \(3T+5P-2I\) edges and \(T+P+B+m\)
vertices. Its sphere double cover is simple bipartite planar,
so \(3T+5P-2I\le2(T+P+B+m)-2\) (for dual order at least
three, as in the cases below). Euler also gives
\[
P=6-3T+\sum_{\text{long }F}(\deg F-6)\ge6-3T+3m.
\]
Combining,
\[
7m\le 8T-20+2I+2B\le8T-20+4f. \tag{1}
\]

For each triangle t let x_t count its short neighbors (pentagons
or hexagons) and let k_t=3−x_t be its number of long neighbors.
Each pair of long neighbors of t meets along the external edge
at their associated corner of t. In a cubic map this pair
shares that one edge only, and the edge has two endpoints, so
each pair of long faces supplies at most two corners among all
the disjoint triangles. Therefore
\[
\sum_t\binom{k_t}{2}\le2\binom m2,\qquad
3T-2(I+J)\le2\binom m2. \tag{2}
\]
The latter uses \(\binom{3-x}{2}\ge3-2x\) for x=0,1,2,3.
A useful further consequence: if m≤2, then each x_t≥1 and at
least \(2T-(I+J)\) triangles have x_t=1. All those triangles
require the same pair of long neighbors, so there are at most
two of them. Thus m≤2 requires \(I+J\ge2T-2\).

## The u≤6 triangle-heavy branch

- T=4: f≤2 and (1) give m≤2. But then \(I+J\ge6\), whereas
  \(I+J\le2f\le4\).
- T=5: f≤1 and (1) give m≤3. Equation (2) requires
  \(11\le3T-2(I+J)\le6\), impossible.
- T=6: f=0 and (1) give m≤4. Equation (2) requires \(18\le12\),
  impossible.

For potential use at larger u, the same contact bound gives a
general long-face control: at each degree d, only U counts j with
\(2j\le d+f\) are possible. In particular 9-faces have at most one
U, and 10-faces at most three, even without an a priori cap on u,
as long as \(f\le2\). This follows directly by combining the port
bound with the original-cycle lifting interval; it is not needed
in the three contradictions above.

The proof supplies structural constraints at every u with f≤2.
For example, the same inequalities exclude T=6,f=1 since
m≤4 but the left side of (2) is at least 14. They do not claim
to exclude all larger triangle-heavy profiles. The topology
is written; the supplementary script checks the finite
lifting and inequality arithmetic.
