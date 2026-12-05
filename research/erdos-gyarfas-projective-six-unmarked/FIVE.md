# Projective cubic maps with at most five vertices outside facial triangles

**Theorem.** Every finite connected simple cubic graph polyhedrally
cellularly embedded in the real projective plane with at most five
vertices outside facial triangles contains a simple cycle of length
4, 8, or 16.

Suppose not. Apply the surface-independent [facial-triangle
contraction](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md).
It gives a simple cubic polyhedral projective-plane quotient, with
one mark per contracted facial triangle and at most five unmarked
vertices. A simple core cycle of length l with j unmarked vertices
lifts to all integral lengths from 2l−j through 3l−2j.

Distinct core faces meeting at a vertex share just one edge, and their
union is a disk whose boundary contains all their vertices, with
length the sum of the face lengths minus two. At a cubic corner,
the three incident faces have pairwise intersections exactly the
three incident edges. Their union is a disk with boundary length
the sum of the three face lengths minus six; just the common
corner is removed from the vertex union. The third face attaches
to the first two along a path of two edges, and polyhedrality rules
out any extra identifications. Likewise, two vertex-disjoint
triangular faces attached to one face give a simple union boundary
two edges longer than that face.

Write U for an unmarked vertex. The permitted U counts of faces
of lengths 3 through 10 are, respectively,
`[1], [3], [0,1,4,5], [2,3], [3,4,5], [5], [0,1], [0,1,2,3]`.
A three-unmarked facial triangle cannot remain, since its original
face had the same length and would have contracted. Core triangles
are vertex-disjoint: a meeting pair gives a simple core 4-cycle
with at most two U, lifting C8. A core 8-cycle is possible only
if it contains all five U.

## Face counts and budget

Let T,Q,P,B,S,R count triangles, squares, pentagons, hexagons,
heptagons, and octagons. For the other (long) faces write D for the
multiset of lengths, all at least 9. Let a count pentagon–pentagon
edges, and let I count triangle–pentagon edges. Euler gives
$$
P=6-3T-2Q+S+2R+\sum_{d\in D}(d-6).
$$
All hexagon–pentagon adjacencies are forbidden, because their
9-cycle union has between two and five U and lifts C16. Count the
five incidences at each pentagon across other faces or across one
of the a edges, to obtain
$$
C:=\sum_{d\in D}(4d-30)\le 15T+I+14Q+2S-2R-30+2a. \tag{1}
$$
Here $I\le3T$, $S\le5$ because each U is incident to only three
faces and every heptagon uses at least three U, and $R\le1$.

Call a pentagon heavy if it has four or five U. There is at most one
heavy pentagon by polyhedrality (two would share at least three U).
Any pentagon pair meeting creates a core 8-cycle, so at least one
is heavy. Thus $a\le5$. A four-U pentagon's adjacent pentagons
must each carry the unique U not on it. Two such neighbors would
meet each other and their 8-cycle would not contain all five U.
Hence if the heavy pentagon has four U, $a\le1$.
A heavy pentagon cannot meet a triangle: their 6-cycle would have
four or five U and lift C8. In particular if $T\ge2$ no heavy
pentagon exists (the triangle U are distinct), and (a=0).
If (T=1), a five-U pentagon is impossible. A four-U pentagon
would omit the triangle U, but any pentagon neighbor would carry
just this one U, meet the triangle and give a 6-cycle with one U
lifting C16. Thus (a=0) also if (T=1).

At most one square exists: two three-U square sets intersect, and
their union 6-cycle would have four or five U, lifting C8.
A square meets every heptagon and every octagon at U. Those
unions give a 9-cycle with three through five U, or a 10-cycle
with five U, respectively, lifting C16. Thus (Q=1) implies
(S=R=0). An octagon meets every triangle and gives a 9-cycle
with five U, so (T>0) implies (R=0).

Consequently (T=0) makes (1) negative: without a square the
bound is at most (10-30+10=-10), and with one it is at most
(14-30+10=-6). If (T=1,Q=0) then (1) is at most
(18+10-30=-2).

## A square is impossible

Let (Q=1). The square cannot meet a triangle: its shared edge
has at least one U (the square has only one mark), and the union
would be a 5-cycle with three U, lifting C8. Thus $T\le2$.
Any hexagon must contain both U outside the square. For a two-U
hexagon, any intersection with the square yields an 8-cycle with
fewer than five U, so they are disjoint. A three-U hexagon must
intersect the square, and their 8-cycle must use all five U, so
it has two U outside the square.

A hexagon containing the U of a triangle has three U: two U would
give a triangle–hexagon 7-cycle with two U, lifting C16. Also a
hexagon cannot meet two triangles at least one of which meets at
its U. Attaching those triangles gives a core 8-cycle with at
most three hexagon U plus at most one U from the triangle that
does not meet at its U, hence at most four U.
In particular a hexagon through two triangle U is impossible,
and a hexagon through one triangle U has at least two free U
(where free means not on any of the T triangles).

No two hexagons can contain the same triangle U: they then both
have three U. The triangle–hexagon–hexagon disk at that corner
has boundary length nine and three or four U, lifting C16.

For (T=1,Q=1), (1) is at most two, so D is empty and (P=1).
Every hexagon would contain the triangle U, hence $B\le1$ by
the preceding corner exclusion. There are at most four faces,
fewer than the square and its four distinct neighbors.

For (T=2,Q=1), every hexagon would contain both triangle U,
so (B=0). Every pentagon has at most one U. The square's two
edges with two U therefore face two distinct long faces each of
length at least 10 (a 9-face has at most one U); no triangle is
adjacent to the square. Their combined cost at least 20 exhausts
the right side of (1), which is at most 20. Thus D consists of
exactly two 10-faces, with at most six U incidences together.
The two square U–U edges require four such incidences. In addition,
the two U on triangles each have two other face incidences,
neither pentagonal: a pentagon through a triangle U would have
one U and make a forbidden 6-cycle. These four more long-face
incidences are on different vertices from the square U, requiring
at least eight, contradiction.

## Two or three triangles without a square

Now (Q=R=a=0), $T\ge2$, and every pentagon has zero or one U.
A pentagon meeting a triangle needs one U, which must be free:
otherwise the 6-cycle union with its neighbor (or with the triangle
at its unique U) has one U and lifts C16. There is at most one
pentagon at any free U (pentagons are independent), and a pentagon
can meet at most two disjoint triangles along its 5-edge boundary.
Therefore (I\le2(5-T)). No heptagon of three or four U can
contain a triangle U, by the resulting 8-cycle with fewer than five
U. A five-U heptagon excludes every other heptagon by face
intersection. If it meets at least three disjoint triangles, their
shared edges on the heptagon are disjoint, and each contains a mark
(the triangles have only one U). A five-U heptagon has just two
marks, contradiction. Thus (S=0) when $T\ge3$, and when (T=2)
there is at most one heptagon: a three-U heptagon must use exactly
the three free U and so is unique, and a four-U heptagon is
impossible.

### Two triangles

The budget is $C\le6+2S\le8$, so there is at most one long face,
of length nine with at most one U. Each hexagon has at least two
free U and at most one triangle U by the square-case arguments
above, which did not require the square for these two conclusions.
If a hexagon has a triangle U, it has exactly two free U. Every
other hexagon meets at least one of these free U, since there are
only three free U globally and both use at least two. If it has
a different free pair (or all three free U), the 10-cycle union has
at least four U and lifts C16. Thus all hexagons use the same
pair of free U. At most two faces can contain a given pair: if
two contain it, it is their common edge, and a third would require
a third face on that edge.

The two triangle U have four total incidences outside their
triangles, none on pentagons. With no heptagon or a three-U
heptagon, these require at least three hexagons containing triangle
U, because the long 9-face provides at most one. The preceding
bound of two contradicts this. With a five-U heptagon, no hexagon
can have three U (it would share three vertices with the heptagon),
hence no hexagon supplies a triangle U. The heptagon supplies
only two incidences, and the long face at most one.

### Three triangles

The budget is $C\le19$. With only two free U, at most two
hexagons occur, and at most one contains a triangle U. Otherwise
both would have three U; their union would have four U (the
triangle U must differ, or the faces share three vertices),
giving a 10-cycle lifting C16. Thus the long faces must supply
at least five of the six required external triangle-U incidences.

Write (m=|D|). For m=1, the number of faces from Euler is
$d+B-5\le d-3$, impossible for a d-face. For m=0, the long-face
capacity is zero. For m=2, the cost permits only (9,9) and (9,10),
with at most four U incidences. For m=3, only (9,9,9) fits,
with at most three. Four long faces cost too much.

## Four or five triangles: a bipartite dual obstruction

When $T\ge4$, there is at most one free U, so there are no
hexagons; squares, heptagons, and octagons were already excluded.
Besides triangles and pentagons, all faces are long. In the simple
projective dual retain only the edges between the long faces and
the triangles or pentagons. Because the triangles are pairwise
nonadjacent and the pentagons are pairwise nonadjacent, this gives
a bipartite graph with $3T+5P-2I$ edges and $T+P+m$ vertices.
The sphere double cover and planar bipartite edge bound give
$3T+5P-2I\le2(T+P+m)-2$. The standard bound holds also
with isolated vertices and disconnected components, for order
at least three. Rearranging gives $T+3P\le2m-2+2I$.

Euler implies $P\ge6-3T+3m$, so $7m\le8T-20+2I$.
Since $I\le2(5-T)$, the right side is at most $4T\le20$,
and $m\le2$. But $I\le2<T$ means that at least one triangle
has no pentagon neighbor; its three distinct neighbors must
all be long. Thus $m\ge3$, contradiction.

The argument is written, with a supplementary exact arithmetic
checker. It does not depend on the earlier four-unmarked theorem
and is not a Lean formalization of the topology.
