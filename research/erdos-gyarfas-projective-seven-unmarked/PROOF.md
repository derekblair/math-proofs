# Seven unmarked vertices in a cubic projective map

**Theorem.** Every finite connected simple cubic graph with a polyhedral
cellular embedding in the real projective plane and at most seven
vertices outside facial triangles has a 4-, 8-, or 16-cycle.

By the [six-unmarked result](SIX.md), assume exactly seven U (vertices
outside the original facial triangles). Contract original facial
triangles, [preserving simple cubic polyhedrality](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md).
Denote a contracted vertex by M and a remaining vertex by U. A simple
core d-cycle with j U lifts all original lengths in [2d−j,3d−2j].
The [long-face envelope](ENVELOPE.md) rules out T≥5, where T is the
number of core facial triangles (then f=7−T≤2), so assume T≤4.
Unlike smaller ranges, a core C8 may survive with 5,6,7 U.

## Conventions and common rules

Use (d,j) for a core simple cycle of length d with j U. The allowed
facial U counts for lengths 3..11, after stripping the all-U triangle
(which would already have contracted), are
\[
 \{1\},\{3\},\{0,1,4,5\},\{2,3,6\},\{3,4,5,7\},
 \{5,6,7\},\{0,1,6,7\},\{0,1,2,3\},\{0,1,2,3,4,5\}.
\]
Call a U free if it is outside all core facial triangles. These
triangles are disjoint: two meeting would give (4,j) with j≤2.
Two faces meeting at a vertex share exactly one edge; their union
disk boundary retains all vertices and has length the sum minus 2.
At a cubic corner the three facial disks share the three incident
edges and give a disk whose simple boundary omits only that corner,
with length sum minus 6. Attaching two disjoint facial disks to
a third along separate edges likewise gives a simple boundary with
length sum minus 4. Polyhedrality excludes additional intersections
in these constructions. Each d-face has d distinct neighbors. Two
distinct faces contain at most two common vertices, necessarily
forming a common edge; at most two faces can contain a fixed pair.

Write Q,P,B,S,R for counts of squares, pentagons, hexagons, heptagons,
and octagons (face types Q,P,B,H,R below). For degree≥9 long faces
write m for their count, E for the sum of d−9, and C=6m+4E.
Let a count P–P edges, b count P–B edges, and I count T–P edges.
Euler and pentagon incidence give
\[
P=6-3T-2Q+S+2R+3m+E,\qquad
C\le15T+I+14Q+2S-2R-30+2a+b. \tag{1}
\]
The simple projective dual bipartite subgraph between {T,P} and
all other faces has 3T+5P−2I−2a edges: T–T edges are absent.
Its sphere lift is simple and bipartite, and the planar bound gives
at most 2(T+P+B+Q+S+R+m)−2 edges downstairs (there are at least
three vertices, since each core face has at least three neighbors).
Thus the exact dual budget is
\[
 7m+3E\le8T-20+8Q+2B-S-4R+2I+2a. \tag{2}
\]

The following rules will be used without further restatement.

- Heavy pentagons P4/P5 have 4/5 U. Neither can contain a triangle U:
  (6,4/5) lifts C8. P4 cannot meet a triangle at all, even with its U
  added; P5 cannot share its UU edge with a triangle. A light pentagon
  (0/1 U) meeting a triangle needs exactly one free U: otherwise
  it meets a triangle in a union (6,1), lifting C16. Its shared
  edge with its triangle neighbor is that triangle's unique MM edge.
  Thus I≤T. Distinct light pentagons cannot meet; any light pentagon
  can meet at most two disjoint triangles.
- P–P edges only join heavy pentagons. Light/light gives (8,j≤2).
  P4/light would need ≥5 U on the union, requiring the light U
  outside P4 and a common MM edge, impossible for P4; P5/light
  cannot share a UU edge. With T>0 heavy pentagons use only free U.
- A B6 cannot meet a pentagon (too many shared U with heavy P, no
  shared UU edge with light P). A B2 or B3 cannot meet a light P
  (9-cycle with 2..4 U). A B2 cannot meet P4 (a surviving union
  would need disjoint U and a nonexistent MM edge) or P5 (would
  need shared UU and the union would have just five U). Thus every
  P–B edge joins a heavy P and a B3; contact with P4 requires
  overlap at most one U. Contact with P5 requires the B3's third
  U outside P5.
- B2 and B6 cannot contain a triangle U: attach its triangle to get
  (7,2/6). B3 cannot contain two triangle U, as attaching both gives
  (8,3). At most one B3 contains any particular triangle U, since
  a triangle and two hexagons there give (9,3/4). In particular
  if T>0 no B6 exists (at most six free U, and when T=1 a B6
  using all six free U must also be excluded separately if present;
  see the clarification below). Each B2/3 uses at least two free U.
  Two B3 serving distinct triangle U need disjoint free pairs:
  otherwise they meet and their union (10,j≥4) lifts C16. If a
  B2/3 meets the free pair of such a B3 but uses a different free
  set, the same forbidden union occurs. A free U on B2/3 cannot
  support a light pentagon.
- H3/H4 cannot contain a triangle U (8-cycle with 3/4 U).
  H5 has at most two triangle U, since their triangle edges are
  disjoint and require separate marked partners. H7 has no marks,
  cannot contain a triangle U. At T>0 every H uses ≥3 free U.
  An H5 cannot coexist with a B3: their U sets intersect, and share
  either ≥3 vertices or give (11,6/7). There is at most one H5.
  An H5 blocks light pentagons at its free U by (10,5).
- Q cannot contain a triangle U (5-cycle with 3 U), and cannot
  meet any triangle because it has only one mark. Squares have
  disjoint U sets (6-cycle with 4/5 U), Q≤2. A square excludes
  every octagon ((10,5..7)). A B2/3 has ≥2 U outside each square
  and at most one within it by the union C8 rule. B6 and Q share
  ≥2 U, in fact the C8 union argument does not rule out overlap2,
  but their shared edge is UU and a sixth U on the hexagon leaves
  only one U globally: see the clarification below.
- Any 9-face of ≥2 U has 6 or 7 U. If it contains a triangle U
  then adjoining its triangle gives (10,6/7). In particular when
  T≥2 (f≤5), every 9-face has at most one U. A 10-face has at
  most three U, regardless of T.

**Six-U hexagon clarification.** If T≥2, no such face B6 exists
because it cannot contain triangle U. If T=1, a B6 would contain
all six free U. It meets no heavy pentagon or heptagon (at least
three shared U), no light P with a free U (it cannot share a UU
edge with it), and no square (the square uses only free U). It
follows that if a B6 exists then Q=S=a=b=I=0, and (1) is negative.
If T=0 and Q≥1, a B6 must meet every Q in exactly two U (never
three), so the square contains the unique U not on B6. If Q=2 this
is impossible. If Q=1 we handle B6 explicitly below; it never
contributes to b. Every other B when a B6 exists has exactly two U,
both on B6 (three U would share ≥2, and if it used the omitted U
with two on B6 it gives a (10,7) union).

When T>0 and an octagon contains two triangle U, its length with
the two triangles attached is 10, still carrying j U for j=6/7,
and lifts C16. A five-U octagon cannot contain even one triangle U
((9,5)). Thus for T≥3 no octagon: R5 needs ≥5 free U, R6 needs
≥5, and R7 has one mark, also needs ≥6. At T=2 any octagon would
contain all five free U and have 5 or 6 U; it excludes H and heavy P
by ≥3 shared free U. If it has 6 U it excludes P1 at every free U
((11,6)), yielding C≤−2 by (1). If it has five U, I≤2 yields C≤0;
no long face, no P or H at triangle U, no R there, and at most one B
at each triangle U. This cannot fill the two external incidences per
triangle U. Thus R=0 also at T=2. In the cases below all R=0 except
where explicitly counted.

## Four triangles

There are three free U, so no heavy P. The only H are H3 and H5;
either contains all three free U and hence S≤1.
If Q=0, let β count free vertices on hexagons. If β=2, B≤2
(they share a fixed pair) and I≤2; if β=3 then B≤4 and I=0.
If B=0 then I≤4. Thus I+B≤4 and (2) gives m≤2. Without H5,
at most one B supplies a triangle-U incidence (two disjoint free
pairs are unavailable). Thus at least three triangle U need
both long faces, impossible. With H5, no B3, B≤3 by free
incidences, and I=0. H5 meets exactly the two triangles whose U
it carries: its two marks are occupied by those two separate
contacts. The other two triangles need both long faces at their
U, occupying both ends of the common long–long edge. The two
triangles meeting H5 then have at most one long neighbor apiece
(any two long neighbors would require a third corner at that edge).
All four triangles need a B neighbor. Each B2 can meet at most
one triangle (two attached triangles would give an 8-cycle with
≤4 U). Thus B≥4 is impossible.

If Q=1 it uses all free U, so B and H are both impossible.
The two UU square edges meet distinct long faces of lengths ≥10.
Thus m,E≥2 and (2) gives 7m+3E≤28, so m≤3. If m=3 then
the long degrees are (9,10,10), capacity at most seven U
incidences. With m=2 total cap is nine (seven U globally,
at most two overlaps). Both fall short of twelve: four from
square UU edges plus eight external triangle-U incidences.

## Three triangles

There are four free U. With Q=0, a heavy P would have to use
all four free U. It prevents H and light P1 at these U, has no
P–B edges (B3 shares ≥2 U), and is unique. Therefore S=I=a=0.
The remaining free incidence cap gives B≤4, and (2) gives m≤1.
At most two hexagons supply triangle U (their free pairs must
be disjoint), so B and long faces cannot supply all six external
triangle-U incidences. Thus all P are light.

Again let β count free U used by B. If β=2 then B≤2,I≤3;
if β=3 then B≤4,I≤2; if β=4 then B≤6,I=0. This gives I+B≤6
(including B=0). Equation (2) gives m≤2 and if m=2 then E=0:
both long faces are 9-faces, with combined U capacity two.
In all cases long faces can supply at most three external
triangle-U incidences. If there is H5 then B3 is absent, and
H5 supplies at most two; otherwise H contributes none, and at
most two B3 supply one each. Neither case supplies six.

If Q=1, H3/H4 are impossible by free-U counts and intersections:
only one free U is outside the square. An H5 must use ≥3 free
U and, to meet Q, must leave ≥6 U on the union C9; this forces
two U on Q, the outside free U, and two triangle U. Attach
the square and one such triangle along disjoint edges to H5,
giving (10,6). Thus S=0. Any hexagon contains at least two
outside-Q U, hence the sole outside free U and one triangle U.
There is at most one such B3: two at distinct triangle U meet
at the outside free U and give (10,j≥4). Heavy P would share
all three square U. Therefore both square UU edges meet
distinct long faces d≥10. By (2), 7m+3E≤12+2(I+B)≤20,
so both long faces are 10-faces and nothing else. Capacity six
falls short of four square-edge and ≥5 triangle-U incidences.

## Two triangles

There are five free U and no octagon (as above). With Q=0,
at most one heavy P can occur. If P5 is present then S=I=a=0
(it occupies all free U; a light P with free U cannot share
its required UU edge), and b≤2 (each adjacent B3 uses one
of the two triangle U). Equation (1) gives m=0, but B can
supply at most one incidence per triangle U.

If P4 is present then all H and all its adjacent B3 use its
unique omitted free U (H uses ≥3 free; B3 uses ≥2 and can
overlap P4 in at most one). Any light P that meets T must
also use that omitted vertex. Thus S+b+1_{I>0}≤3 and I≤2,
giving C≤I+2S+b≤6. There is at most one long face, a 9-face
with U cap one. Either H5 or B supplies at most two external
triangle-U incidences, and these two options cannot coexist
since H5 excludes B3. This falls short of four.

Now assume all P light and Q=0. For β=2,3,4,5 free U on B,
the upper bounds on B are 2,4,6,7 respectively, and on I
are 2,2,2,0. Thus I+B≤8 and (2) gives m≤1 with at most
one 9/10-face. With H5, B3 is absent, and both triangle U
must be on H5 (otherwise one needs both long faces). The
case β=4,B=6 is impossible: H5 uses three free U and at
least two are among those four, reserving two of their
twelve slots. Thus I+B≤7; from S≥1 and (2) we get E=0
if m=1. The lone 9-face cannot contain both triangle U.
Without H5, both triangle U must have a B3 and the lone
long face. Their disjoint free pairs force B≤4: any other
hexagon must use exactly one of those pairs, since any
different pair meeting an anchor gives (10,j≥4), and there
is just one free vertex outside the anchored pairs. Then
I+B≤6 and (2) forces a 9-face, again insufficient.

For Q=1, H3/H4 cannot have enough outside free vertices
to avoid a short forbidden union with Q: there are only
two free U outside Q, while every H meeting Q needs at
least three outside U (and a disjoint H also needs at least
three). H5 must therefore include a triangle U; attaching
that triangle and Q gives (10,6/7). Hence S=0. Any B
requires ≥2 U outside Q, so B≤4 (at most two contain
both outside free U, and at most two contain a triangle U).
Thus (2) gives 7m+3E≤4+2(I+B)≤16 (a=0). If all P light,
the two square UU edges need two long d≥10, impossible.
Any heavy P4 uses both free U outside Q and two Q-U; P5
cannot coexist with Q (see square-heavy rule below).
Every B then meets P4 at a free vertex outside Q: it must
be B3, using exactly one such free vertex, one triangle
U, and the omitted square U (to share just one U with P4).
All these B3 meet at that omitted square U, so B≤1 by
the forbidden C10. The budget now permits at most one
long face, which cannot supply at least three external
incidences at only two triangle U.

## One triangle

For Q=0 and all P light, (1) is negative: S≤6 by the
eighteen free-U slots (and any R only helps). Otherwise
let h be the number of heavy pentagons. On the six free U
two P4 may coexist only with overlap two, so their omitted
pairs are disjoint, h≤3; a P5 excludes all other heavy P.
Also \(a\le\binom h2,\ I\le1\). Each H uses ≥3 free U
and each R ≥5 free U (any octagon with 5 U needs them all
free, and with 6/7 U needs ≥5). Occupancy gives
\(2B\le18-4h-3S-5R\). Thus (2) yields
\[
 7m+3E\le6-4h+h(h-1)+2I-4S-9R\le4-4S-9R.
\]
In particular m=R=0. At the triangle U there can be at
most one B, and only H5 can supply an H. But H5 excludes
B3. Hence the two external incidences are impossible.

**Square-heavy rule.** P5 cannot coexist with Q: overlap
one U forces a shared MU edge (P5 has none); overlap two
makes (7,6); overlap ≥3 is impossible. P4 may share 0 or
2 U with Q; overlap one also gives (7,6).

For Q=1, H containing the triangle U would have to be
H5, meet Q (too many U to be disjoint), and give (10,6/7)
when Q and the triangle are attached to it. Thus H uses
no triangle U and carries all three outside-square free U
(each H needs ≥3 outside U), whence S≤1. Every heavy P4
uses two square U and two outside free U (cannot use all
four outside U as one is the triangle U). Thus h≤2.
Since each B needs ≥2 outside-square U and at most one B
contains the triangle U,
\(2B-1\le9-2h-3S\). If h=0, (1) gives C≤4, no long.
If h=1/2, (2) gives 7m+3E≤−4+2B−S+2I+2a≤6,
using a≤1_{h=2}, so again no long. No external H, P,
or Q incidence is available at the triangle U, and B
alone cannot supply two.

For Q=2, write w for the triangle U outside both squares.
The squares' U partition all six free U. By the two-square
rules in the next section, B≤1 and only H5 is possible,
which contains w and two U of each square. Attaching a
square and the triangle to H5 produces (10,6), so S=0.
Heavy P4 can occur at most twice and must use two U on
each square. If two occur, they occupy the two adjacent
UU edges of each square. Their common edge joins the two
middle U tips, one on each square. The four-face union
is a disk: the two heavy disks first glue along that edge,
and then each square attaches along its two-edges path
at one end. There are no other intersections between
these disks (the squares are disjoint and all pairs already
share the specified edges). The boundary has length
4+4+5+5−2·5=8 and four U (the union has six U, and
the two tips leave the boundary). Thus h≤1 and a=0.
Equation (2) gives 7m+3E≤8. But at least one UU edge on
each square must meet a long face, hence m≥1. A 9-face
containing a triangle U has cap one, so if m=1 it cannot
supply both a square UU edge and the needed external
triangle-U incidence (only B could supply the other one).
Equivalently the only possible long length is 9, and h=1
forces two disjoint UU edges on that same face plus the
triangle U. Either way this is impossible.

## No triangles

If all heavy pentagons are P4, there are at most four.
Five would occupy twenty slots on seven U with capacity
three each, giving U multiplicities 3,3,3,3,3,3,2.
The sum of pairwise overlaps of the five P4 is then 19,
so at least nine pairs share two U, needing at least 18
incident UU edges; only fifteen are available on the
five P4. (Every 4+4 pair intersects, with overlap at most
two.) If P5 is present, it is unique and each P4 contains
its two omitted U, since they share exactly two U. Such
P4 must use disjoint pairs from the five U of P5, so
there are at most two P4 with P5.

For Q=0, let h count heavy P. There are 21 U incidence
slots. Every H uses ≥3, and heavy P use at least 4h (one
extra for P5), so 3S≤21−4h. Also 2a+b≤5h: all these edge
incidences are on heavy pentagons. As h≤4, we get
\(2S+2a+b\le 14+7h/3<30\). Equation (1) is negative.

For Q=1, P5 is impossible and P4 uses two or zero square U
by the square-heavy rule. There are at most two P4 on the
square (its two UU edges) and one entirely outside it, so
h≤3. H7 is impossible by shared vertices with Q, and
every H uses ≥3 U outside Q; every B3 uses ≥2 there.
The 12 outside-U slots leave at most 12−2h for H and B3,
or at most four when h=3 (then the three P4 consume
2+2+4 outside slots). Thus
\(3S+2B_3\le12-2h\) (≤4 when h=3), and
\(2a+b\le h(h-1)+hB_3\). The maximum
\(2S+2a+b\) for h=0,1,2,3 is at most 8,6,10,12,
respectively. Equation (1) is negative. This calculation
does not require excluding B6, which contributes nothing
to b.

For Q=2, the disjoint triples leave one U outside the
squares. A B2 cannot avoid both squares and any intersection
gives a forbidden C8 with ≤4 U. A B3 must use the outside
vertex and one U in each square, and at most one exists
(any two meet outside and give (10,4/5)). A B6 would
overlap some square in three U. An H3/4 cannot use enough
U while overlapping each Q by at most d_U−3 (as needed
for a surviving C9), and H7 shares too many. An H5 must
use the outside U and two U in each square; there is at
most one, and it excludes B3. Only up to two P4 can
exist: each meets each square in exactly two U (disjoint
from a square would include all three U of the other).
Thus a≤1. If S=1, B=0 and (1) gives C≤2, no long faces,
P=3 and only six faces, insufficient for a heptagon.
If S=0, b≤2 and C≤2 again. Euler gives P=2, at most five
total faces, so no hexagon can have its six neighbors.
The four remaining faces cannot supply the square four
distinct neighbors.

The proof uses only the stated cycle-lifting, incidence and
topological reductions. The arithmetic is checked separately;
the graph topology is not Lean-formalized.
