# Eight unmarked vertices, one first-quotient facial triangle

Every finite connected simple cubic graph with a polyhedral cellular
embedding in the real projective plane and exactly eight vertices
outside its facial triangles contains a simple cycle of length 4, 8
or 16 if the facial-triangle quotient has exactly one facial triangle.

Assume not. Use the [first contraction and lifting lemma](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md).
A quotient cycle of length d with j unmarked vertices U lifts [2d−j,3d−2j].
Write (d,j) for such a cycle. The unique quotient triangle T contains
one U (call it X) and two marks M. Its other allowed raw triangle
type would have been an unchanged all-U facial triangle, contracted
at the first step. The seven U different from X are free.

Two faces meeting even at a vertex share exactly one edge. Their
union has a simple boundary containing all their vertices and of
length the sum minus two. Gluing two disjoint faces to a third
along one edge each similarly gives a simple boundary of length
the sum minus four. At a cubic corner three incident face disks
give a simple boundary of length the sum minus six, removing
only the common vertex from their union. These follow by the
edge/sector gluing and the stipulated polyhedral intersections.
A pair of distinct vertices lies on at most two faces, since
any two such faces must share the edge joining the pair.

## Common restrictions and budgets

Let Q,P,B,S,R count squares, pentagons, hexagons, heptagons
and octagons. Let m count faces of degree d≥9, and
\(E=\sum_{\rm long}(d-9)\), \(C=6m+4E\).
Write I,a,b for the numbers of triangle–pentagon,
pentagon–pentagon and pentagon–hexagon edges. Euler and
pentagon edge counting give
\[
 P=3-2Q+S+2R+3m+E,\qquad
 C\le -15+I+14Q+2S-2R+2a+b .
\]
In particular I≤3 suffices for the Euler estimates below.
The bipartite subgraph of the simple dual from triangles and
pentagons to other faces has \(3+5P-2I-2a\) edges. Its sphere
double cover gives the usual projective bipartite bound of
twice its order minus two, and hence
\[
 7m+3E\le -12+8Q+2B-S-4R+2I+2a. \tag{1}
\]

The U palettes are Q3, P0/1/4/5, B2/3/6, H3/4/5/7,
R5/6/7, directly from the lift. Here a subscript is the
number of U on the face. A square cannot contain X ((5,3)
after adjoining T), nor meet T elsewhere, as it has just
one mark and T would have to meet it on an MM edge.
Two squares have disjoint U triples and in fact are disjoint
faces: any overlapping U forces a forbidden (6,4/5), or
too many intersections; an MM edge is impossible. Thus Q≤2.

Only P4/P5 are called heavy. No pentagon contains X:
adjoining T yields (6,1/4/5) if a pentagon contains X.
P4 cannot meet T at all (even when X is new their union
is (6,5)); P5 cannot share a UU edge with T. A light
pentagon meeting T must contain one free U, and uses the
unique MM edge of T, hence I≤1. Light pentagons never meet
one another, a heavy pentagon, or any hexagon. For the
pentagon pairs, their 8-cycle would need at least 5 U, and
P4/light would need an MM edge on P4 to introduce the
light's free U; P5/light cannot share UU. For hexagons,
B2/3 with light lifts C16 on their 9-cycle, and B6 cannot
share UU with a light pentagon. Thus P–P contacts are only
between heavy faces. In any square–pentagon pair, overlap
one U for P4 would give (7,6), so P4 shares either zero
or two square U. P5 cannot meet a square: overlap one
needs an MU edge on P5, overlap two gives (7,6), and
larger overlap is impossible.

A B2 or B6 has only free U, since (7,2/6) results if it
contains X. A B3 containing X cannot meet a square:
its shared U count with the square would be exactly one
(otherwise their union gives (8,4)), and adjoining the
square and T along disjoint edges gives (9,5). Every B2/3
uses at least two free U. Any B2/3 meeting a square uses
at least two U outside it (else the pair gives (8,j≤4)).
A B3 with X uses a free pair; if another B2/3 meets
that pair, it must have exactly this free pair, or their
10-cycle has 4/5 U. Two B3 at X are impossible by the
three-face T-corner test below. A B2 is free and avoids
any square since its union on meeting has at most 4 U.

H3/H4 cannot contain X: adjoining T gives (8,3/4).
H7 cannot contain X as its triangle contact would need
a marked partner. Every H uses at least three free U.
Every H needs at least three U outside each square, or
their 9-cycle on meeting would have at most five U.
If H5 contains X and meets a square, adjoining square
and T gives (10,6/7); the square is disjoint from T,
and there is at least one common U on square and H5.
Thus an H5 containing X avoids every square. An H5
meeting B3 on U is impossible: overlap≥3 is disallowed,
and otherwise the union gives (11,6/7).

R5 cannot contain X ((9,5)), and R6/R7 have at least
five free U. A square and octagon always intersect on U
when there are eight total U, except possibly for R5
disjoint. If they meet, their 10-cycle must have eight U
(other smaller counts here hit C16); thus a square cannot
meet R5, and can overlap R6 in at most one U and R7 in
at most two.

Finally, **at least one long face contains X**. The only
possible short faces at X other than T are B3, H5, R6, R7.
Let j1,j2 be their U counts and d1,d2 their lengths.
Any two would meet along the third edge at X. They
cannot share more than two U. In the T-corner union
the length is d1+d2−3 and the U count is
j1+j2−2−s, where s=1 if the other endpoint of that third
edge is U, otherwise 0. The nontrivial pairs are B3+B3
giving (9,3/4), B3+H5 giving (10,5/6), B3+R6 giving
(11,6/7), B3+R7 giving (11,7/8), and H5+H5 giving
(11,7/8). All hit targets. All other pairs have
j1+j2≥11 and so would already share more than two of the
eight U. This proves the assertion.

A 9-face containing X has either one U or eight U:
the direct interval leaves 0,1,6,7,8, and adjoining T
rules out 6/7 by (10,6/7). In the presence of a square
the eight-U possibility is excluded by intersection
in its three U. Thus in any square case a 9-face
containing X can have only one U.

## Two squares

Their U sets partition six free vertices, with outsiders X and
one free w. P5 would have to avoid both squares, impossible.
Any P4 uses two U from each, since avoiding a square would
require sharing all three U of the other. So at most two
P4 occur, along the two UU edges of each square. If two
occur, their common edge connects the middle UU tips of
the squares. Their union with the two disjoint squares
is a disk: glue the P4 pair along this edge and the squares
along their two-edge paths at the two ends. There are no
extra identifications, by the pairwise intersection property.
The boundary loses exactly the two middle U tips and has
length \(5+5+4+4-2\cdot5=8\), with four U, lifting C16.
Thus a=0.

B2 cannot find a free pair outside both squares; B3 with
X likewise cannot. A free B3 uses w and one U per square,
and there is at most one (two meet at w and give (10,4/5)
or share three U). B6 cannot find six free U with at most
two from each square and just w outside. Thus B≤1 and
none contains X. H3 and H4 are impossible: they require
at most zero and one U, respectively, from each square
and have only one free outsider. H7 shares three U with
a square. H5 using X has to meet a square, which was
excluded. An H5 not using X uses w and two U from each
square and cannot coexist with B3. At most one occurs,
since two H5 overlap in at least two and give (12,8) or
too many common vertices. There is no octagon: R5 cannot
be disjoint from both squares; R6/R7 can use at most
one/two U from each square plus two outsiders, too few.
Both incidences at X besides T therefore need long faces.
But (1) gives \(7m+3E\le 4+2B+2I\le8\), contradicting m≥2.

## One square

There are four free U and X outside Q. An R5 is all free
and cannot avoid Q. R6/R7 need all five outsiders,
including X, in order that they meet Q in just one/two
U (the 10-cycle must have eight U); adjoining Q and
T then gives (11,8). Thus R=0.

Any H uses at least three outside free U. Indeed H3/H4
are free and need at least three outsiders, while H5
containing X must avoid Q and so uses all four outside
free U; H7 cannot coexist with Q. P5 cannot avoid Q,
so the heavy pentagons are all P4. Each P4 uses two
outside free U when it shares a square UU edge, or
all four if it is disjoint from Q. There are at most
two of the first kind and one of the second.

If B6 occurs, it uses all four outside free U and two
U of Q (X is forbidden and intersection with Q at most
two). It excludes all other hexagons: each small hexagon
uses at least two outside free U (including B3 at X),
and the union with B6 is (10,6/7) unless overlap exceeds
two. It excludes heptagons (three outside free U), the
all-outside P4, and any square-contacting P4 (that face
needs two U of Q in addition to two outsiders, but B6
misses only one U of Q). Thus a=b=0,S=0 and the Euler
budget gives C≤2, contrary to m≥1.

Hence all B are B2/3 and use at least two outside free U:
for B3 with X this follows from being disjoint from Q.
If h is the number of P4, the twelve outside free-U slots
give \(2B+3S\le12-2h\), and when h=3 this is at most four
(the two Q-contact P4 use two outside U each and the
other P4 uses four). By (1), with \(a\le\binom h2\) and
I≤1, we get m≤1, and E=0 if h≥1. We already need m≥1.
In fact S=0: if S≥1, the same occupancy bound yields
B≤4,3,2,0 when h=0,1,2,3, respectively. The right side
of (1) is then at most 5,3,3,3, all less than seven.
If there are no P4 on Q, its two UU edges require two
distinct long neighbors (they cannot be occupied by
B2/3, which have at most one square U). If exactly
one P4 is on Q, the other UU edge must meet the lone
long face. That 9-face would have both ends of the
square edge and X, contrary to the one-U bound.

The remaining possibility has both UU edges of Q occupied
by P4. If h=3 then heavy pentagons cover all free U;
I=0, so (1) now has right side at most six, impossible.
If h=2 then all square U are on heavy pentagons and
cannot be on light P1 (light/heavy cannot meet).
At X some short face is necessary. H5 would use all
outside free U, meeting each P4 in two U and yielding
(10,7), impossible. Thus B3 contains X. Every other
B meets its free pair only by containing the full pair,
or uses the complementary outside pair, so B≤4.
With m=1, (1) requires B+I≥5, hence B=4 and I=1.
But each outside free U is then on two hexagons and
cannot be on P1. There is no available square or
outside free U for I=1, contradiction.

## No square

If all pentagons are light, a=b=0. Since each heptagon
uses at least three of the 21 free-U incidence slots,
S≤7, so the Euler budget gives C≤−12+2S≤2. This
contradicts m≥1.

Let h4,h5 count heavy pentagons, h=h4+h5>0. They use
4 or 5 free U. There is at most one P5: two would
share at least three of the seven free U. If there is
a P5, any P4 must contain the two complementary free U
and its pair of U inside P5 must be disjoint from the
inside pair of any other P4. Hence h4≤2 in that case.
Without P5, h4≤4: if five P4 exist (six would exceed
21 slots), their occupancy multiplicities are six 3's
and one 2. The ten pairs then have total overlap 19,
forcing at least nine pairs to share two U and hence a
UU edge. This would consume at least eighteen UU edge
incidences, but each P4 has only three, at most fifteen
among the five.

Every B uses ≥2 free U, every H ≥3, and every R ≥5.
Hence \(2B+3S+5R+4h4+5h5\le21\). Together with (1),
\(I\le1\), and \(2a\le h(h-1)\), this yields
\[
 7m+3E\le11-4h4-5h5+h(h-1)-4S-9R.
\]
With P5, the bound is at most six for h4=0,1,2. With
only P4, it is at most five for h4=2,3. For h4=1 or4
it is at most seven, and equality requires S=R=0,
I=1, and \(2a=h(h-1)\). But \(2B\le21-4h4\) is even,
so it is in fact at most \(20-4h4\) and the bound is
at most six. In every case m=0, contradiction.

This proves the T=1 branch. The finite lifting and occupancy
arithmetic is independently replayed with Python. The topology
is written, not Lean-formalized.
