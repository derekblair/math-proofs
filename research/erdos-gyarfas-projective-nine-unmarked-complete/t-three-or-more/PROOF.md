# Nine unmarked vertices and three quotient triangles

Let G be a finite connected simple cubic graph polyhedrally cellularly
embedded in the projective plane, with exactly nine vertices outside
facial triangles. If the quotient from simultaneous facial-triangle
contraction has exactly three facial triangles, then G has a simple
cycle of length 4, 8, or 16.

Assume none occurs. Use the [pinned contraction](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md)
and the [preceding face-union conventions](FOUR.md). A quotient d-cycle
with j unmarked U is written (d,j) and lifts all lengths in
[2d−j,3d−2j]. The three quotient facial triangles are disjoint
and each contain one U and two marks. The other six U are free.
As in FOUR.md, pair unions of touching faces have simple boundaries
retaining all vertices, three-face cubic corner unions lose exactly
the common vertex, and attaching two disjoint disks to one face gives
a simple boundary of length the sum minus four. Any fixed vertex
pair lies on at most two faces (if two, their common edge joins it).

## Extra restrictions for six free U

Use Q/P/B/H/R for square/pentagon/hexagon/heptagon/octagon types,
with a U-count subscript. Q contains three free U, is disjoint
from every triangle and every other square, so Q≤2 (also used for
the corresponding count). P4/P5 are heavy and use only free U.
There are up to three P4 (their complements in the six free U
are disjoint), or a unique P5 and no P4. Light pentagons P0/P1
cannot meet any pentagon or hexagon. Only P1 with a free U can
meet a triangle, at its unique MM edge, and one P1 meets at most
two. In particular letting I count triangle–pentagon edges,
\(I\le3\).

B2/B6 contain no triangle U, and B3 contains at most one (attach
both triangles to obtain (8,3)). An anchor is a B3 with a triangle
U. Two B3 cannot share any U (pair (10,4/5) or too many common
vertices). Any B2 touching an anchor's free pair must contain
that entire pair, or the pair union is (10,4). Every B uses ≥2
free U. B2 cannot meet a heavy P at U (pair (9,4/5) for P4, and
P5 requires a shared UU edge giving (9,5)). A B3 meeting P4
can share at most one U ((9,5) on sharing two), while B3 meeting
P5 must share exactly two (the common edge must be UU).

H3/H4 use only free U and H3 cannot meet any triangle even away
from U: the merged 8-cycle would contain at most four U.
H7 cannot occur (it lacks a marked partner for any triangle U
and seven free are unavailable). An H5 carries at most one
triangle U (attaching two gives (9,5)), so uses ≥4 free U.
There is at most one H5, because two would share at least three
free U. It forbids P1 on any of its U ((10,5)), and any B3
sharing U with it (their union is (11,6/7) if overlap ≤2).
B2 must lie wholly on its free set or wholly outside ((11,6)
otherwise).

R5 is all free, R6/R7 have at most one triangle U (two
attachments to R6 give (10,6); R7 has one marked partner).
So each R has ≥5 free U and is unique. R6/R7 block P1 on
all their free U ((11,6/7)).

At any triangle U at least one external incident face is long:
the potential short neighbors B3/H5/R6/R7 cannot occur in pairs
there. For a pair of lengths d,e with j,k U, the cubic corner
with the triangle gives length d+e−3 and U count j+k−2−ε,
where ε is one if the common nontriangle spoke ends at U. Cases
with j+k−1−ε>9 cannot overlap so little. Among the other cases
the interval always lifts a target: B3+B3 gives (9,3/4);
B3+H5 (10,5/6); B3+R6/R7 (11,6/7/8); H5+H5 (11,7/8);
H5+R6 (12,8). Other combinations would require ≥3 overlap.

A 9-face containing triangle U has at most one U. The raw
possibilities ≥2 start at 6,7,8,9. Values 6/7 give forbidden
(10,6/7) adjoining a triangle, and 8/9 need more marked
partners than available because only six free U exist.
A large 9-face without triangle U may use exactly six U,
but not if Q exists (intersection in three U). A 10-face
has at most three U: raw j≥8 needs at least two triangle
U; j=9 has too few partners, while j=8 could attach both
triangles giving (12,8). An 11-face has at most five U
(the raw high j=9 would need three marked partners).
For higher degrees we will only need that any face holds
at most three triangle U.

Write Q,P,B,S,R also for the respective face counts, m for long
count, \(E=\sum_{\rm long}(d-9)\), and a for pentagon–pentagon
edges. By Euler \(P=-3-2Q+S+2R+3m+E\). The bipartite cut of the
simple projective dual from triangles and pentagons to all other
faces has \(9+5P-2I-2a\) edges, hence the sphere lift gives
\[
 7m+3E\le4+8Q+2(I+B+a)-S-4R. \tag{1}
\]

## At least one square

An R5 must meet a square in U since it uses five free U.
On meeting, a square–octagon 10-cycle needs at least eight U
to survive; so R5 is impossible, and R6/R7 must use at least
five U outside Q. But there are at most three free U outside
Q and R has at most one triangle U. Thus R=0. Any B needs
≥2 outside-Q U, a B2 avoids Q, and an anchor avoids Q (attach
Q plus its triangle to B3, with just one common U between
B3 and Q, to get (9,5)). A B6 would share all three Q-U.

An H3/H4 requires at least three outside free U by its
9-cycle on meeting Q. An H5 with triangle U cannot meet
Q (attach Q and its triangle to get (10,6/7)); avoiding
Q requires four outside free U, unavailable. A free H5
also needs ≥3 outside free.

If Q=2 they partition the free U, hence B=S=R=0. P5
must avoid both Q (a UU shared edge yields (7,6)).
P4 can only use two U per square. At most one exists:
two give the same [two-square four-face disk](TWO_SQUARES_REFERENCE.md),
with boundary (8,4) (their shared edge joins the squares'
two middle UU tips). Thus a=0. All six external triangle-U
incidences need long, so m≥3; the budget ≤26 forces
m=3,E≤1. The two degree-nine and at most one degree-ten
faces supply at most five of those incidences, contradiction.

If Q=1, there are three outside free U. Every H uses
all three (and no triangle U), hence S≤1. Every B uses
≥2 outside free, and at most one anchor exists (two
disjoint anchor pairs cannot fit), so at least one long
face contains two triangle U when m=2: at least two
triangle U need both external incidences on those two
long faces. In fact both long faces must then have degree
≥10. Necessarily m≥2.

P5 cannot avoid the square. Every heavy P4 uses two
U in Q and two outside; there are h≤2. The outside
slot bound is \(2B+3S+2h\le9\).
If h=2, both P4 together cover all six free U, so I=0,
and a≤1, B≤2. The dual budget ≤18 is below 21
for m≥3 and below 20 for m=2 with both degrees ≥10.
If h=1, every H intersects P4 in its two outside free.
For H3/H4 this gives (10,5/6) at overlap two, and
H5 uses two square U which add a third coincidence.
So S=0. Every B2 is impossible since it would meet
P4 at U, and every B3 must use the sole outside free
not on P4 (otherwise it shares two), giving B≤1.
The budget ≤20 now gives m=2 and both faces of degree
ten. The other square UU edge (not occupied by P4)
requires two U slots in a long face, in addition to
≥5 triangle-U slots, exceeding six.
If h=0 and H5 is present it uses all three outside
free and cannot coexist with any B3: overlap at least
two outside U gives (11,6) or too many shared vertices.
All three triangle U need both external incidences from
long faces, so m≥3. With S=1 the outside slots give
B≤3, and the budget ≤23 forces m=3,E=0. Their three
triangle-U slots are too few.
If H5 is absent, both Q UU edges require distinct
long faces (B and H3/H4 have at most one square U).
Both long degrees are at least ten, so E≥2. The full
budget ≤26 excludes m≥3.
For m=2 an anchor is necessary and forces all B onto
its pair, giving B≤2, total budget≤22, and d=10 on
both faces. Their combined U cap six is less than four
from Q edges plus at least five external triangle-U
incidences. All square cases are excluded.

## No square: B6, a heavy pentagon, or an octagon

B6 uses all six free U. It excludes every other B:
B2 or an anchor intersects its two free U, giving
(10,6/7), and free B3 or B6 share ≥3. It also excludes
H/R/heavy P by overlap, and any P1 given the UU shared
edge, so I=0. Equation (1) then has RHS six, contradicting
at least one long face at every triangle U. Hence no B6.

A heavy P excludes R (at least 4+5−6=3 shared free)
and H5 (at least two overlap, giving (10,j≤7)
or ≥3 overlap). If there are ≥2 heavy, they are P4
and cover all six free. So I=0 and no B2. A free on
both of two P4 cannot be on an anchor: the anchor's
other free belongs to at least one of the P4, giving
two common U. Thus B3 can only be anchors, using at
most the four not-shared free, so B≤2. With three P4
every free belongs to two and no B3 fits (at least
four incidences versus at most one per heavy face).
With h=2,3, respectively, the budget is at most 10,
and at most one long face is possible. Any sole long
face requires three short suppliers, impossible.

A unique P5 permits only B3 (B2 cannot avoid P5).
If there were three B3, they are U-disjoint and must
each use exactly two free, hence be anchors. Each
anchor needs both free in P5 to share UU, impossible
for three. Thus B≤2, I≤2 (one free outside P5),
and budget≤12, m≤1. No three short suppliers.
With a unique P4, each B2 uses its omitted pair, and
each B3 uses at least one omitted free. If a B3 uses
exactly one omitted free it excludes B2 by (10,4),
and at most two B3 occur by disjointness. Otherwise
each B lies on the omitted pair, at most two. Hence
I+B≤5, budget≤14. At m=2 the d9 pair supplies at
most two triangle-U incidences (need at least three);
with m≤1 there aren't three short suppliers. This
exhausts the heavy cases.

For the remaining octagon case all pentagons are light.
An H5 shares ≥3 free with R and is impossible.
If R5, it supplies no triangle U. For I>0 at least
one free U cannot be on a B (lies on P1). Among β≤5
free used by B, at most one is not on R5, so at most
2β+1 free slots go to B, giving B≤5 and I+B≤8.
For I=0, B≤6 from remaining free incidence. Thus (1)
gives budget≤16, m≤1 (two degree-nine faces cannot
supply three TU). The sole long face needs three
anchors, with three disjoint free pairs partitioning
all free and making I=0. Every B is on one of those
pairs. R5 contains both U of at least two pairs,
and those two pairs support only one B each. Even
allowing two on the third, B≤4 and budget≤8, too
little for a long face of degree≥10 (needs all three TU).

R6/R7 blocks P1 at its ≥5 free. If I>0 then I≤2 and
B≤5 (all B free in R's five free, each with two
remaining slots), and if I=0 B≤6. Budget≤14, m≤1
because m2 would give degree-nine faces, too few slots.
A sole long face requires ≥2 anchors, as R supplies
one TU at most. Every B must then be on one anchor
pair or their complementary pair. At most one of
the three pairs isn't wholly on R, so B≤4 if I=0.
If I>0, the omitted free cannot be on B, leaving
no complementary pair and only one B per anchor
pair (R contains both). Thus B≤2, I≤2. In either
case budget≤8, again too small for d≥10.

## All light, no square or octagon

Put β for the number of free U on B. Then
\(I\le\min(3,2(6-\beta))\),
\(B\le\lfloor3\beta/2\rfloor\) and B≤2 if β=2
(shared pair). Thus I+B≤9; (1) gives m≤3.
If m=3, E=0, so each TU must have exactly one short
external supplier. Three shorts can only come from
three anchors: H5 uses at least four free and at most
one B3 can be disjoint from it. Three anchors cover
all free, make I=0, and pin each B to one of their
three pairs, so B≤6, budget≤16, contrary m=3.

If m=1 the same three anchors are necessary; hence
every pentagon is P0. Euler gives \(P=S+E\) and E≥1
(the sole long contains all three TU). A P0 can meet
neither B, T, nor another P, hence it needs five
neighbors from the H and the sole long, so S≥4.
But \(3S+2B\le18\) and B≥3 force B=3,S=4, giving
budget≤6, impossible. We are left with m=2, where
E≤2 from the original bound 22−S.

With zero short suppliers both L would contain all
three TU. With exactly one, both L contain the two
unresolved TU, so both d=10, E=2. If the short supplier
is H5, B2 is either on its free set or outside, and
there are no B3 carrying any TU. Any B3 at all must
avoid H5 on U, impossible since there are at most
two free outside. If outside B occur then they
use the whole outside pair, I=0 and B≤4+2=6;
otherwise B≤4 and I≤3. Thus I+B≤7, short of eight
required by budget cost20. If the short is B3, its
pair forces every other B to use it or avoid it.
For β=2,4,5,6 the bounds on I+B are 5,7,8,8,
respectively (β=3 impossible). Reaching cost20
forces S=0 and either β5,B6,I2 or β6,B8,I0.
The d10 pair has just one free slot after its
at least five triangle-U incidences. In the first
case the free U outside all B needs two non-P
incidences, both long. In the second case the
anchor pair is on exactly two B (the other four
free yield at most six B), and its two members
need one long each. Both exceed the free capacity.

With two short suppliers, they are either two
anchors, or H5 and an anchor disjoint from it.
Two anchors pin all B to their pairs or the
single complementary pair and give I+B≤6 (if
the complementary pair is used then I=0, else
B≤4 and I≤2). H5 plus an anchor also has I=0
and B≤4+2=6, from its four free's remaining
slots and the anchor pair outside. In either
case budget≤16, E=0 and only two long TU slots
are available, below four. Three short suppliers
would again mean three anchors, giving I+B≤6,
and E=0 cannot cover at least one incidence at
each of the three TU. This exhausts m=2.

Together with FOUR.md and RICH.md, this settles exactly
nine unmarked vertices whenever T≥3. Remaining branches
with T=0,1,2 are not claimed. Topology is written; the
arithmetic is replayable and is not a Lean proof.
