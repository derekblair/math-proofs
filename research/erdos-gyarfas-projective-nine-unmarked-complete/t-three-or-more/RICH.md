# Nine unmarked vertices with at least five quotient triangles

Let a finite connected simple cubic graph be polyhedrally cellularly
embedded in the projective plane and have exactly nine vertices outside
its original facial triangles. If its simultaneous facial-triangle
quotient has at least five facial triangles, the original graph has
a simple cycle of length 4, 8, or 16.

Assume otherwise. Apply the [pinned contraction](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md).
The quotient is simple, cubic and polyhedral, and its simple
d-cycle with j unmarked vertices U lifts every original cycle
length in \([2d-j,3d-2j]\). Write (d,j) for that cycle.
Each facial triangle has one U and two marks M. Any raw all-U
facial triangle would already be contracted, and two meeting
triangles would give a core 4-cycle with at most two U.
Thus the quotient's T triangles are pairwise disjoint. Call
their U triangle U; the f=9−T other U are free.
For T≥7 the [existing two-free-U envelope](ENVELOPE.md)
applies, so it remains to treat T=5,6.

## Face contacts and capacities

Distinct faces meeting at any vertex share their unique common
edge. Their union disk boundary is simple, of degree the sum
minus two, retaining every vertex. A face containing a triangle
U meets its triangle on a U–M edge. These edges for different
triangles have disjoint endpoints and require separate marked
partners. Thus a d-face with j U and t of them on triangles
has \(t\le d-j\). Attaching any r of these t triangles to the
face gives a simple boundary (d+r,j): their disks are disjoint,
their contact edges are disjoint, and each meets the central
face only along its stipulated edge. At most two distinct
faces can contain a fixed pair of vertices, and if two do,
their shared edge joins them. A d-face has d distinct neighbors.

The raw U palettes for degrees 4..8 are
\[
 Q:3;\quad P:0,1,4,5;\quad B:2,3,6;\quad
 H:3,4,5,7;\quad R:5,6,7.
\]
Squares cannot have a triangle U ((5,3) after attachment)
and cannot meet a triangle at a marked–marked edge (a square
has only one mark). There is at most one square, since
f≤4 and overlapping free U in squares gives (6,4/5).
A heavy pentagon (P4/P5) uses only free U ((6,4/5));
here only P4 is possible and it is unique. A P4 cannot
neighbor a triangle, even when its U is new to the union.
A light pentagon (P0/P1) meeting one uses a free U and
attaches on the triangle's unique M–M edge (otherwise
(6,1)). No two pentagons can meet, since a surviving
pair's C8 needs at least five U, and a P1 with new U
would require a nonexistent M–M edge on P4. Nor can a
light pentagon meet a B2/B3 ((9,2..4)).
A P1 can meet at most two disjoint triangles. If it
meets two, their two disjoint M–M edges collectively use
all four marked vertices of the P1. So any other face
at the P1's free U meets one of those triangles: its
shared edge with P1 has a marked endpoint on a triangle.

A B2 uses only free U ((7,2)); B6 is impossible
((7,6) at triangle U, and f≤4). A B3 contains at most
one triangle U (attach both to give (8,3)). Call a B3
with a triangle U an anchor. Two B3 sharing any U give
(10,4/5) or too many common vertices. A B2 meeting an
anchor's free pair must use exactly that pair ((10,4)
otherwise). Thus every hexagon uses ≥2 free U, and
the anchors' free pairs are disjoint. A B anchored at
a triangle U cannot meet a square: its overlap on U
would be one (two gives (8,4)), and attaching the
disjoint square and triangle to B gives (9,5).
Every B2/B3 requires at least two U outside a square,
and a B2 cannot contain any square U.

An H3/H4 uses only free U ((8,3/4) on attaching its
triangle), and H3 cannot meet any triangle even away
from triangle U ((8,3/4)). An H7 has no marked partner,
so cannot exist with f≤4. An H5 contains at most one
triangle U (two attachments give (9,5)), so it needs
all four free U and occurs only for T=5. It is unique
and excludes all B3 (they share ≥2 free U, producing
(11,6) or too many intersections). It forbids P1
at any free U by (10,5), and excludes other heptagons
by excessive overlap. No octagon exists: R5 needs five
free U, R6 can take at most one triangle U ((10,6)
on attaching two), and R7 has just one marked partner.

The U capacities of long faces are particularly useful:
degree 9,10,11 give at most 1,3,5 U, respectively.
For degree 9, raw candidates with j≥2 have j≥6,
and j=6/7 necessarily contains a triangle U giving
(10,6/7), while j≥8 has too few marked partners.
For d=10, the raw high j≥8 have too few partners
by \(j-f\le d-j\). The same inequality eliminates
any high alternative for d=11 (all j=6,7,8 directly
lift C16). For d=12 the contact bound gives j≤8
and j=8 lifts C16. For d≥13, the contact bound gives
\(j\le(d+4)/2\le2d-17\). Thus every long face has
capacity at most \(1+2(d-9)\).

## Exact dual budget

Let Q,P,B,S count the square, pentagon, hexagon and
heptagon faces, m the long faces, \(E=\sum(d-9)\) over
the long faces, and I the triangle–pentagon edges.
As T≥5 there are no octagons and no pentagon–pentagon
edges, and triangles are disjoint. The projective
dual bipartite subgraph between triangles/pentagons
and the other faces has \(3T+5P-2I\) edges.
Its sphere lift gives twice the downstairs vertex count
minus two as upper bound. With Euler
\(P=6-3T-2Q+S+3m+E\), this yields
\[
 7m+3E\le8T-20+8Q+2(I+B)-S. \tag{1}
\]
The total U capacity of the long faces is at most \(m+2E\).
If at least three specified triangle U receive neither a
hexagon nor a heptagon (squares and pentagons never supply
them), then \(m\ge3\): every one of those U needs two
external long faces, and two faces cannot share three U.
If there are exactly three long faces and k unresolved
triangle U of this kind, each long face contains at least
k−2 of them (any absent from it must be shared by the
other two faces).

Finally, any two long neighbors of a triangle meet along
the external edge at their common triangle corner; if two
such faces have both endpoints of that external edge already
occupied by triangle U corners, they cannot share another
corner. In particular if T=6, m=3, and all six triangle U
need both external incidences from the long faces, then
each pair of long faces shares exactly two triangle U as
endpoints of its unique edge. Every triangle must then
have exactly two long neighbors, since a third long
neighbor would require another corner for one of those
long pairs.

## Five triangles and a square

The square uses three of the four free U. Every B is
excluded: a B3 with triangle U avoids Q and needs two
free U outside, a B3 without it has at least two Q-U
and gives C8 with at most four U on meeting, and B2
has the same obstruction or cannot fit outside Q.
Every H is excluded: H3 produces a forbidden C9 with
Q, H4/H5 share all three square U. P4 also shares all
three square U. Both square UU edges therefore meet
long faces of degree≥10, and these four U incidences
are in addition to the ten external triangle-U incidences.
We have m≥3. By (1) the budget is at most 38. For
m=3 the U cap is at most thirteen; for m=4,5 it is
at most ten and seven, respectively. No m≥6 fits.

## Six triangles and a square

The square uses all three free U and excludes all B and H
by the same intersection rules, so external triangle U
plus the two UU square edges demand sixteen U incidences.
A P1 meets Q at its free U and must use one of the two
MU edges of Q. Thus there are at most two such P1 and
I≤4. The budget in (1) is at most 44; for m≥4 the
total U cap is at most fourteen. With m=3 the saturated
long-pair argument forces every triangle to have exactly
two long neighbors; its remaining neighbor must be a
pentagon, giving I=6, impossible.

## Six triangles without a square

Only an H3 (all three free U) can occur, so S≤1. If
B=0, (1) gives a budget of at most 40. Then m≥3,
and if m≥4 there is only one profile capable of supplying
twelve triangle U: m=4,E=4. It forces I=6,S=0, and
leaves no U capacity on long faces for the free vertices.
They would then be incident only to pentagons, impossible
since these are independent. If m=3, all long faces
contain at least four triangle U, so d≥11 and E≥6.
Thus E=6, all d=11, I=6 and S≤1. Each triangle has
only two long neighbors by saturation. If S=0 then
P=3 and the map has twelve faces; a degree-11 face
would have to meet all six triangles. If S=1 then
three distinct P1 each meet two triangles (I=6) and
use the three free U. The H3 contains all three free
U, so it meets a P1 at its free U and therefore touches
a triangle, impossible.

If B>0, the number β of free U used by B is 2 or 3.
For β=2, B≤2 (a shared free pair), I≤2; for β=3,
B≤4 (free incidence) and I=0. Thus I+B≤4.
At most one anchor exists. There is a need for at
least eleven external triangle-U incidences on long
faces, so m≥3; with m≥4 the U cap from the budget
of 36 is at most eight. For m=3 refine the incidence count. If no anchor exists, all six
triangle U are unresolved and each long face needs
four; thus E≥6, impossible at m=3. With one anchor,
every B uses its free pair because f=3. Thus β=2,
B≤2 and I≤2. If B=1, (1) gives budget at most 34.
The two free vertices on that one B each require
two further incidences that cannot be pentagons, and
the third free vertex has at most one P. If B=2, the
two paired vertices each need one further incidence
and the other free vertex at least two nonpentagon
incidences. In either case at least four free incidences
are needed outside B and P. An H can supply at most
three, only if S=1. Thus if S=0, long faces need
at least fifteen U, impossible with E≤5.

If S=1, its H3 uses all free U. It cannot touch any
triangle. All eleven required triangle-U incidences
and at least one further free incidence now lie on
long faces. The budget becomes at most 35, so E≤4.
The capacity is at most eleven, contradiction.
This excludes all B>0 cases.

## Five triangles without a square

If P4 exists, it uses all four free U, excluding H
(≥3 shared) and B (B would meet it at ≥2 free U,
with a forbidden 9-cycle unless already excessive
overlap). It also blocks all free U from P1, so I=0.
The dual budget is twenty, m≤2, impossible. Hence
all pentagons are light.

An H5 would use all four free and one triangle U.
As above it excludes B3, other H and all P1. It then
allows only B2, B≤4 from the remaining free incidences.
The budget is at most 27, and m≥3 is needed for the
four unresolved triangle U. Thus m=3,E≤2, cap≤7
instead of the nine external triangle-U incidences
needed. So every H uses only free U.

Let β count free U on B. If β=0, I+B≤5; if β=2,
B≤2,I≤4; if β=3, B≤4,I≤2; if β=4, B≤6,I=0.
Thus (1) bounds the budget by 32. Since at most two
anchors exist, \(m\ge3\), and the U cap for m≥4 is
at most six, below the eight external incidences required.
So m=3. Write k for the number of anchored triangle U.

If k=0, the cap m+2E≤9 is below ten. If k=2, the
two anchor pairs cover all free U, so I=0 and B≤4
(any hexagon must be on one pair). The budget is at
most 28 and the cap at most seven, below eight.

If k=1, each long face contains at least two
unresolved triangle U, so d≥10 and E≥3, forcing
E=3. The U cap of nine is fully used by triangle U;
none of the long faces contains a free U. The budget
requires I+B≥5. The anchor's pair forces all B to
use it or the complementary free pair. If both pairs
are used, B≤4 and I=0, impossible. Thus all B are
on one pair, B≤2 and I≤4. Each free U outside this
pair has at most one pentagon incidence, no hexagon
and no long face, so needs at least two heptagons.
Therefore S≥2. In (1) this forces S=2,B=2,I=4,
so both free U outside the hexagons lie on P1 that
meet two triangles each. Any heptagon through such
a free U meets a triangle via its P1, thus cannot
be H3. The two heptagons would both have to be H4,
but would then share all four free U. Contradiction.

This settles only T≥5 in the nine-unmarked case.
The topology is written, not formally in Lean.
