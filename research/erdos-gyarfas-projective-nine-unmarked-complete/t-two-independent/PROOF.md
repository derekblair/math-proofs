# Nine unmarked vertices and two quotient facial triangles

Every finite connected simple cubic graph polyhedrally cellularly
embedded in the projective plane, with exactly nine vertices outside
its facial triangles, has a simple cycle of length 4, 8 or 16 if
simultaneous contraction produces exactly two facial triangles.

Assume otherwise. Use the [contraction and cycle lift](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md)
and [boundary conventions](../t-three-or-more/PROOF.md). A simple length d cycle
with j unmarked U lifts the interval [2d−j,3d−2j], and is
denoted (d,j). Each quotient triangle has one U and two marks
M, and the triangles are disjoint. Call their U triangle U
and the seven others free. Two faces meeting at any vertex
share one edge and no further vertices, so their boundary
union is a simple cycle of length sum minus two. For three
faces at a corner the length is sum minus six, losing only
the common vertex. Two disjoint face disks can attach to a
third along disjoint edges, giving boundary length sum
minus four. In particular, any two distinct vertices belong
to at most two faces (if two, they share the joining edge),
and a face has as many distinct neighbors as its degree.

## Common restrictions

The free/special short palettes follow from the same interval
rules as THREE.md; the only new possibilities using seven
free U are H7 and changes in large U counts on long faces.
For clarity the necessary rules are these:

- Q uses three free U and does not meet a triangle (no
  available MM edge and (5,3) if meeting at U). Two Q have
  disjoint U sets and cannot meet at all; so Q≤2.
- P4/P5, called heavy, use only free U (adjoin T at U for
  (6,4/5)), and do not neighbor a triangle (P4 union
  (6,5) or P5 has only UU edges). Light P0/P1 never meet
  another P or any B, by the shared-edge and pair
  interval tests: the P–P core C8 needs ≥5 U, and the only
  prospectively matching P4/P1 pair with that count would
  need an MM edge on P4; B2/B3 plus light P gives (9,2..4),
  and B6 has only UU edges. A P1 meeting a triangle uses a
  free U and that triangle's unique MM edge, so I≤2.
  Any B2 must be U-disjoint from heavy P (a shared-edge
  union gives (9,4/5) unless already impossible), any
  B3 can overlap P4 in at most one U ((9,5) otherwise),
  and when B3 meets P5 it uses a shared UU edge and thus
  two U there. B6 cannot coexist with any heavy P
  because six free U plus four or five free U intersect
  in at least three among seven.
- B2/B6 cannot use triangle U (attaching its triangle
  yields (7,2/6)); B3 cannot use both (attach both for
  (8,3)). An anchor is a B3 with one triangle U. Two B3
  cannot share U ((10,4/5) or excessive intersection).
  If B2 meets B3 at U, it uses a U pair in B3 ((10,4)
  otherwise). A B2/B3 uses ≥2 U outside a square; B2
  avoids it entirely; and an anchor also avoids it, since
  adjoining square and T gives (9,5) if they meet.
  Thus every B uses ≥2 free U, and in a square case every
  B2/B3 uses ≥2 outside free.
- H3/H4 use only free U by (8,3/4) after attachment.
  H7 has no marked partner for a triangle U, so is all
  free. H5 can contain at most one triangle U (attach
  both for (9,5)), thus uses ≥4 free. It is unique:
  intersection one or two with another H5 would give
  (12,9/8), both forbidden. H5 and B3 cannot meet at U
  (their pair is (11,6/7) or they share too many vertices),
  and P1 cannot meet H5 at U ((10,5)). Any H uses at least
  three free vertices. It needs at least three U outside
  any given Q to avoid (9,j≤5) on contact. If H5 uses a
  triangle U, it avoids Q entirely: attaching Q and that
  triangle gives (10,6/7) otherwise.
- R5 has only free U ((9,5)); R6 has at most one triangle
  U (attach both for (10,6)); R7 has at most one marked
  partner. Thus every R uses ≥5 free U. With Q and R
  touching, their 10-cycle needs at least eight U;
  hence R5 cannot meet Q and R6/R7 overlap it in at
  most one/two U.
- At a triangle U, at most one short face supplies an
  external incidence. The candidates B3/H5/R6/R7 cannot
  occur in pairs there by the cubic corner interval:
  two colors with j,k U and degrees d,e give boundary
  (d+e−3,j+k−2−ε), where ε counts U at the third
  spoke endpoint. With j+k−1−ε≤9, every case hits a
  target; higher union U counts are impossible.
  Thus each triangle U needs at least one long face.
- No 9-face can contain both triangle U. Raw j≥2
  could be 6/7/8/9; 6/7 hits on one attachment,
  and 8/9 cannot supply two marked partners.
  A 10-face with both triangle U has at most three U:
  j=4..7 hits directly, j=8 hits after both attachments
  ((12,8)), and j≥9 lacks the two partners.

Use Q,P,B,S,R for face counts of degrees 4 through 8 and m
for long faces (d≥9); define \(E=\sum(d-9)\), \(C=6m+4E\).
Let I,a,b count triangle–pentagon, pentagon–pentagon,
pentagon–hexagon edges. Euler gives
\(P=-2Q+S+2R+3m+E\). The pentagon edge-incidence inequality
and the simple projective dual bipartite cut from T/P to all
other faces give respectively
\[
 \begin{split}
 C&\le I+14Q+2S-2R+2a+b,\\
 7m+3E&\le-4+8Q+2(I+B+a)-S-4R.
 \tag{1}
 \end{split}
\]
For the dual, the cut has \(6+5P-2I-2a\) edges and at most
twice its vertex count minus two (apply the sphere double
cover). Always m≥1; with m=1 its long face contains both
triangle U and has degree at least ten. It still needs
a short supplier at both triangle U.

## Two squares

The square triples leave one outside free U and the two
triangle U. B2/anchors cannot use enough outside free; a
free B3 is possible only with the outside free and one
U per square, hence B≤1; B6 cannot use enough free while
sharing ≤2 with each square. H3/H4 cannot fit with at most
zero/one free U per square; H7 overlaps ≥3. H5 at a triangle
U would have to avoid both squares, impossible. Free H5
would contain the sole outside free and two U per square;
there is at most one, and it excludes B3. R5 cannot avoid
both squares. R6/R7 can take at most one/two U per square
plus at most two outsiders (one free and at most one
triangle U), so no R. P5 must avoid both Q (overlap one
requires MU, overlap two gives (7,6)), impossible. Each P4
uses two U per square (overlap one gives (7,6); avoiding
one square would require all three U of the other). At
most one occurs by the [four-face disk](../t-three-or-more/TWO_SQUARES_REFERENCE.md),
so a=0. Both external incidences at both triangle U must
be long. Yet (1) bounds the dual budget by eighteen,
forcing m=2; both long faces need degree ≥10, cost twenty.

## One square

The outside free vertices number four. R5 cannot avoid
the square. R6/R7 need at least five U outside it, so they
must include all four outside free and one triangle U.
As R contains at most one triangle U, this makes the
square–octagon intersection exactly one/two U respectively.
Their 10-cycle has eight U, and attaching the triangle gives
(11,8), forbidden. Thus R=0.

H3/H4 use at least three outside free. H5 with triangle U
must avoid Q and uses all four outside free, while free H5
uses ≥3 outside free. H7 is impossible as it shares all
three Q-U. Thus every H uses ≥3 outside free. Any H5
excludes B3 (every B3 uses ≥2 outside free, so they meet).
B6 cannot coexist with Q: it is all free and could use two
square U and all four outside. In that event it excludes
every H (shares ≥3 outside free), every B2/B3 (shares both
outside free, giving (10,6/7) or excessive overlap), and
every heavy P4 (a square-contacting P4 needs two square U
and two outside, so at least three shared). It prevents
P1 through six of the seven free vertices; only I≤2 is
needed. With B=1 and no other short supplier on either
triangle U, m≥2, outside the budget ≤10. So assume no B6.

P5 cannot avoid the square (only four outside free).
A P4 either uses two Q-U and two outside free, or all
four outside free (overlap one produces (7,6)).
There are at most two Q-contacting P4 and one outside P4,
so h≤3. Since every B uses ≥2 outside free,
\[
 2B+3S+2h\le12,
\]
strengthened to \(2B+3S\le4\) for h=3 because their outside
incidences total eight. All-unmarked endpoints of the
square's two UU edges require outside neighbors with ≥2
square U. Neither B2/3 nor H3/4 can fill such a slot,
nor can light P or T. A long neighbor on a square UU
edge has degree at least ten: a 9-face with 6/7/8/9 U
might contain two square U, but if it contains a triangle
U then only eight is possible (one attachment excludes
6/7 and marked partners exclude nine), and that eight
would include at least three square U or both triangle
U, impossible. If it has no triangle U then it uses
6/7 free U and cannot avoid either the shared two-plus
case's forbidden (11,7/8) or excessive intersection:
on a shared UU edge with Q the union has \(j+1=7/8\)
U and length 11. Thus all long square UU contacts
are on d≥10 faces.

If h=0 and H5 is absent, both square UU edges require
distinct d≥10 long faces. The budget is at most twenty,
so equality forces m=2,d=10 each, I=2,B=6,S=0.
These two faces have six U capacity (the same upper
bound three even for any 10-face here: raw 8/9 need at
least one/two triangle U, j=9 one mark impossible, and
if j=8 contains just one triangle U its seven free
would share all three Q-U). Four U slots are already
on the square edges, so both triangle U must be
anchored. Their free pairs are disjoint and consume all
four outside free; every B then uses one of their two
pairs. Each pair lies on at most two faces, so B≤4.

If h=0 and H5 is present it excludes every B3. It provides
at most one of the four needed external triangle-U
incidences, so m≥2. The budget is at most fifteen
(B≤4, S≥1, I≤2). This forces both long faces to have
degree nine. At most one UU square edge is on H5, so
the other needs a long neighbor of degree at least ten,
contradiction.

If there is an all-outside P4, B and H are excluded: all
meet it in ≥2/3 free U, forcing a forbidden 9-cycle
with B2/B3 or excessive intersection with H. For h=1,2,3
the RHS of (1) is then at most fourteen, using I≤2
(and when h=3 all free U lie on heavy faces, so I=0,
and the RHS is at most ten). If m=2 at this budget
all long faces have degree nine, whose triangle-U cap
is one each; no short supplies triangle U, so two
faces cannot supply four incidences. If m=1, two
short incidences are likewise absent.

If h=1 and P4 contacts Q, B2 can only use its omitted
outside free pair. Each B3 uses at least one member
of that pair; at most two such B3 can occur, and a
B3 using one member excludes B2 ((10,4)), while a
B3 using the full pair allows at most one B2. Hence
B≤2. The budget is at most twelve, so m=1 and the
sole long face has degree ten. This needs two short
suppliers at triangle U. An H5 would supply at most
one and excludes B3, so H5 is absent. The long face
needs both triangle U and both endpoints
of the remaining square UU edge, impossible for the
3-U cap for a 10-face containing both triangle U.

Finally suppose two P4 each meet Q, with no all-outside
P4. Their square contacts are the two distinct UU
edges; their outside free pairs may share at most
one vertex. B2 is impossible (it would need two free
outside both P4); disjoint B3 outsider pairs give B≤2.
An H5 at triangle U would need all four outside free,
and would meet either P4 in at least two U, yielding
(10,7) or too many common vertices. Thus the budget
is ≤14; if m=2 both long faces are 9-faces and each
can supply at most one triangle U. Both for m=2 and
for m=1 we therefore need both triangle U on B3
anchors. Their disjoint outside pairs partition the
four outsiders.

Glue the P4 disks along their common edge (they
share the middle UU tip of Q), and Q along its two
consecutive overlap edges to this disk. The result
has a simple boundary of length eight, removing just
the middle Q-U tip from its boundary.
If the P4 outside pairs are disjoint, their shared
edge is MU and they share the same unique M. An
anchor's outside pair cannot be contained in a
single P4, so it splits among them. Its two shared
edges with them must then be MU through that
common M. They are consecutive on the boundary
of the disk, so attaching the anchor yields length
\(8+6-4=10\) with seven U (the old boundary had
six U and only its triangle U is new; common M
drops). This is forbidden. If the P4 outside pairs
overlap at v, their common edge joins the middle
Q tip to v. One anchor must use v and the sole
outside free w omitted by both P4; every other
outside free belongs to some P4 already meeting
this anchor at v. This anchor attaches to the
boundary at the two edges through v, losing v
and adding w and triangle U. The old boundary
had five U, so the new is (10,6), forbidden.
All gluings here attach along the specified one
edge or two consecutive edges; anchor and Q
are disjoint, and each other pair shares exactly
one edge, so there is no extra identification.

## No square

If all pentagons are light then a=b=0 and
\(C\le2+2S-2R\). The free incidence bound
\(2B+3S+5R\le21\) gives the dual upper bound
\(21-4S-9R\). If m=1 then d≥10 and C≥10,
so S≥4+R, leaving dual bound at most five.
If m≥2, C≥12 demands S≥5+R, leaving at most
one. Both contradict (1).

Now a heavy P excludes every R: overlap in
free U is ≥2; if exactly two for P4/R5 or
P4/R6 their 11-cycle has 7/8 U, and all
other overlaps exceed two. An H5 supplying
triangle U would use four free U, and can
meet each P4 in at most one (otherwise
(10,7) or excess intersection).

Let h4,h5 count heavy types, h=h4+h5.
There is at most one P5 (two on seven free
share ≥3). If P5 occurs, every P4 uses two
U in it and both omitted free U (they meet
via UU); thus the P4 use disjoint pairs in
P5, at most two such faces. If all heavy
faces are P4, there are at most four: five
force free occupancies (3,3,3,3,3,3,2),
so their ten pair intersections sum to
19, at least nine pairs sharing two U.
Five P4 have only fifteen UU edges
counted with multiplicity, fewer than
the eighteen pair-contact incidences.
All P4 pairs meet since 4+4>7.

With at least two P4 and no P5, their
union contains at least six free. No B2
fits and there can be no H5 supplying a
triangle U (its four free would meet the
two P4 in at least three U altogether,
exceeding one per heavy). There are
up to three B3 by disjointness.
If h=2 and I>0 then the lone free omitted
by heavy faces lies on P1 (heavy union
otherwise covers all), so cannot lie on
B. Then no B uses a free in both P4
(every other free is on some P4 and
would force a second shared U). Thus B
uses only the four unshared free, B≤2,
I+B≤4. If I=0 also I+B≤4. Dual budget
≤6 since a=1, impossible.
If h=3 and I>0 then all three P4 lie
in the six free off P1. Every one of
these six occurs twice, so a B3 with
two free would exceed its one-U overlap
limit across the three P4. Thus B=0,
I≤2, a=3 and budget≤6. If I=0 then B≤3
and budget≤8, permitting only one
degree-nine long face, which cannot
contain both triangle U.

If h=4, I=0 because four P4 don't fit
on six free. Free occupancy leaves only
five slots, so B≤2. The budget permits
at most one long (≤12), and both short
suppliers need to be B3 anchors.
A P4 cannot contain one free U from each
anchor. If it did, each anchor meets it on
an MU edge (one common U), using its unique
mark. The three faces therefore meet at that
cubic corner, with the two B3 faces disjoint
on U (they share a marked–marked edge at the
corner). The union boundary has length
\(5+6+6-6=11\) and \(4+3+3-1-1=8\) U, since
the common corner is marked. This lifts C16.
Each P4 can use at most one U of the four
anchored free U (it cannot use both from one
anchor either, by (9,5)). Thus its other
three free vertices come from the remaining
three free U. Across four P4 the
explicit count is at most \(4+3\cdot3=13\):
at most four incidences on the anchored set,
and at most nine on the other three by
cubicity. But four P4 require sixteen.

With just one P4, a B2 uses two omitted
free (three available), and any B3
uses at least one omitted free.
If a B3 uses exactly one omitted,
the B2 must avoid that vertex by
(10,4). They can only use the two
other omitted free, with at most two
B on that pair. A B3 using exactly
one of those would remove the B2
option, and a B3 using both already
occupies one of the two pair slots.
This gives B≤3 in this case, and
if no B3 with just one omitted exists,
a B3 with two omitted allows only
a B2 on that pair (at most one more).
A B3 with all three omitted allows
at most one B2 per pair, so B≤4.
If there is no B3 then B≤4 by the
nine free slots off P4. If I>0,
one omitted free is unavailable
to B, leaving two omitted; with a
B3 using one, B2 is impossible,
and otherwise all B use the pair,
so B≤2. Thus always I+B≤4, budget
≤4, impossible.

With just one P5, B2 uses the omitted
pair. Every B3 has precisely two U
in P5 and can add either one omitted
free or a triangle U. A free B3
excludes B2 on the omitted pair
((10,4)), while anchored B3 have
disjoint pairs inside P5, at most
two. Thus B≤4 if I=0 (if no B2,
at most three B3 by U-disjointness).
If I>0, the omitted pair is unavailable
to B2, and at most one free B3 remains,
so B≤3 and I+B≤5. The budget ≤6
is too small. If P5 has one/two P4,
all free are covered, I=0 and no B2.
Each B3 uses two in P5 and the B3
are disjoint, hence B≤2. With at
most a=binom(h,2)≤3 the budget
is again at most six.

This settles T=2. With THREE.md, FOUR.md and
RICH.md, all T≥2 at u=9 are covered by these
packets. Topology is written, not Lean-formalized.
