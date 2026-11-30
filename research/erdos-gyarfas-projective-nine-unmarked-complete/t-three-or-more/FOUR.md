# Nine unmarked vertices and four quotient triangles

Every finite connected simple cubic graph with a polyhedral cellular
embedding in the projective plane and exactly nine vertices outside
its original facial triangles has a 4-, 8-, or 16-cycle when the
first quotient has exactly four facial triangles.

Suppose no such cycle. Use the contraction and boundary conventions
of the [T≥5 proof](RICH.md), which also proves that separate richer
range. The four quotient triangles are disjoint, each with one
unmarked triangle U and two marks M. There are five remaining
unmarked vertices (free U). Write (d,j) for a simple quotient
d-cycle with j U; it lifts all original lengths in [2d−j,3d−2j].

## Common rules

Distinct faces touching at a vertex share exactly one edge and
their union is a disk with simple boundary length the sum minus
two, preserving all vertices. Two disjoint faces attached to a
third along edges give a simple boundary length the sum minus
four. This applies in particular to attaching disjoint triangles
touching a given face at their triangle U. The shared edge
has a marked partner, and each such attachment uses a distinct
marked partner, adds one edge to the union boundary and retains
its total U count. Thus \(2j\le d+5\) on any d-face with j U.

The palettes Q3, P0/1/4/5, B2/3/6, H3/4/5/7, R5/6/7
follow from the lifting interval. The following rules use the
same face-union reasoning as the preceding rich proof:

- Squares have only free U, do not meet triangles (which would
  require an MM edge), and cannot meet each other ((6,4/5) or
  no possible common MM edge); there is at most one.
- Heavy pentagons P4/P5 use only free U; at most one exists
  (two 4-sets on five free U already intersect ≥3). They never
  meet a triangle. A light P meeting a triangle must be P1
  with a free U and the triangle's unique MM contact, so
  \(I\le4\), where I counts triangle–pentagon edges. One P1 can
  supply at most two of them, and if it supplies two, every other
  face through its free U meets a triangle (all four of its
  marks are endpoints of the two disjoint triangle contact edges).
  Pentagons are independent; a light P cannot meet any B2/3
  by the pair 9-cycle.
- B2 is entirely free; B6 cannot contain triangle U and won't
  fit among five free U. A B3 contains at most one triangle U
  (otherwise attach both to obtain (8,3)); if it has one,
  call it an anchor. Two B3 sharing any U give (10,4/5) or
  too many shared vertices. A B2 with just one U on B3 likewise
  gives (10,4). Consequently anchors have disjoint free
  pairs, and each B uses ≥2 free U; if it touches an anchor's
  free pair its free set is exactly that pair. A B needs ≥2 U
  outside any square or their union gives a forbidden (8,j≤4).
  An anchor cannot meet a square (attach the square and T to
  B3 to get (9,5)); it needs two outside free in a square case.
- H3/H4 use only free U; H3 cannot meet a triangle at all
  ((8,3/4)). H5 contains at most one triangle U (two
  attachments give (9,5)); if it exists it uses at least four
  free U and is unique, since two would already share three
  free. H7 lacks a marked partner and cannot fit among the
  free U. H5 forbids P1 on its free U by (10,5), and any B3
  intersecting it at U by (11,6/7) or at least three common U.
  With fewer than two free outside H5 there is no B3 at all.
  B2 must use a pair wholly on H5 or wholly outside it
  ((11,6) at a single common U).
- An R5 must be all free ((9,5) after attachment), an R6
  contains at most one triangle U (two attachments give
  (10,6)), and R7 only one marked partner (hence impossible
  with five free). Either allowed octagon contains all five
  free U and is unique. It excludes every H and every heavy
  P by excessive free overlap. R6 blocks every P1 with a free
  U ((11,6)); R5 carries no triangle U.
- The long capacity at d=9,10,11 is 1,3,5 as before: d9
  with raw j=6/7 hits on attaching a triangle (there are
  only five free), and high j≥8 fails marked partners.
  At d10/11, the direct interval excludes j=4..7 / 6..8
  respectively, and higher raw j fails partners. In
  general capacity is at most \(1+2(d-9)\): d12 excludes
  j=8/9 directly, d≥13 uses \((d+5)/2\le2d-17\).

Use Q,P,B,S,R for face counts of degrees 4 through 8, m
long faces (d≥9), and \(E=\sum(d-9)\) over them. The simple
projective dual bipartite subgraph from triangles/pentagons
to other faces has \(12+5P-2I\) edges; as before use simple
sphere lift and Euler to get
\[
 7m+3E\le12+8Q+2(I+B)-S-4R. \tag{1}
\]
The long total U cap is at most m+2E. At least one of the
two external incidences at each triangle U is long: the only
short candidate suppliers are B3, H5, R6; any two together
at a triangle U give a forbidden three-face corner boundary
of length \(d_1+d_2-3\) with \(j_1+j_2-2-\epsilon\) U,
where \(\epsilon\) counts U at the third spoke endpoint.
Specifically B3/B3 gives (9,3/4); B3/H5 gives (10,5/6);
B3/R6 gives (11,6/7); H5/H5 gives (11,7/8);
H5/R6 needs ≥2 shared U and gives (12,8); and R6/R6
would share at least three U globally. A TU with no short
supplier needs both external incidences on long faces.
If ≥3 triangle U are thus unresolved, m≥3. With three
long faces, at most two unresolved U can be absent from
any one long face because they must then be on both others.

## One square

Octagons contain all free U and cannot share the square's
three. H3/H4 need ≥3 outside free U to survive their 9-cycle
on meeting Q. H5 with triangle U would need ≥4 free and
must meet Q, but attaching Q and T gives a 10-cycle with
6/7 U. A free H5 shares all three square U. Thus S=R=0.

Every B needs both of the two outside free U (an anchor
avoids Q, and a nonanchor needs ≥2 outside free), so B≤2
and at most one anchor occurs. If a heavy P exists it
uses both outside free and two Q-U (P5 shares all three
square U), precluding B by a forbidden 9-cycle with the
shared two outside U. The one remaining free U is the
only possible P1 support, hence I≤2. The RHS of (1)
is at most 24. With no short supplier, m≥3 and every
long face when m=3 needs ≥2 triangle U, hence d≥10,
E≥3; cost≥30, impossible. There cannot be m≥4 either.

With light pentagons, the two square UU edges must meet
long faces of degree ≥10 (B uses at most one square U),
adding four U incidences to the ≥7 external triangle-U
demand. The dual budget is at most 32, m≥3 because there
are ≥3 unresolved TU, and the long cap is at most nine.

## No square and a heavy pentagon

An octagon is excluded by overlap. A P5 uses all five
free U and excludes H, P1, B2 and any B3 with three free
U (H/B3 excessive overlap or, for B2, the 9-cycle with
five U). Thus only up to two B3 anchors, I=0, and the
dual budget is at most sixteen. At least six external
triangle-U incidences are demanded. But m≤2; with m=2
one has E=0 and cap two, and m≤1 cannot supply two
external incidences at any unresolved TU.

A P4 excludes H5 (≥3 free overlap). Any B must use the
unique omitted free U, or would otherwise overlap at
least two U and form a forbidden 9-cycle of at most
five U. A B2 cannot meet P4 on one U ((9,5)), and
a B3 consisting wholly of free U likewise cannot
avoid two common U. Thus B is at most one anchor.
If B occurs, its use of the omitted free U prevents
all P1, so I=0; if B=0, I≤2. Again the budget is
at most sixteen and m≤2 while ≥3 TU need both long
incidences, impossible.

## No square, light pentagons, with an octagon

R excludes H. All B use two free U, each of which has
at most two remaining slots after the octagon. If β free
U lie on B, then B≤β and \(I\le\min(4,2(5-\beta))\).
Thus \(I+B\le7\). For R5, the budget is ≤22, and m=3
would give only degree-nine faces, cap three. There is no
short TU on R5, so at least six external incidences go
to long faces, requiring m≤2 and at least two anchors
(otherwise ≥3 TU need both long). Let A,A' be the
two disjoint anchor pairs. Every B uses one of them
(there is only one outside free), hence B≤4,I≤2 and
the dual budget is ≤20. It forces m=2 and d=10 each
to hold the two unresolved TU; the six triangle-U
incidences exhaust all U capacity. Equality gives
B=4,I=2. The free vertex outside the two anchor pairs
must have R5 and P1 (I=2), and has no possible third
face: no other pentagon can meet P1, B uses only the
pairs, H is absent and long faces have no free U.

For R6, I=0 and B≤5, so the budget is ≤18. It allows
at most m=2, E≤1 if m=2, and cap at most four there.
But R6 and the at most two anchors supply at most
three external TU incidences, leaving ≥5 for long.
At least one TU is unresolved, excluding m≤1.

## No square, light pentagons, no octagon

Let β count free U on hexagons. Since β=2 forces
B≤2 (a shared pair) and otherwise \(B\le\lfloor
3\beta/2\rfloor\), together with \(I\le\min(4,2(5-\beta))\)
we have \(I+B\le8\). The budget is at most 28.
A surviving H5 uses ≥4 free, excludes all B3, and
independent B2 must use both U on H5 because outside
there is at most one free. If H5 has one TU then
I≤2 and B≤4; if it has no TU then I=0 and B≤5.
Thus I+B≤6 and the budget is ≤23. At least three
TU are unresolved, so m≥3; for m=3 the cap is three,
short of the at least seven demanded. Hence no H5.

Let k count anchors. If k=0 then m≥3 and the budget
≤28 gives cap at most seven, below eight. If k=1
every B uses the anchor pair or is disjoint from it.
When β=2, B≤2,I≤4. When β=4, B≤4 (two pairs), I≤2.
When β=5, B≤2+4=6,I=0. β=3 is impossible because
one extra free cannot support a B. Thus \(I+B≤6\),
budget≤24, m≥3 and cap≤5, below seven.

Let k=2. The two disjoint anchor pairs exhaust four
of the five free, so all B are on these two pairs,
with B≤4 and I≤2. The budget is ≤24, inadequate at
m≥3 (cap≤5<6); hence m=2. The two unresolved TU must
be on both long faces, forcing d≥10 for each. Their
two common TU endpoints exhaust both corners of
their unique shared edge; this means no other
triangle has two long neighbors. The required
six total TU incidences are therefore realized
by four at the unresolved TU and two at the anchors.
The only degree possibilities are (10,10), (10,11).

- For (10,11), the budget cost 23 forces
  B=4,I=2 and S≤1. Each pair vertex is on exactly two
  B and needs one more face, not a P; the fifth free
  U can have at most one P, so ≥6 free incidences
  need long faces or H. There are only 8−6=2
  long free slots. Any H can use at most one
  vertex per pair (each pair already lies on
  two B) plus the fifth, so S≤1 supplies only
  three further incidences.
- For (10,10), no long face has free U capability
  after the six TU incidences. If B≤3, the budget
  gives S≤2; one of the free pairs is only on
  its anchor, and both its vertices would each
  need two H (no P or long), putting three
  faces including the anchor on that pair,
  impossible. Thus B=4. Any H now has at most
  three free U (one per pair and the fifth),
  hence is H3 and contains the fifth. The four
  pair vertices each need one H, so exactly two
  H3 exist, giving the fifth free U two
  H incidences. Its third face is necessarily
  P1 (no B or long). Each of the four T needs
  a third neighbor: the unresolved have two L,
  the resolved have one L and an anchor, and
  cannot have another L by the shared-edge
  endpoint saturation. An anchor cannot meet a
  second T (attach both for an 8-cycle with ≤4 U);
  H3 cannot meet T; a B2 meets at most one T (two
  attachments give an 8-cycle with ≤4 U). Two
  B2 supply at most two such contacts, so the
  only P1 must supply the other two. But the
  H3 through its free U then touches a triangle,
  impossible.

This proves the T=4 branch, and in combination with RICH.md
all T≥4. The topology is written, not Lean-formalized.
