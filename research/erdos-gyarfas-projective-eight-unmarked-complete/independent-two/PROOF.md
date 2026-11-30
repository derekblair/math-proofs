# Independent two-triangle proof for eight unmarked projective maps

Every finite connected simple cubic graph polyhedrally cellularly
embedded in the projective plane, with eight vertices outside
facial triangles, contains a 4-, 8-, or 16-cycle if its triangle
quotient has exactly two facial triangles.

Assume not and use the quotient and cycle lift, with unmarked
count j and quotient length d giving the interval [2d−j,3d−2j].
The two facial triangles are disjoint and each has one U and
two marked vertices. Call their U the special U, and the six
others free. The face-union and exact short-palette rules from
[the one-triangle proof](../one/PROOF.md) apply to each special U
separately: no square or pentagon contains it, and at most one
of its two external incident faces is short (B3/H5/R6/R7 are
the only candidate short types and no two can meet there).
Consequently both special U require a long face.

A face containing special U can absorb each corresponding
triangle along a separate U–mark edge, with disjoint endpoints.
Each absorbed triangle adds one edge and keeps the U count.
An H5 cannot contain both special U (attaching both gives
(9,5)), and an R6 cannot either (gives (10,6)); R7 has one
mark, so cannot supply both partners. A B3 cannot contain
both (gives (8,3)); two B3 with different special U have
disjoint free pairs, since any overlap produces (10,4/5).
B2 and B6 use only free U. A 9-face containing a special U
has at most one U: its raw other possibilities are 6,7,8;
6/7 give (10,6/7) after attachment, and 8 would contain
both special U with only one marked partner. A 9-face with
no special U can use six free U; if there is a square this
would share three vertices, so any 9-face then has at most
one U regardless.

Write Q,P,B,S,R for squares, pentagons, hexagons, heptagons,
octagons, and m for faces of degree d≥9. Let \(E=\sum(d-9)\)
and \(C=6m+4E\). Let I,a,b count triangle–pentagon,
pentagon–pentagon and pentagon–hexagon edges. Euler and the
same dual cut as in the one-triangle proof yield
\[
 C\le I+14Q+2S-2R+2a+b,\qquad
 7m+3E\le -4+8Q+2B-S-4R+2I+2a.
\]
Each triangle's unique MM edge gives I≤2. Light pentagons
cannot meet one another, heavy pentagons, or hexagons.
All heavy pentagons use only free U, and none meets
any triangle. At most three P4 occur (their complements
in the six free U are pairwise disjoint), or there is a
single P5 and no P4 (otherwise share ≥3 free U).

## Two squares

Their free triples partition all six free U. No B2 can
fit outside both; no B3 through a special U can meet
a square (triangle+hexagon+square gives (9,5)); and a
free B3 would need one U outside both. B6 would share
three U with each. Hence B=0.

H3/H4 are free-only, and cannot contain enough free U
while overlapping each square at most zero/one, as
needed for their 9-cycle union to survive. H7 cannot
occur. H5 with a special U has to avoid both squares,
since square+H5+its triangle would give (10,6/7);
H5 without special U cannot fit with at most two U
per square. Thus S=0. An R5 is free-only and cannot
meet either square, while R6/R7 require at most
one/two U from each square and cannot find enough
outside, so R=0.

P5 must avoid both squares, impossible. P4 uses two U
in each square. If two P4 occur, the two-square four-face
disk from ONE.md gives (8,4), despite the different
number of special vertices, since both are outside the
disk. Thus a=0. At least two long faces are needed
to supply both external incidences at each special
U. The dual budget is at most 16 and forces m=2,E=0:
both 9-faces would contain both special U, impossible.

## One square

There are three free and two special U outside the square.
R5 cannot avoid the square, and R6/R7 would need all five
outside U to make eight U on the square–octagon 10-cycle;
they cannot include both special U. No H5 with a special
U exists: it would have to avoid the square but would then
contain both special U. Any H needs three outside free U
by its square-union interval ((9,j≤5) otherwise), so no H
supplies the special vertices. A B6 would share three U
with the square, impossible. A B3 at special U cannot meet
the square, so its two free U lie outside. Two such B3
cannot both occur (their free pairs would be disjoint).
Every B2/3 uses at least two outside free vertices: if
all free, follows from the square pair, and if special
then follows from disjointness. Therefore at most one
short external incidence is supplied across the two
special vertices.

P5 cannot avoid the square, and P4 must meet it with
two U (all four free outside unavailable), hence h≤2.
Count outside free incidences: \(2B+3S+2h\le9\).
There is at most one short external incidence across the
two special U, so one of them needs two distinct long
faces and m≥2. If h≤1 and S≥1, the incidence bound gives
B≤3 for h=0 or B≤2 for h=1, and the dual RHS is at most
13 or 11 respectively (I≤2,a=0). Thus when h≤1 we
must have S=0 before forcing long neighbors at the square's
UU edges.
If h=0, the square's two UU edges need distinct long
faces of degree≥10 (B has at most one U on square).
Thus \(7m+3E\ge20\), but dual upper ≤16 (I≤2,B≤4).
If h=1, at least one UU edge needs a long d≥10; the
upper bound ≤14 gives m≤1. If h=2, the P4 union is
all six free U (overlap exactly two), so no P1 uses
a free U, I=0. Then B≤2,a≤1, upper ≤10, again m≤1.
In both cases this is impossible because at least
one special U needs both external incidences on
long faces (only one short incidence available total).

## No square

If at least two heavy pentagons occur, all are P4 and
already two cover all six free U by overlap two. Hence
I=0. The bounds \(2B+3S+5R+4h\le18\) and \(2a≤h(h-1)\)
give a dual upper bound at most eight for h=2,3.
This permits at most one long face, of length nine;
it cannot contain both special U.

If one heavy pentagon is present, I+B≤7. For I=0 this
follows from the occupancy constraint
\(2B+3S+5R+4h_4+5h_5\le18\). For I>0 some P1 uses an
unoccupied free vertex, which cannot lie on any hexagon
(since light P cannot meet B). With P4 there remain at
most eleven free incidences for B (eight at its four
free U, three at the one other available free U).
With P5 at most ten remain on its five free U.
Thus B≤5 and I≤2. The dual upper bound is now ≤10;
since a lone long needs both special U, we require m=1,
d=10, I+B=7,S=R=0. Both external short faces at special
U must be B3. These two B3 anchors use disjoint free
pairs. Every other hexagon (B6 excluded by heavy P)
meeting either pair must use that same free pair,
since otherwise their union 10-cycle contains 4/5 U.
Any hexagon avoiding the anchor pairs uses the one
remaining free pair. Each pair lies on at most two
faces, so B≤6. If I=0 this contradicts I+B=7.
If I>0 some free vertex is unavailable to B; it must
lie outside the four anchor vertices, preventing use
of the third pair. Then B≤4, again impossible.

Finally with all P light, a=b=0 and \(C\le I+2S-2R
\le2+2S-2R\). The free-slot bound \(2B+3S+5R≤18\)
gives \(7m+3E≤18-4S-9R\). If m≥2, then R=0 and S≤1,
but C≥12. If m=1, it needs both special U and d≥10;
thus C≥10, forcing S≥4+R. The dual upper bound would
then be <10, contradiction. Since m≥1, this exhausts
the cases.

The topology is written rather than Lean-formalized.
