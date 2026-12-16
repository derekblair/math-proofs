# Nine unmarked vertices, exactly two quotient triangles: square branches

For a finite connected simple cubic graph polyhedrally embedded in RP²,
with nine vertices outside original facial triangles, suppose it has no
4-, 8-, or 16-cycle. If its first facial-triangle quotient has exactly
two facial triangles, it has no quotient square. This is the entire
positive-square part of the T=2 branch, not a result for the square-free
remainder. The contraction, polyhedral gluing and inherited local rules
are those in the eight-unmarked predecessor (PR #169, b566dd08).

Let X,Y be the distinct unmarked vertices on the two disjoint triangles,
each with two marked vertices. The seven others are free. A quotient
cycle (d,j) of length d with j unmarked vertices lifts all lengths
[2d−j,3d−2j]. Write Q,P,B,S,R for faces of lengths 4 through 8, m for
long faces, and E for the sum of d−9 over long faces. The inherited
dual triangle/pentagon cut inequality, independent of the number of
unmarked vertices, is
  7m+3E ≤ −4+8Q+2B−S−4R+2I+2a,
where I counts triangle–pentagon and a pentagon–pentagon edges.
In particular I≤2. The relevant palettes and rules follow from the
same boundaries as the eight-unmarked predecessor. More explicitly:

* Q3 squares contain only free U, are mutually disjoint, and do not
  meet either triangle. There are at most two. Heavy P4/P5 cannot
  contain a special U or meet a triangle. P4 uses exactly zero or
  two U of a square; P5 is disjoint from a square. Light P never
  meets heavy P or a hexagon. A P meeting a triangle is a light P1
  contacting its sole MM edge. If it had its free U on a square, the
  disjoint square and triangle could both be attached to it for (8,4);
  thus I contacts use outside free vertices absent from heavy P and B.
* B2 and B6 are all free. B3 cannot contain both X,Y (attach both
  triangles for (8,3)); a B3 containing one special U is an anchor
  with a free pair. Two anchors cannot share a free vertex (their
  pair boundary gives (10,4/5) or >2 common vertices). A B2/3 uses
  ≥2 outside free U per square: all-free follows from the square
  pair (8,j≤4); an anchor cannot meet a square since adjoining its
  triangle and the square gives (9,5). B2 cannot meet a square.
* H3/H4 are all free. H7 is all free and hence cannot coexist with
  a square. An H5 with a special U cannot contain both (attach
  both triangles to get (9,5)); it avoids any square (adjoin the
  triangle and square for (10,6/7)). It excludes a B3 touching
  any of its U (either >2 common vertices or (11,6/7)).
  Every H requires ≥3 outside free U per square: for H5 with
  special U this follows from disjointness; otherwise, the
  square boundary pair excluding (9,j≤5) gives the restriction.
  Thus an H at a square UU edge must be a free H5.
* R5 is all free and avoids each square. R6 has at most one special
  U (attach both triangles to yield (10,6)); R7 has only one mark,
  hence can supply at most one special U. A square–octagon pair
  must have ≥8 total U to avoid length 16 on its 10-cycle, so an
  R6/R7 can use at most one/two U of the square.
* At a special U with no octagons, the short external choices are
  just B3/H5. The three-face corner including its triangle forbids
  two, with (9,3/4), (10,5/6) or (11,7/8). Hence each special
  needs at least one long external face; if k is the total
  number of short incidences at the two, the demand is 4−k,
  and k<2 forces at least two distinct long faces.

## Two squares

The free triples leave just one free outsider w. B2 and anchors need
two free outsiders and cannot fit. A free B3 uses w and one U from
each square, so B≤1 by the (10,4/5) union of two such faces at w.
B6 cannot fit since it could use at most two from each square.
An H5 at a special U needs four free outsiders and cannot occur.
R5 would need five free outsiders; R6 can use at most 1+1 plus the
three U outside the squares, fewer than six; R7 using at most
2+2 plus the three outsiders would need both specials, impossible.
Thus neither special has a short external face and m≥2.

No P5 fits; a P4 uses two U from each square as otherwise it has
at most three U. There can be at most two P4 by the distinct
square UU edges. With two, the predecessor's two-square four-face
disk (the P4 pair glued along the exterior edge at both middle
square U, with the two squares attached along the two-edge paths
at the ends) has (8,4), impossible. Its topology depends only
on these face intersections, not on the number of unused free U.
Hence a=0, and the dual bound gives cost ≤4+2+4=10, contrary
to m≥2.

## One square

Four free U and X,Y are outside. R5 cannot occur. R6/R7 need ≥5
outside U, and can contain at most one special; they therefore use
all four outside free U and one special, and exactly 1/2 square
U. Attaching the disjoint square and that special's triangle
gives (11,8), so R=0.

Every 9-face has ≤1 U. Direct lifting leaves 0,1,6,7,8,9.
Options 6/7 with a special are killed by triangle attachment to
length 10. All-free 7 shares all three square U; all-free 6
shares exactly two (or ≥3, impossible) and the square union
gives (11,7). With 8, the one mark permits exactly one special
and all seven free U, contradicting the three U on the square.
Alternatively the weaker overlap ≥2 plus the square and triangle
attachment gives (12,9) in the exactly-two case. With 9 a
special lacks a marked contact partner. For a 10-face direct
lifting leaves j≤3 or j≥8; j9 shares all the square U, and j8
forces ≥2 common U, hence if feasible its square union gives
(12,9). An 11-face has j≤5 or j9, with the latter again impossible.
At length 12, j8/9 directly hits 16, and at length ≥13 even the
total nine U are within the cap. Thus total long U capacity ≤m+2E.

All heavy P are P4; let h_c count those using two square U and
h_o those using the whole outside free set. Then h_c≤2, h_o≤1,
h=h_c+h_o, a≤h(h−1)/2. If B6 occurs, it uses all four outside
free U and exactly two square U. Any B2/3 shares ≥2 of those
outside free and its pair boundary has (10,6/7) or >2 common
vertices, impossible. All H share ≥3 outside with it and are
impossible; both forms of P4 would also share ≥3 (a contacting
P4 has ≥1 common square U). Then both special vertices need
two long faces but the dual upper bound is only 10. Discard B6.

Let k count short external incidences at the two special U and
let j count free H5 at the square UU edges (0 or 1). The latter
bound follows because any two free H5 in seven free U would
share ≥3, and a face meets a square in at most one edge. If
k=2, there must be two B3 anchors. Indeed an H5 with a special
uses all four outside free U, and excludes any B3 anchor there
and any other H5 with a special. Then the two anchors partition
outside free U into disjoint pairs. Any other B meeting an
anchor pair at a single free U would have a (10,4/5) boundary
(the case B2 sharing one U gives (10,4)); consequently any B
uses one of those outside pairs, each on at most two faces.
Thus B≤4. A free H5 would meet an anchor through its ≥3 outside
free U, so j=0. An all-outside P4 meets an anchor through
both U of its pair, giving (9,5); hence h_o=0. All outside
free U lie on B, so I=0.

The twelve outside free slots give
  2B+3S+2h_c+4h_o ≤ 12.
If equality holds with S=0, every outside free U is saturated
by B and heavy P, so I=0. Also h=3 covers all free U via the
two square UU edges and the outside P4, again giving I=0.
At least L=max(0,2−h_c−j) square UU edges have distinct long
neighbors. Indeed B2/3 have at most one square U, and light
P, H3/H4, H5 with a special, and the triangles cannot use
these edges. Such neighbors have ≥10 sides by the 9-face U
cap. Count their 2L square-U incidences separately from 4−k
special incidences. Thus m,E≥L and m+2E≥4−k+2L.

The attached exact integer check retains just five tuples
(B,m,E)=(2,1,1),(3,1,1),(4,1,1),(4,1,2),(4,2,0), all
with h_c=2,h_o=0,k=2,S=0. In each, both contacting P4 carry
one member from each of the two anchor pairs: were both in the
same anchor, their union would give (9,5). Each of the two
outside U therefore shares its P4 with its B3 anchor along an
MU edge; a UU contact would require another common U, and
an MM contact would not contain the shared U. As the P4 has
just one M, both outside U neighbor this M and the four-U path
is outsider–square-U–square-U–outsider. The P4 pair meets along
the exterior edge at the middle square U. Their paths now
force its other endpoint to be the same outside U w. The B3
anchor through w is the third face at w. The two P4 together
have six U (common U are w and the middle square U); the B3
adds the other member of w's anchor pair (neither P4 has it)
and its special U. The three-face cubic corner boundary loses
w, giving (10,7), contradiction.

This proves both square cases. The geometry is a written
argument, not a Lean proof.
