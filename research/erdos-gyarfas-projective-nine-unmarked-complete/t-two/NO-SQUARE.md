# Nine unmarked vertices, exactly two quotient triangles: no squares

Same setting, notation and inherited quotient rules as SQUARE.md.
This is the remaining Q=0 branch, completing T=2 at u=9 when
combined with SQUARE.md. The arguments are written, not Lean-formalized.

Write (d,j) for quotient length and number of unmarked vertices.
The external short faces at either special U X or Y, aside from
its triangle, can only be B3, H5, R6 and R7. At most one can
occur there. For B3/B3, B3/H5, B3/R6, B3/R7, H5/H5, the
three-face corner with its triangle gives respectively (9,3/4),
(10,5/6), (11,6/7), (11,7/8), (11,7/8). In H5/R6 the total
11 U on nine available makes both common edge endpoints U,
and the corner gives (12,8). All remaining pairs would have
at least three common U. Thus at least one long face contains
each special U. A 9-face can never contain both: the direct
possibilities j6/7 hit on attaching a triangle, j8 has just
one marked partner, and j9 has none.

## Uniform 9-face cap

In fact a 9-face L has at most one U. Suppose instead it has
j6/7/8/9, the only other raw possibilities. By above, j9
is impossible and j6/7 have no special U. For each heavy P
(P4/P5), each B, each H and each R, the lower bounds on free U
are 4, 2, 3 and 5, respectively. An R5 is all free (attach
its triangle otherwise); R6 has at most one special (attach
both triangles for (10,6)), and R7 has one marked partner.

If j8, L has one special and all seven free. Then no H/R/heavy
can coexist by excessive overlap; also no P1, since its
one free U would meet L in a pair giving (12,8). Thus I=a=0.
Each B meets L on its two or more free U and so shares a
free-free edge with it; at most seven such edges occur. The
off-L special U needs another long face, giving m≥2 but
7m+3E≤−4+2B≤10. If j7, L uses all free vertices and again
H=R=a=0. The two marks on L imply at most six free-free
edges, so B≤6. Both specials are off L, giving m≥2, but
7m+3E≤−4+4+12=12. If j6, no R or heavy can coexist
(too much free overlap). Since L uses six of the 21 free
incidences, 2B+3S≤15, B≤7. The dual gives cost ≤14.
Both specials are off L; thus m must be exactly two,
and the other long face contains both special U, so E≥1
and cost≥17, contradiction.

Thus either m≥2 and the dual cost is at least 14, or
m=1 and its degree is at least 10, giving cost at least 10.

## No heavy pentagons

Write C=6m+4E. The inherited pentagon edge budget is
C≤I+2S−2R, since Q=0 and all pentagons are light
(no contacts among them or with B). The free slots
2B+3S+5R≤21 give 7m+3E≤21−4S−9R by the dual bound
and I≤2. If m≥2, then S≥5+R from C≥12, making the dual
cost at most 1. If m=1 then E≥1, so C≥10 implies S≥4+R,
making the dual cost at most 5. Either contradicts
the actual cost.

## Heavy contact rules and bounds

B6 cannot coexist with a heavy P: they share ≥3 free.
B2 cannot use any U on a heavy P: an overlap with P4
gives (9,4/5); with P5 it is necessarily a UU edge and
gives (9,5). Any two B3 are U-disjoint (otherwise their
pair gives (10,4/5) or >2 common vertices). Thus there
are at most three B3. An anchored B3 includes one special,
and a free pair; an unanchored B3 has three free U. A P4
can use at most one U on any B3, because overlap two gives
(9,5).

With any heavy P there are no R: with P5 there are ≥3
common free U, and with P4 the R7 has ≥6 free and shares
≥3; the R5/6 has ≥5 free, intersects in at least two
and then gives (11,7/8). If there are at least two
heavy pentagons then their union covers ≥6 free U.
Consequently B2 cannot find its free pair and all B are B3.

There are at most four P4. Indeed five P4 would supply
20 heavy incidences, forcing multiplicities six 3s
and one 2 among the seven free U. Their `sum_v binom(m_v,2)`
is 19, forcing at least nine P4 pairs to share two U
(of the ten possible pairs); a shared UU edge for each
eats 18 face-edge incidences but five P4 have only 15
UU incidences. Six P4 exceed 21 free slots. There is at
most one P5, since two have ≥3 common free U. Every P4
accompanying P5 shares exactly two free U on it and contains
the two complementary free U; such P4's pairs inside P5
are disjoint because they already share both outside U.
Thus there are at most two accompanying P4.

## One heavy pentagon

If the sole heavy is P5 and I=0, B≤5 (≤2 B2 on the only
available outside pair, ≤3 B3). If I>0, a P1 supplies a
contact, and its free U must lie outside P5 and cannot
be on B. Then no B2 fits, B≤3 and I+B≤5 again. Since
a=R=0 the dual cost is at most 6, impossible.

If the sole heavy is P4, three free U are outside it.
Every B2 and free B3 needs at least two among these,
while each anchor needs at least one. There are at most
two anchors. Outside occupancy yields 2B−2≤9, so B≤5
when I=0. If I>0, some free U outside P4 lies on P1
and is absent from B, leaving at most six outside slots
for B, so B≤4. In either case I+B≤6, giving a dual
cost at most 8, impossible.

## At least two heavy pentagons

If there are exactly two heavies, all B are B3, B≤3,
R=0, I≤2 and a≤1 give a dual upper bound of 8.
If a P5 accompanies two P4, all seven free U are
on the heavies hence I=0, B≤3 and a≤3 give cost ≤8.

For three P4, if I=0 the same bound applies. If I>0,
all three must use only six free U (one free U belongs to a
P1). Their pairs of omissions in those six must be disjoint,
since otherwise a pair of faces would share more than two U.
So each of the six occurs on exactly two P4. The dual budget
is at most −4+6+4+6=12, hence m=1. Both specials need a
short external supplier. R was excluded; an H5 through a
special is impossible with two P4: it has four free U
and each P4 meets it in at most one (overlap two gives
(10,7)). Therefore both P4 would contain all three free
outside it and share too many. The two suppliers must be
B3 anchors with disjoint free pairs. At least one complete
pair is in the six heavy vertices, so would contribute four
P4 incidences where three P4 allow at most one each. This
contradiction excludes three P4.

For four P4 their union is all seven free U (on six, four
disjoint omitted pairs cannot fit), so I=0. Sixteen of
the 21 free incidences are heavy, each B3 needs at least
two, so B≤2. With a≤6 the dual budget is at most
−4+4+12=12, again forcing m=1 and two B3 anchors.
If a P4 contains one free U from each anchor, each anchor
shares with it an MU edge and hence both are incident
to its sole mark. The three-face cubic corner there
gives (11,8): their three lengths are 5,6,6, the two
anchors are U-disjoint, and each shares exactly one U
with the P4. The removed common vertex is a mark.
Thus each P4 uses at most one of the four anchored
free U. The remaining three free U supply at most nine
heavy incidences, so the total is at most 4+9<16.
This also contradicts the heavy count, finishing Q=0.
