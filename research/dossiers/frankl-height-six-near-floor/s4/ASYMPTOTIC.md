# Explicit finite reduction for incomparable p=2,s=4
Inherit notation, hypotheses and joint height-two lemma of
INCOMPARABLE.md. This reduces the remaining incomparable
case to n<=8191, not an exclusion of the finite range.

In this residual band (after the p+q<=1 cases were excluded),
both x,y critical. No z has frequency >=n+3 in the height-five
family avoiding x: replacing by its globally undominated
dominator if necessary, that z would be an admissible height-five
partner with |F00|=t-f_avoid_x(z)<=n, hence p+q<=1. Similarly
for y. Thus each coordinate occurs in at most r=n+2 rows of
F00 plus either original single fibre. For an atomic C, this gives
(c-1)(D-d_C+r-u_C)<=cr, and hence

    u_C >= R-d_C-r/(c-1),      v_C >= R-d_C-r/(c-1).   (1)

For each C-active F00 row G, the two disjoint rectangle variation
supports have intersections of sizes g_X,g_Y with G. The projected
join bound u_C <= (r-u_C)2^g_X (and analogous v_C) uses original
sizes, as in the one-exception theorem. It applies here since
joining G to a rectangle row leaves the corresponding rectangle
through hitting C. If G avoids B, both quotas are entirely in
the ground outside B∪C. Consequently if d_B rows avoid B and
their top meets C, at least d_B−1 of those rows contribute both
quotas to W_out_BC<=2R.

## Both atomic
Both sizes 3 already closed. Otherwise b,c>=3 and max>=4.
The aggregate bounds, h<=1, and side packing S_B+S_C<=3R give
d_B+d_C>=n−1−(n+5)(1/(b−1)+1/(c−1))>=(n−31)/6.
For n>=8192 this is >=n/7. Relabel d_B>=d_C.
If both avoiding tops miss opposite blocks, the two families
coincide and lie outside B∪C; then (d_B−1)_+²<=2R while
d_B>=n/14, impossible. If only one top misses opposite, then
its entire family lies in the intersection, which has at most
one row by the other family's disjoint proper omissions.
So in this case d_C<=1, and the larger family's top meets C.
The same conclusion holds if one family is empty.

If both tops meet opposite blocks, the joint-top bound gives
I<=2R/(d_B+d_C−3)<=15. The joint product gives at most R
products, with the larger factor >=d_B−16>=n/14−16>=n/15.
Hence the smaller factor <=15R/n<16, implying d_C<=32
(we use a conservative d_C<=40). Thus in all cases
d_B>=(n−271)/6>=n/7, and its top meets C.
The avoiding-B weight gives c(n+2)>=(d_B−1)^2, yielding
c>=n/64 and c−1>=n/66: use d_B−1>n/8 and the positive
margin from d_B>=n/7, or square n/7−1 directly.
By (1) we get u_C,v_C>=R−110. At n>=8192,
(R−110)/(111)>64, so each quota is >=7. This gives
W_out_BC>=14(d_B−1)>=14(n−277)/6>2R, contradiction.

## Exactly one attached
Let B be attached and C be atomic. If b>=5, previous weighted
bounds give d_B>=n/2 and c>(n+6)/4. At n>=100 the larger
avoiding top must meet C, since otherwise (d_B−1)^2<=2R.
When the other top misses B or is empty we have d_C<=1
as above. Otherwise I<=2R/(n/2−3)<=5, and the joint product
has a B factor >=n/2−6, so its other factor is <=3,
implying d_C<=9. Then c−1>n/4 and (1) gives
u_C,v_C>=R−14. The ratio (R−14)/15>4, so each quota >=3.
Thus W_out_BC>=6(d_B−1)>=3n−6>2R, contradiction.

For b<=4, attachment S_B<=n−b implies
W_out_C<=2R+4+2(n−3)^2/(4R)<=(5/2)R+4, so
d_C<=1+sqrt((5/2)R+4). If c>=5, (1) gives
u_C,v_C>=R−1−sqrt((5/2)R+4)−r/4 > 2r/3 at n>=1024.
For c=4, Vaughan gives E>=D−4+ceil(m/3)>=R−2 here:
m>=8 follows from D>=1025 and the simple 2^m set count
(in fact much stronger). The W upper bound gives
P_C>=R²−5R−P_B>=(3/4)R²−5R, and hence each side >
2r/3 at n>=1024. Both quotas are then >=2 and
W_out_C>=4(D−d_C)>(5/2)R+4 at n>=1024.
For c=3, at any n>=13 Vaughan gives E>=n−1 using m>=8
not always guaranteed by counting alone, but E>=n−2 from
m>=5 suffices. Rectangle packing gives E<=b+3+(b−3)P_B/R
<=7+(n−4)^2/(4R)<n−2 for every n>=13 (check quadratic).
Hence the exactly-one-attached cases have n<=1023.

## Stronger direct join threshold for both atomic: n>=1024
If A_B meets C, fix any x-row in the C-rectangle. Union it
with all avoiding-B F00 rows. Their distinct proper omissions
are disjoint, so only the at most |A_B\C| omissions contained
in this chosen x-row can merge, all to one union with A_B.
At most one input avoids C, leaving at least d_B−1−|A_B\C|
different x-rows outside the C rectangle. The analogous bound
holds on the y side. And (d_B−1)|A_B\C|<=2R by incidence in
the avoiding-B rows. Thus

    d_B−1−floor(2R/(d_B−1)) <= r−u_C <= 1+d_C+r/(c−1).

For n>=1024 the original dsum bound yields I<=13, and
d_B>=n/13 under relabeling d_B>=d_C. If both avoiding tops
meet opposite blocks the larger factor in the join-product
bound is >=n/13−14>=n/16, so the smaller factor is <=16,
yielding d_C<=30. If not, d_C<=1 and the larger top meets C,
as already established. Therefore d_B>=(n−211)/6>=n/8.
The avoiding-B weight gives c>=(n/8−1)^2/(n+2)>=n/72,
hence c−1>=n/78. Substituting this into the aggregate
reciprocal bound gives dsum>=(n−7)/2−79, so d_B>=n/3.
The left side of the direct-join inequality is then at least
n/3−8, but the right side is at most 1+30+79=110.
Contradiction for n>=1024.

## Stronger sum quota threshold when exactly one is attached
If b<=4, the previous outside-C bound simplifies exactly
to (5/2)R+8/R. The sum of two projection quotas <=3 would
imply their rectangle's side sum <=22r/15 and product
<=8r²/15 (maximize over the partitions 0+3,1+2,2+1,3+0).
For c>=5, aggregate atomic capacity gives S_C>=7n/4−d_C−1/4.
At n>=64 this exceeds 22r/15 since
d_C<=1+sqrt((5/2)R+8/R) and 17n/60>d_C+191/60: use
8/R<=1 and square the positive left side after subtracting
1+191/60; the squared gap is positive and increasing from 64.
For c=4, Vaughan gives E>=R−2 for n>=64 (then m>=7),
so the earlier product inequality gives P_C>=.75R²−5R,
which exceeds 8r²/15 at n>=64 by a quadratic comparison.
Hence either case forces quota sum >=4, and
4(R−1−sqrt((5/2)R+8/R))>(5/2)R+8/R from n>=64
(by the same elementary square comparison).
The previous c=3 branch holds for all n. Thus the exactly-one
attached census only needs n<=99, skipping b<=4 at n>=64
or c=3, and skipping all b>=5 at n>=100.
