# s=5 p=2: two actual incomparable large complements
Scope: t=2n+4, F11 has n+1 rows and both exceptional complements
B,C (sizes b,c>=3) are actually realized by cross unions and
incomparable. As p+q<=2, q=0. This is a paper reduction plus
exact finite C++ checks, not an end-to-end Lean proof.
Use the definitions and geometric proofs of INCOMPARABLE.md,
ASYMPTOTIC.md and FINITE-METHOD.md from the preceding s=4
bundle. Its constants are not reused verbatim.

## Retuned identities and capacities
Write D=n+1 for |F00|, R=n+2 for each trimmed single fibre,
r=n+3 for each original single fibre. The first trim removes
both maxima and does not remove any rectangle rows; the same
cross rectangle decompositions apply. At least one corresponding
pair of sides is disjoint; relabel so that the X sides are
disjoint. As before h=|B∩C|<=2, and h<=1 if either block is
atomic. With S_i and P_i the corresponding rectangle sums
and products, the coupled geometry gives
S_B+S_C<=3R, P_B+P_C<=R², and the absolute bounds

    W <= 2R+b+c+[(b−2)P_B+(c−2)P_C]/R;
    W_out_B <= 2R+c+(c−2)P_C/R <= c(R+1);
    W_out_BC <= 2R.

These are the same formulas in R, but E=W−3D, not W−3R.
Vaughan yields E>=D−4+ceil(m/3), m=|union F00|>=5, hence
E>=D−2. No point can occur in >=r+1 sets of the height-five
family avoiding x or y: choosing such a point's undominated
dominator as partner would give |F00|<=n and p+q<=1, already
excluded at s=5. Thus f00(z)+f_X(z)<=r and likewise for Y.
The untrimmed three-fibre bound for z∈B is r+2+[z∈C].
Weighting B if attached, with w>=ceil(b/2) retained atom
weights, or w=b if atomic, gives

    u_B,v_B >= D−d_B−r/(w−1),
    (w−1)(D+2R−d_B−S_B) <= w*r+h+2.

The latter loses at least w−1 per removed maximum. These
bounds weaken monotonically as w decreases, so using the
minimal w from attachment is safe. The general direct join
therefore upper bounds r−u_B by 2+d_B+r/(w−1), not the old
1+d_B+... . Projection splits use original r throughout.
Height-two avoidance, shared-varying-ground and all additional
trim proofs from s=4 apply with row-count factors D−d_i
(instead of R−d_i). In the variable occurrence filter the
capacity outside the own block is r+1+[z∈other block].

## Both attached: analytic
If b,c<=4, attachment gives S_i<=n−b_i and the weight upper
bound gives E<=1+25/R<D−2. If attached b>=5, weighted original
incidence gives

  (w−1)(3n+7−d_B−S_B)<=w(n+5)+h,
  d_B>=n+2+b−(n+5+h)/(w−1),
  (2b+3)(w−1)<=n+5+h.

Thus d_B−1>=n/2+5/2 and c(R+1)>=(d_B−1)^2 gives
c>(n+7)/4. In particular c>=5. Attachment of b forces n>=19
since (2b+3)(w−1)>=26. Attachment of c gives
c²−c−2<=n+7; this is impossible at c>(n+7)/4 and n>=19
(by monotonicity and comparing x²−x−2>4x for x>=6.5).

## Both atomic: large n
Both sizes 3 give E<=9 by product packing, contrary to E>=D−2.
Otherwise aggregate capacities and sum packing imply
d_B+d_C>=n−2−(n+6)(1/(b−1)+1/(c−1))>=(n−42)/6.
For n>=1024 relabel d_B>=d_C. Both avoiding tops cannot miss
the opposite blocks, since then d_B=d_C and their avoiding
weight all lies outside both. If only one top meets the
opposite (or the other family is empty), d_C<=1 and A_B
is that active top. If both do, their intersection has size
I<=2R/(d_B+d_C−3)<=13. The Cartesian exposed-omission lower
bound from s=4 gives a bigger factor at least
n/13−14>=n/16 and a smaller factor at most 16, hence d_C<=30.
In either case d_B>=(n−222)/6>=n/8, and its top meets C.
The opposite weight gives c>=(n/8−1)^2/(n+3)>=n/72, so
c−1>=n/78. Reinsert in the first sum bound:
d_B+d_C>=(n−10)/2−79, hence d_B>=n/3.
By direct joining any row of the C rectangle to all d_B
avoiding-B rows, r−u_C>=d_B−1−2R/(d_B−1)>=n/3−8.
But its two-fibre cap gives r−u_C<=2+30+79=111. Contradiction.

## Exactly one attached: large n
Let B be attached and C atomic. For b>=5 the above gives
d_B>=n/2 and c>(n+7)/4. At n>=100, A_B meets C (otherwise
its squared weight exceeds 2R), and d_C<=9: if the other
top is missing or misses B, it has size <=1; otherwise
I<=2R/(n/2−3)<=5, and the exposed product has its larger
factor at least n/2−6, hence its smaller factor <=3.
Direct joining as above gives r−u_C>=n/2−6 while the
two-fibre cap gives r−u_C<=2+9+r/(c−1)<16, impossible.

For b<=4, W_out_C<=(5/2)R+4 and d_C<=1+sqrt((5/2)R+4).
If c=3, product packing gives
E<=10+(n−4)^2/(4R)<D−2 for every n>=13.
If c>=5, the aggregate gives S_C>=7n/4+1/2−d_C.
At n>=64 this is greater than 22r/15: the positive
difference follows from
17n/60 > 49/10 + sqrt((5/2)(n+2)+4) for n>=64
(by squaring from n=64; the gap increases).
This exceeds the maximal sum with total quota <=3,
attained at split 1+2. If c=4, W and E>=D−2 imply
P_C>=(3/4)R²−7R, greater than 8r²/15 at n>=64, the
maximal product under the same quota bound. Consequently
in either c>=4 case the total quota is >=4 and
W_out_C>=4(D−d_C)>(5/2)R+4 from n>=64 by a square comparison.

## New finite tests: shared Y and avoidance-top occupancy
The previous finite method applies with the retuned identities
above. Both-atomic tests over n=13..1023 require two additional
top filters; the exactly-one-attached run only needs n=13..99.

When shared Y is forced, let P be its omission support outside
both blocks. Each z∈P occurs in all u_B+u_C disjoint X rows,
so f00(z)<=M_X=r−u_B−u_C. Each outside coordinate not in P
occurs in every shared Y row, so f00(z)<=M_Y=r−|Y_shared|.
Use M_Y<=r−(v_B+v_C−R) if the rectangles differ, and exact
M_Y=r−v_B if they are the same. Thus the finite code tests
the two outside-budget regions separately for each possible
size of P.

Consider any point z outside both blocks in the top A_B of
a d_B-row height-two F00 avoiding-B subfamily. It appears in
at least d_B−1 such rows (proper omissions disjoint) plus
the global top, which is B-active. Therefore its cap must
be >=d_B. If its cap is d_B or d_B+1, the B-active images
G∪A_B (over every B-active G) take at most two values, one
the global top. They are nested, and the smaller of them
contains at least b−1 B-points. As A_B misses B, every
B-active row contains that same B trace; some point is
in B\C since h<=1. It also occurs in all u_C X_C rows
(the shared Y row forces their fixed opposite trace), so
D−d_B+u_C<=r. If this fails, all outside coordinates
with cap <=d_B+1 are forbidden in A_B. Similarly for A_C.

Let k be the remaining allowed outside ground size for A_B.
If its top meets C, its possible size is at most k+c−h;
otherwise at most k. It must have size>=3, and if d_B>1,
at least 4 and at least d_B−1. Two strong special cases:
* If h=1 and A_B meets C, any C-active row in its family
  contains ALL C\B. Among disjoint proper omissions, each
  such row must omit an outside point, so there are at most
  k proper active rows and at most one inactive row. Thus
  d_B<=k+2 (count the top separately).
* If both tops meet the opposite blocks but neither has
  available outside points, each family lies wholly in its
  opposite exclusive block. Every row is nonempty and hence
  meets that opposite block. The two supports are disjoint;
  all d_B*d_C pair unions are distinct, both-active, and
  separate from the two avoidance families. Therefore
  D>=d_B+d_C+d_B*d_C.

These final tests eliminate the remaining n16 and n18 (h=1)
and n22 and n23 (h=0) profiles respectively. The check enumerates
h=0 and h=1 explicitly, not as monotone relaxations. See the
C++ sources and replay script. The whole s=5 band additionally
requires the separately handled nested/nonrealized cases.
