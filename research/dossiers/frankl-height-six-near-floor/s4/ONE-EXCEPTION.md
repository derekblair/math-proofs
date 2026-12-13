# Frankl H6, s=4: both one-exception cases
This excludes the cases p=1, q in {0,1} in the empty-set-free
height-six minimum-counterexample reduction at t=2n+3. This is
a paper combinatorial proof plus exact finite arithmetic, and not
an end-to-end Lean proof or the whole s=4 band. Inherit the sources,
the height-five input, and the generic staircase arguments of
../EXCLUDE-NEXT.md and ../EXCLUDE-S3.md.
In particular n>=13 by the published 12-element theorem, and
the published Vaughan theorem limits each point to at most two triples.

Write D=n+q=|F00|, r_x=n+3, r_y=n+3-q for the original single
fibre sizes, and R=n+2. Write B for the unique exceptional F11
complement, b=|B|<=n-2, and V=union F00.
For q=0 remove both single maxima; for q=1 remove just the
larger x-only fibre's maximum. The retained fibres have R rows
each, and for z in V the complement counts stay unchanged.
If alpha,beta are the resulting complement frequencies, exactly
f00(z)=R(alpha+beta-1)+q-1+c_z-delta_z, where c_z counts
complements of all F11 rows. Deficit cancellation gives
c_z-delta_z<=1+1[z in B]. Therefore
f00(z)<=R alpha beta+q+1[z in B] for z in V.

Let W be total F00 incidence and E=W-3D. If m=|V|>=4,
there are at most floor(2m/3) triples and at most E-(m-3)
other non-top members, plus the top. Thus E>=D-4+ceil(m/3).
Here D>=13 implies m>=5 (on 4 points there are only 5
sets of size >=3), so E>=n-1 for q=1. For q=0 we only
require E>=10, also from the displayed inequality.

If there is no realized cross complement of size >=3, we get
W<=2R+q(n-2)+b. For q=0 this gives E<=2, and for q=1
it gives E<=b-1<=n-3. Both are impossible.

## Realized exceptional B
All other cross complements have size at most two (large
principal-closure lemma). Let d be the number of F00 rows
avoiding B and u,v the original x-only/y-only rows avoiding B
(the two sides of the exceptional rectangle). As in EXCLUDE-S3:
d<=n-b-1, and the avoiding rows contribute at least (d-1)_+^2
to W_out, the F00 incidence outside B. The trim removes no
rectangle row, since each trimmed maximum contains V, which
meets B. Hence 1<=u,v<=R. The disjoint variable supports
P_X,P_Y and the cross rectangle give

    W <= 2R+q(n-2)+b+(b-2)uv/R,
    W_out <= 2R+q(n-b-2)-2uv/R.

For each B-active G in F00, put g_X=|G cap P_X| and
g_Y=|G cap P_Y|. The projected join bound gives
u <= (r_x-u)2^g_X and v <= (r_y-v)2^g_Y with ORIGINAL sizes.
In particular g_X+g_Y<=1 implies S=u+v<=7(n+3)/6;
g_X+g_Y<=2 implies S<=4(n+3)/3. These follow by considering the
partitions 1+0 and 2+0/1+1, respectively, and bounding both original
sizes by n+3. If all B-active rows have gsum>=2, then
W_out >= (d-1)_+^2+2(D-d)>=2D-3; for gsum>=3 the lower bound is
3D-5. These are exact by completing squares or checking d=0 separately.

## Attached B
A two-point closure in B gives S<=n-b using the length-three
strict upper chain over the rectangle, exactly as EXCLUDE-S3.
If b<=4, E <= 4+b-n+(b-2)(n-b)^2/(4R)<0 for q=0,
since n-b>=9 and (b-2)(n-b)^2/(4R)<(n-b)/2.
For q=1, E<=b-1+(b-2)(n-b)^2/(4R)<3+n/2<n-1.
If b>=5, give weight zero to support atoms of pairs inside B,
one elsewhere. Total weight w>=ceil(b/2)>=3, and active rows
carry at least w-1. Untrimmed sizes give total active count
D+r_x+r_y-d-S=3n+6-d-S. The per-coordinate three-fibre upper
bound is n+5 (since t-(n-c_z)-delta_z<=n+5).
Consequently 3n+6-d-S <= (3/2)(n+5), so d>=n/2+b-3/2.
This implies (d-1)^2>3n-3 for n>=13 and b>=5, contrary to
W_out<=3n+2-b<=3n-3 (the same upper bounds q=0 since b<=n-2).

## Atomic B
Each B-active row in the three fibres has at least b-1 points
of B. Because D>=n, F00 has height >=3, and C_x,C_y
each omit at most two points by the large-closure lemma.
For an atomic B, each such maximum actually omits at most
one point of B (nonempty B-traces omit at most one).
Thus each removed maximum removes at least b-1 B-incidences.
The aggregate bound after trimming is

    (b-1)(D+2R-d-S) <= C(q,n,b),
    C(0,n,b)=b(n+3)+2, C(1,n,b)=b(n+4)+1.

For b=3 and q=0 the total weight upper bound gives E<=9.
For b=3 and q=1 E>=n-1 forces uv>=R(n-3); hence
S>=2 sqrt(R(n-3))>7(n+3)/6 for n>=13, and
W_out<=n+5<2D-3, contradiction.

For q=0, b=4, E>=10 implies uv>=R^2/2, so
W_out<=R<2D-3, whereas S>=sqrt(2)R>7(n+3)/6.
For large n>=64 and b>=4 we uniformly have d<=n/4:
W_out<=3n-2, (d-1)_+^2<=W_out, and (n/4-1)^2>=3n-2
at n=64 and thereafter. When q=0,b>=5 the aggregate bound
implies S>=7n/4-d-1/4, since (n+5)/(b-1)<=(n+5)/4.
Therefore S>7(n+3)/6. Since uv>=R(S-R),
W_out<=4R-2S<=n/2+2d+17/2<=n+17/2<2D-3.
When q=1,b>=4 the aggregate bound implies
S>=2n+1-d-(n+5)/(b-1)>4(n+3)/3 at n>=64.
Now W_out>=3D-5=3n-2 yet
W_out<=3n+2-b-2uv/R<3n-2.

## A second trimming test for q=1
Retain the original u,v and their varying coordinate supports.
In addition to the larger X maximum, remove the Y maximum
and one X rectangle row A. This leaves R'=n+1 rows each;
the new exceptional rectangle has sides u-1,v. On V only
A can remove complement counts. Since r_y=R'+1, the scalar
identity is now bounded above by R' alpha beta+[z in B]+[z notin A].
The only points outside B absent from A belong to P_X:
each point of C occurs in every row of at least one side;
if it is absent from A and is fixed absent throughout its X side
it need not be in the *varying* P_X. To avoid that issue, define
P_X as the union of all complements of X rectangle rows
within C (and analogously P_Y). The supports are still disjoint
and every X row is determined by its restriction to P_X.
Thus writing ell(k)=ceil(log2 k), disjointness gives
ell(u)+ell(v)<=n-b-2, and P=n-b-2-ell(v) bounds |P_X|.
The same enlarged supports can be used in every projected-join inequality.
Consequently the second trim gives

    W <= 2R'+2b+P+(b-2)(u-1)v/R',
    W_out <= 2R'+P-2(u-1)v/R'.

The aggregate atomic incidence bound also improves by b-1:
the Y maximum removes >=b-1 B-incidences while A is B-empty.
The number of retained B-active three-fibre rows is unchanged
by deleting A and drops by one due to deleting the Y maximum.
Thus the appropriate corrected strengthening is to keep the original
aggregate cap: both its available incidence and the lower incidence
of retained active rows decrease by b-1. We do not use a gain.

## Exact arithmetic for 13<=n<=63
Use b>=4, 0<=d<=n-b-1, 1<=u,v<=R. Define the resource
quota L(u,r)=#{i=0,1,2 : u>(r-u)2^i}, necessarily <=g_X
for each B-active row (and analogously for v and g_Y).
Exclude every tuple consistent with the three integer inequalities:

    (b-1)(D+2R-d-u-v) <= C,
    (E_min+3D)R <= (2R+q(n-2)+b)R+(b-2)uv,
    2uv+R[(d-1)_+^2+(D-d)(L(u,r_x)+L(v,r_y))]
      <= (2R+q(n-b-2))R.

Here E_min is 10 or n-1 as above. For q=1 additionally impose the disjoint-support and second-trim weight inequalities above (with no aggregate gain). check2.py checks this directly,
omitting only triples (n,b,d) with avoiding lower bound alone
too large. S4Arithmetic.lean combines exact case enumeration with
simple sound filters: lower bounds on S from the first inequality
and on uv from the second and from uv>=R(S-R). For a fixed i,
the upper bound on S under gsum<=i is the maximum over j=0..i
of floor(2^j r_x/(1+2^j))+floor(2^(i-j) r_y/(1+2^(i-j))).
Both the lower bound on S and S^2>=4uv can exceed that cutoff.
The number of exceeded cutoffs for i=0,1,2 is a lower quota
for every active row. Finally the outside upper bound is monotone
decreasing in uv, so using its lower bound is safe.
