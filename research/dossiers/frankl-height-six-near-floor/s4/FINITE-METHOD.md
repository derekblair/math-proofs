# Finite arithmetic filters for two incomparable realized blocks
The two exact C++ loops over n=13..1023 enumerate the block
sizes, the actual overlap h, the two avoidance counts, whether
each avoidance top meets the opposite block, and the four
rectangle-side counts. Their tests are necessary conditions
from the proof; this is exact finite arithmetic, not Lean.
Papers INCOMPARABLE.md and ASYMPTOTIC.md cover the other ranges.
Take R=n+1 and r=n+2, lawfully relabel single sides so X_B
and X_C are disjoint. The Y sides are not assumed disjoint.

## Preliminary capacity and product filters
For block i, let a_i be b_i if atomic, or ceil(b_i/2) (a
lower bound on non-support-atom weight) if attached. For
each active row this weight is >=a_i−1. If the actual
weight is larger, applying the upper cap per coordinate
only strengthens the following lower bounds. From the
proof of ASYMPTOTIC.md with the same weighting:

    u_i,v_i >= R−d_i−floor(r/(a_i−1)),
    u_i+v_i >= 3R−d_i−floor((a_i r+h+2)/(a_i−1)).

In the atomic case this is exactly its previous cap. In the
attached case the global untrimmed point cap is n+4+[other]
and two trimmed maxima remove at least a_i−1 weighted
incidences each. Since u_i+v_i<=n−b_i, the inequality also gives
a lower bound on d_i. For any orientation,
d_i<=min(n−b_i−1,1+floor(sqrt(b_j(R+1)))). Joint X packing
gives the sum of both side sums <=3R, hence an initial lower
bound S on d_B+d_C. If S>2(1+floor(sqrt(2R))), both inactive
tops are impossible; from I<=floor(2R/(S−3)) and the larger
factor at least max(1,ceil(S/2)−1−I) in the join product,
the smaller d is at most max(1,I+1+floor(R/larger_factor)).
This also applies when just one top is active since the other
count is then <=1. For either possible orientation, the larger
count at least S−smallcap must satisfy the direct-join lower
bound on r−u_j from ASYMPTOTIC.md, while the other side has
upper bound 1+smallcap+floor(r/(a_j−1)) from the local cut cap.

Fix potential tops. Both inactive implies the two avoidance
families coincide, with (d−1)_+²<=2R. Exactly one inactive
implies its family has at most one member. A positive flag
requires a nonempty family. Apply direct joins for each active
top, using |A_i\B_j|<=min(n−|B∪C|−2,floor(2R/(d_i−1))) for
d_i>1; for d_i<=1 the extra bound is vacuous. This caps each
opposite rectangle side. Disjoint-X also bounds each side by
R minus the other lower X cap, and the total of both sums
by R plus the two Y upper caps. For a quick W upper bound,
maximize the weighted product over interval-bounded X sizes
with sum <=R and each Y at its upper cap. The one-dimensional
piecewise-linear profile has endpoints at the X interval limits
and breakpoints when either X hits its own cap.

Any rectangle side has height <=3, by appending its opposite
side to reach the exceptional union, a strict coatom, and U.
It is union closed, so a shattered k-subset would give k+1
strictly ordered rows by successively taking unions of rows
with traces empty,singleton1,...,singletonk. The standard
Sauer bound (or its elementary split-on-coordinate induction)
gives at most 1+m+binom(m,2) on m varying coordinates. For a
height-two attached side the capacity is m+1. The varying
supports of opposite sides of the same rectangle are disjoint.
These capacities are applied to individual sides and on their
total allowed varying ground size n−b_i−2.

## Weights and projection quotas
Write g(u) for the least nonnegative integer satisfying
u<=(r−u)2^g. Each i-active F00 row uses at least g(u_i)+g(v_i)
distinct points in its two varying supports outside block i.
If its opposite block is also active, it also owns at least
b_j−1−h points (b_j−2−h when attached) outside i. At least
max(0,R−d_B−d_C) rows are active in both, so use the maximum
of the two per-row quotas on those rows. Add avoiding-family
weight (d_i−1)_+² to get a lower bound on W_out_i. The sum
over exclusive avoidance families of their projected quotas
lies entirely outside both, so is <=2R. Each active opposite
top guarantees at least d_i−1 exclusive rows. Use the previous
joint top overlap and product filters when both tops active.

Vaughan gives E>=R−4+ceil(m/3), where the F00 top has
m>=5 and m>=b+c−2−h (subtract one more if one block attached).
For each of B and C separately, further trim one cross
pair realizing that block, leaving R'=R−1 for that alternate
sample. Outside the trimmed block the two row omissions
cancel the new offset −1; inside it they add at most +1.
The retained product for the selected block becomes
(u_i−1)(v_i−1). The other product can only decrease, so use
its old upper bound. Offset total is at most 2b_i+b_j.
W_out_i has updated upper 2R'+b_j+(b_j−2)u_jv_j/R',
and W_out_BC <=2R'. Both alternate samples are possible
independently; this does not claim four rows can be removed
simultaneously. All lower quotas still use original r.

There is also a variable-incidence filter: for height-three
rectangle side on m varying coordinates, normalized omission
sets form an intersection-closed family of height <=3 with
empty set. Those containing a variable z have height <=2;
they all contain z, hence there are at most m (delete z and
apply the height-two bound). Height-two sides similarly omit
z in at most one row. Every opposite-side row contains z.
The global three-fibre cap on z outside its own block is
r+1+[z in opposite block]. Thus f00(z)<=r+1−u_i−v_i+m+
[z in opposite block] (replace +m by +1 for an attached side).
Enumerate the two support sizes with sum<=n−b_i−2 and the
lower bounds from the last section. The sum of projection
quotas on each support, and on their disjoint union, cannot
exceed the column budgets, adding at most the number of
opposite-block coordinates outside the own block.

## Shared Y support and final exhaustion
If v_B+v_C>R the shared Y intersection has at least
v_B+v_C−R rows. Every such row avoids both blocks, and every
X_B row contains C\B and every X_C row contains B\C.
In the shared family, let P be all missing-coordinate
positions outside both blocks, including fixed omissions.
P is disjoint from both X varying supports, which are
entirely outside the two blocks. Thus
|P|+max(need(u_B),need(u_C))<=n−|B∪C|−2.
Here need is the height-dependent minimal varying capacity.
If the Y rectangles differ, the shared Y family has height
<=2: append a union with a nonshared row from a Y side,
then its opposite X row to reach the exceptional union,
then a strict coatom, and U. Its capacity therefore implies
|P|>=v_B+v_C−R−1. If the rectangles agree there are v_B=v_C
common rows and we use the height-three capacity on P.

Every z in P is present in all u_B+u_C disjoint X rows,
so f00(z)<=r−u_B−u_C. In the distinct case, the Y_i varying
support can use at most n−b_i−2−need(u_i)−|P| positions
outside P, because P lies in that side's omission support
and is disjoint from its X variable support. Thus every
i-active row must use its Y projection quota minus this
number on P, if positive. In the equal case, at most
b_j−h positions outside P are available, all in the opposite
block. Consequently the exclusive opposite-avoiding rows
must use all their corresponding Y quota on P. Any P point
appearing in an exclusive row also appears in the global
F00 top (both active), so there are at most r−u_B−u_C−1
exclusive occurrences per such coordinate. Add quotas from
the two exclusive families, which are disjoint.

Finally suppose equal Y rectangles and both avoidance tops
inactive. Their common avoiding-both family has d rows.
Every coordinate outside both blocks is either missed by
some common Y row (and present in all disjoint X rows),
or is present in every shared Y row. Therefore its F00
frequency <=M=max(r−u_B−u_C,r−v_B). For d>0, any point
of the common avoidance top has >=d−1 such occurrences,
plus one in the active global top; hence M>=d.
If M=d, the global top is its ONLY active occurrence.
Joining any active row with the common avoidance top must
therefore produce the global top. All R−d active F00 rows
then contain all B∪C positions of the global top. In
particular each point of its C\B trace is in R−d F00
rows and all u_B X rows. This trace is nonempty since
C is atomic and h<=1. Hence R−d+u_B<=r. The analogous
constraint with u_C applies whenever B has a guaranteed
point in the global top outside C.

The one-attached run uses n=13..99 and the explicit skips
in the last section of ASYMPTOTIC.md. It also uses a cheap early
quota pruning: its attached block has P_B<=floor((n−b)^2/4),
which upper bounds W_out_C. Subtract (d_C−1)_+² and divide
by R−d_C for a maximum allowed sum G of projection quotas.
If G is fixed, enumerate its splits i+(G−i): each side size
is at most min(R,floor(r*2^i/(1+2^i))), respectively.
Their maximum possible sum and product must be consistent
with the aggregate incidence cap and Vaughan lower bound.
Capping G by 30 loses nothing since u,v<=R<r<=1025
gives each quota at most 10 over the ranges.
