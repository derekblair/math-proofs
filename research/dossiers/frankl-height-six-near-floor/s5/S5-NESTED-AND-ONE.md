# Two-exception nested and one-large cases at s=5

See [EXCLUDE-S5](EXCLUDE-S5.md) for D=n+1, R=n+2, r=R+1 and local two-fiber
caps. All definitions and the geometry of s4 [NESTED-BOTH](../s4/NESTED-BOTH.md)
and [ONE-LARGE-REALIZED](../s4/ONE-LARGE-REALIZED.md) persist: height bounds there depend
on the existence of the rectangles, not on D=R. The entire
scope is p=2 q=0 and n≥13. Wherever a term counts F00 rows,
use D rather than R. The denominator of cross averages is
still R and the target size for a joined single row uses r.

## At most one actual large omission

If no cross has omission size≥3, the upper 00 weight
2R+m+I with I≤n−3 falls short of the Vaughan lower
4D+m−4−floor(2m/3), since L0=D−1−floor(2m/3)>1.
With one actual large block B, required exceptional mass is
    (b−2)P/R ≥ 2R−8−floor(2(n−2)/3)−I.
The usual outside/aggregate/height-three bounds are otherwise
unchanged with D replacing the F00 term. If a smaller exception
nested in B is unrealized, then joining its actual rectangle
with any row keeps the union an actual cross, so its standard
trace cannot hit that smaller un-realized exception. Height
of the two roster sides is then ≤2 by the nested coatom steps.
It is also ≤2 for an attached B. In either case b≤4 gives
mass at most R/2 under u+v≤n−b, but the required mass is
≥4R/3−16/3−b>R/2 for R≥15. If b≥5, the weighted
r+3 aggregate gives d≥R/2+b−3, impossible versus
(d−1)^2≤3R−b−4. The algebra of this inequality is
unchanged: D+2r−(n−b)=2R+3+b as before.

For atomic B incomparable with the other exception, or
B nested inside a larger un-realized exception, the exact
s4 arithmetic adapts by replacing the F00 count with D.
For n≥100 and b≥5, the aggregate gives
    S≥7R/4−d−4,   Wout≤3R/2+2d−1.
Thus (d−2)^2≤3R/2+2 implies d≤R/6. This forces S>7r/6,
hence outside quota ≥2 and Wout≥2D−3=2R−5, contradiction
to 11R/6−1. For b=3 the required mass exceeds R at R≥102.
For b=4 it is at least 4R/3−28/3, giving P≥R²/2 and
S>7r/6; the outside upper bound becomes 5R/3+4/3<2R−5.
The exact n13..99 scout leaves one tuple if the saturated
roster is not considered: n14,b4,d2,u16,v6. In any
saturated u=r−1>1 rectangle, every B-active 00 row G
maps all same-side rectangle rows by union into the
one nonrectangle row, which is the single top. Every
varying point of that side's rectangle consequently
belongs to every active G, and also to all v opposite
rectangle rows. The local cap then requires D−d+v≤r,
which fails (13+6>17). The checked final code uses this
necessary inequality.

If a nested smaller actual exception has size two, its
partner the large actual block has height-two sides as in s4.
For gap k≤4 the required mass is at least 4R/3−22/3,
greater than the upper (R−5)^2/R (using n−|B|≤R−5).
For k≥5 the weighted gap bound from s4 applies. That bound
now forces d_L≥R/2+|L|−3 from D+2r−(n−|L|)=2R+3+|L|,
contradicting d_L≤1. It also covers two realized large
nested exceptions with gap≥5.

## Both actual large nested, gap k≤4

Use the entire s4 geometry with D replacing F00's count in
the scalar inequalities. In particular b is smaller-block size,
l=b+k; d=00 B-avoid count; U,V are the B-rectangle sizes
and u,v the L-rectangle sizes, e=00 L-avoid count≤1.
The mass Pmain=UV, pL=uv must satisfy both lower bounds
    ((b−2)Pmain+k pL)/R ≥ 2R−8−floor(2(n−2)/3)−b,
    ((b−2)Pmain+k pL)/R ≥ 2R−6−b−l.
These use respectively support credits m+b and raw b+l.
For d≥2, the 00 top includes all Q points. With h points
in B and o outside L its credits are 2h+k, and the sharper
Vaughan lower needs exceptional mass at least
    2R−8+ceil((h+k+o)/3)−2h−k.

For n≥512, d≤1+sqrt(3R+4)≤R/12−2. With atomic b≥5,
U,V≥D−d−r/4>2r/3. Both g's at least two, and
2 F≤2r−U−V+u+v <2r/3+R−2−l for F=count of Q-full
B-active 00 rows, so their outside-L weight 4(D−d)−2F
exceeds 2R. At b=3, k≤3 has insufficient total mass at
these R. If k=4 then UV/R≥R−16 and both g's ≥2, same
argument. At atomic b=4, s4's aggregate now gives
S≥(5R−13)/3−d>4r/3, so gsum≥3. Outside-L weight ≥
3(D−d)−2r+S−(R−2−l) = S−3d+l−3, while mass gives
W_out(L)≤R+10+l, contradiction using d≤R/12−2.
Attached b≤4 cannot reach the required mass even with
k=4 as shown by height-two caps U+V,u+v≤n. For attached
b≥5 the weighted aggregate gives d≥R/2+b−3, above
1+sqrt(3R+4).

The finite exact code uses same s4 baseline filters. Its
additional pruning below is applied only for atomic B,
d≥2. In the B-avoiding subfamily, the outside-L top has
width at least max(d−1−e,3−k,3 if e=1): the B-avoid
maximum contains Q and is a member of size≥3, the
at most one L-avoider (if present) has ≥3 outside points,
and disjoint omissions of Q-full proper rows require
d−1−e points. Every such top coordinate is present in
at least d−1 avoidance rows.

For the B-active rows, enumerate the actual F from one to
its safe upper bound. Among the F Q-full rows, count the
global top separately at its exact outside size o; each other
row has outside quota gF. There are at most b+1 B traces,
or just one if the global top lacks a B point. The remaining
D−d−F non-Q-full rows have outside minimum gN and at most
k traces on L, as in s4. Greedily fill distinct rows using
these multiplicities for each outside cardinality. In the
special k=1, g(U)=g(V)=1 case all non-Q-full rows have
the same L trace, so they are closed under union on the
outside. Any outside set of size two uses one point from
each of disjoint supports. If ≥4 such rows had outside
weight at most twice their count plus one, their top
would have size≤3. On three points bipartite pairs give
at most two two-sets, and at most one three-set, impossible.
Thus this case needs at least two excess outside incidences.

Finally keep actual variable widths mX,mY and remaining
constant width M−mX−mY instead of padding. Let cX(z) be
the s4 local+global upper on 00 incidences at X variable
points (uniformly cap cX), and cY likewise. The active
projection quotas consume at least (D−d−F)g(U)+F(g(U)−1)_+
of the total mX*cX, and similarly Y. The B-avoiding outside
top can fit X positions only if cX≥d−1, and otherwise at
most floor((mX*cX−activeQuota)/(d−1)). For each constant
position at least one entire rectangle side contains it
(all cross unions cover it), so c0=r−min(U,V). Its allowed
avoidance-top positions are all constant positions if
c0≥d−1 and none otherwise. Summing these three capacities
must accommodate the avoidance outside top's width lower.
This extra check does not assume every top position
belongs to a varying rectangle support.

Exact zero residual for n13..511, plus the analytic tail,
covers the whole stated nested branch.
