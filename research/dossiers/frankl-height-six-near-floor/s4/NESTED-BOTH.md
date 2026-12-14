# The two realized, nested exceptional complements at s=4

Scope: t=2n+3, p=2,q=0, hence D_00=R=n+1 and both
untrimmed singleton fibers have r=n+2. Both exceptional cross
complements are realized, B strictly contained in L, |B|=b≥3,
L=B∪Q, |Q|=k≥1. The remaining small-gap case is k≤4; independent
weighted bound rules out k≥5. Use minimum counterexample family as
specified in PRINCIPAL-COMPLEMENTS.md; in particular every
principal complement has size≤2. By the earlier (p+q≤1)
branches, local frequency in either critical-avoiding half is
at most r=n+2: if any coordinate appeared at least n+3 there,
an undominated strict-majority partner would yield |F00|≤n and
p+q≤1 for that choice, already excluded. Therefore
f00(z)+f10(z), f00(z)+f01(z) ≤ r separately.

## Geometric setup

The two singleton-side counts of B-avoiders are U,V; those
of L-avoiders are u,v respectively. They are all nonzero.
Crossing B-avoiders stays in either C_B or C_L: its complement
contains the full b≥3 set B and so cannot be a principal
complement or empty. In particular coordinates outside L
vary in at most one side of the B-rectangle, since a variable
missed on both sides would be absent in a cross union. Every
B-avoider in the three fibers F00, F10, F01 has Q trace either
empty or full. For an x-only B-avoider, union with a fixed
y-only L-avoider proves it; for a 00 member, first adjoin a
fixed x-only L-avoider and then that y-only L-avoider. All
single-side L-avoid chains extend by C_L, C_B, C_a and U,
where a∈B and C_a⊋C_B since |M_a|≤2. Hence the two sides
are height≤2 on their projecting supports and u+v≤n−l.
A chain of F00 avoiding L extends by joining a fixed
x-only L-avoider and then the same four sets. It follows
that e=|F00 avoiding L|≤1.

Write d=|F00 avoiding B|≤n−b−1 via the height-two bound
(two smaller-block rectangle sides exist). Its support
top, when nonempty, has at least d−1 points, each missed
by at most one avoiding-B row. Its outside-L mass is at
least (d−1)_+(d−1−k)_+, and its outside-B mass at least
(d−1)_+^2. When d≥2, its top contains all of Q since all but
the e≤1 rows are Q-full. The proper omissions in that top
are disjoint, and each Q-full proper row misses a different
outside-L coordinate. There are d−1−e such proper rows, so
outside-L mass of this subfamily is at least
(d−1)(d−1−e). The global 00 top contains all Q as well.

The B-avoider rectangle reaches C_B. Thus any B-active row
in the three fibers, when joined to C_B, has full B trace
or omits a proper principal closure M_a⊊B. In particular
if B is atomic it misses at most one point on B. Otherwise
choose unit weights for all but the lower points of its
attached pairs; their number is ≥ceil(b/2) and each active
row misses ≤1 weighted position. Dropping excess positions
we may use exactly w=b (atomic) or w=ceil(b/2) (attached).
Attached B gives another strict coatom step and so its two
rectangle sides have height≤2, U+V≤n−b.

Both single maxima contain the global 00 top and meet B
because d<R. Trimming both preserves every complement count
on that top and all four rectangle counts; write
P=UV,pL=uv. The exact trimmed cell identity and deficiency
cancellation for both extras give
    f00(z) ≤ R α_z β_z + [z∈B]+[z∈L].
The nested rectangle partition gives the following bounds:
    W_out(L) ≤ 2R−2P/R,
    W_out(B) ≤ 2R+k−2P/R+k·pL/R,
    W_total ≤ 2R+b+l+(b−2)P/R+k·pL/R.
All crosses in the smaller-block avoidance rectangle have
zero omitted outside-L weight. Outside it at most two
coordinates are omitted. The second bound also charges the
larger rectangle k for its Q contribution and uses at most k
exception credit on Q. On the whole top with h points in B,
all k Q points and o outside L (when d≥2), replace b+l in
the third inequality by 2h+k. A second total bound replaces
b+l by m+b for m=|T00| as B+L credits on its support.

The 3-fiber residual per-point caps are r+3 on B, r+2 on Q
and r+1 outside L. These follow from F11 size R, t−R=r, and
c_z−δ_z≤1+[z∈B]+[z∈L]. Combine with local two-fiber cap r
for:
    (w−1)(R−d+r−U) ≤ wr, with V likewise,
    (w−1)(R−d+2r−U−V) ≤ w(r+3),
    d−e+U−u+V−v ≤ r+2.
The last evaluates any Q coordinate, counting all marked
rows in the three B-avoiding subfamilies. In particular a
Q point is in at most min(r−U+u,r−V+v) 00 rows.

## Variable supports and finite checks

For the B-avoiders, outside-L variable supports P_X,P_Y
are disjoint, total size at most M=n−l−2. At most one more
binary marker is needed on each side (Q empty or full); all
remaining coordinates are constant. The full rectangle side
has height≤3 (append C_B,C_a,U). Its Q-full subfamily has
height≤3 on its outside-L support; the Q-empty L-avoiders
have height≤2. A height≤3 family on m variable coordinates
has size≤1+m+binom(m,2) by at most two generators of each
complement closure. Thus for each side m≥u−1 and
1+m+binom(m,2)≥U−u, and all U fit into height≤3 on m+1.

For B-active G∈F00, joining G sends every smaller-rectangle
x-only row into the at most r−U x-only nonrectangular rows.
Within a preimage, variation is possible only on G∩P_X,
and in the Q marker only when G contains *all Q* (otherwise
its empty versus full input gives different output).
If g(U) is the least g with U≤(r−U)2^g, each B-active row
therefore uses at least g(U) points in P_X, except Q-full
rows may use one fewer; similarly for P_Y. Use the original
r in these target counts. Q-full active count F is at most
min(R−d,r−U+u−(d−e),r−V+v−(d−e)).

A variable coordinate of a height-three family on a
variable ground of size m+1 is omitted by at most m+1 rows:
its complement-closed omission slice containing that point
has height≤2 (append the zero vector below it), ground m
after dropping the fixed point; a height-two
intersection-closed family is bounded by m+1 by duality.
Thus z∈P_X is present in all V opposite rows and in all
but ≤m_X+1 of U own rows. Its 00 frequency is bounded by
min(r−V, r+2+m_X−U−V). Apply the analogous bound on P_Y;
integer support-size capacity checks pad the two widths
to sum M, safely weakening both inequalities.

If B is atomic and d≥2, for a B-active non-Q-full G,
C_L∪G is neither C_L nor C_B, and its complement is a
principal M_a⊆L hitting Q. Because B is atomic, the index
a is in Q. Therefore at most k different traces on L are
possible for these rows. For outside-top size o, among
non-Q-full rows using g(U)+g(V) outside points, at most
k binom(o,j) have exactly j outside points. Greedy filling
smallest j gives a lower incidence bound; separately count
the actual Q-full active global top (cost o) and other
Q-full active rows (at least max(0,g(U)−1)+max(0,g(V)−1)
each). The lower bound is weakest for largest allowed F.
If k≥2, every B-active row misses at most two Q points,
except C_L union equal C_B misses none of Q. So also
    k(d−e)+kF+max(k−2,0)(R−d−F)
          ≤ k min(r−U+u,r−V+v).
Count all avoiding-B outside incidences as noted above.

Vaughan's triple theorem (applied after adjoining the
empty set) gives E=W_total−3R≥R−4+ceil(m/3) for m=|T00|.
It also gives W_total≥3R+m−3+(R−1−floor(2m/3)).
The code uses both, with m≤n−2 where weakening is needed.
It checks the finite parameter range, not an ambient graph
or family enumeration. See nested_both_checked.cpp.

## Analytic cutoffs for k≤4 and n≥512

Use R≥513, r=R+1, l=b+k. Since u+v≤n−l,
k·uv/R ≤ R. Then W_out(B)≤3R+4 gives
d≤1+sqrt(3R+4)≤R/12−1 on this range (square both sides).
For atomic b≥5, local two-fiber caps give U,V≥R−d−r/4,
strictly greater than 2r/3. Both g's are at least two.
Also 2F≤2r−U−V+u+v < 2r/3+R−1−l. So B-active
outside-L incidence ≥4(R−d)−2F>2R, contradiction.

If b=3, total-mass requirement is
(b−2)P/R+k·uv/R ≥ 2R−2−b−l; k≤3 cannot meet
this since P/R≤R and k·uv/R≤3R/4. If k=4 then
P/R≥R−12, giving both U,V≥R−12>2r/3 and the same
projection contradiction. For atomic b=4 the aggregate
gives S:=U+V≥(5R−10)/3−d>4r/3. This forces
g(U)+g(V)≥3: otherwise the biggest sum comes from g=1,1
(each count ≤2r/3), or g=0,2 (≤r/2+4r/5). Also
2F≤2r−S+R−1−l, so W_out(L)≥S−3d+l−1. But the
total-mass bound above gives 2P/R≥R−6−l, hence
W_out(L)≤R+6+l. This conflicts with the lower bound and
d≤R/12−1.

Attached b≤4 gives U+V≤n−b; then the combined exceptional
mass ≤(b−2+k)R/4≤3R/2 is insufficient. Attached b≥5
has w≥3, and its weighted aggregate with U+V≤n−b yields
d≥R/2+b−3 (using the weaker r+3 cap). This contradicts
d≤R/12−1. In numerical code, attached ranges use the
geometric & scalar tests, never the atomic k-trace count.
