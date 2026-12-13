# Two incomparable realized exceptional complements (s=4)
This file handles the paper reductions; the remaining atomic
checks are in ASYMPTOTIC.md and FINITE-METHOD.md. Let t=2n+3, p=2, q=0, and B,C the two
incomparable exceptional F11 complements, both realized by cross
unions. Let b=|B|>=3, c=|C|>=3, h=|B∩C|, and R=n+1.
There are D=n+1 rows in F00 and n+2 in each single fibre.
Before sampling remove both single maxima, leaving R each; they
contain V=union F00. Each exception's rectangle contains no
removed maxima because V meets that block, as below. In each
rectangle put side sizes u_B,v_B, sum S_B and product P_B;
similarly for C. At least one corresponding pair of sides is
disjoint, since otherwise the common cross would realize both
exceptions; in particular P_B+P_C<=R² and S_B+S_C<=3R.

The union of the two exceptional F11 sets has complement B∩C.
Because they are incomparable, it is not exceptional, so is empty
or a principal complement of size at most two. If either block
is atomic then h<=1. The identity obtained by joining an arbitrary
row G in one of the three other fibres to U\B shows its B-trace
is either empty or misses at most a single principal complement:
the result cannot be the other exception due to incomparability.
Every B principal inside B has size at most two by the global
principal complement theorem (or by the older cross-realization
lemma). A block is atomic if all its coordinate principals have
size one and attached otherwise.

In each block, F00 avoiding B is a height-at-most-two subfamily:
any chain extends by four strict steps (join an X_B row, join
a Y_B row to hit U\B, then some coatom principal proper within B
and finally U). Its size d_B<=n-b-1, and its total incidence
is >=(d_B-1)_+² by pairwise disjoint nonempty omissions from its
top. In particular V meets B, so the two removed maxima meet B.
The main scalar bound is the usual equal-fibre cancellation on V,
giving an offset of at most [z∈B]+[z∈C]. Summing over appropriate
supports yields

    W <= 2R+b+c + ((b-2)P_B+(c-2)P_C)/R;
    W_out_B <= 2R+c+(c-2)P_C/R <= c(n+2);
    W_out_BC <= 2R.

For both b=c=3 the packing bound gives W<=3R+6, i.e. excess<=6.
This contradicts Vaughan's E>=D−4+ceil(|V|/3)>=10 for n>=13.

## Both attached excluded
For an attached block B, there is a two-element principal inside
it and a singleton principal properly inside that pair. Hence the
rectangle side families both have height <=2, by appending four
strict steps: the opposite side union to hit U\B, the two staircase
rows corresponding to pair and singleton, then U. Their varying
supports are disjoint, so their sizes sum S_B<=n-b. Indeed each
side can use no more than one plus its varying ground size.
Weight zero on the support atoms of all attached pairs within B,
one elsewhere; total weight w>=ceil(b/2), each B-active row
contains at least w−1 weighted points. The untrimmed per-point
three-fibre bound is n+4+[z∈C] for z∈B, using cancellation
c_z−δ_z<=1+[z∈B]+[z∈C]. Consequently

    (w−1)(3n+5−d_B−S_B) <= w(n+4)+h;
    d_B >= n+1+b−(n+4+h)/(w−1);
    (2b+2)(w−1) <= n+4+h <= n+6.

If both attached sizes <=4, use P_B,P_C<=(n−3)²/4 to
bound E=W−3R<=8−R+(n−3)²/R=16/R<10.
If either attached b>=5, then w>=3, d_B−1>=n/2+b−3>=n/2+2.
By the incidence lower bound, c(n+2)>=(n/2+2)², hence
c>(n+6)/4, in particular c>=5. The last displayed constraint
for B gives n>=18 (since (2b+2)(w−1)>=24).
The same constraint on C gives c²−c−2<=n+6, since
ceil(c/2)−1>=(c−2)/2. Set x=(n+6)/4>=6; then
x²−x−2>4x=n+6, as x²−5x−2>=4 for x>=6, and the
quadratic is increasing here. This contradicts c>x.
Thus both attached is completely excluded, with no finite scan.

## Other reusable geometric constraints
For an atomic B each active row contains at least b−1 points.
After trimming maxima, cap b(n+2)+h+2 follows (the two maxima
each remove at least b−1 incidences). Thus
(b−1)(3n+3−d_B−S_B) <= b(n+2)+h+2.

If a single row y belongs to both Y_B and Y_C, then each x in
X_B contains C\B and each x in X_C contains B\C, since its
cross union with y is the appropriate exception set. Joining y
with the height-two avoiding-B F00 family retains at least
d_B−|y∩A_B| different rows, where A_B is its top: proper
omissions are disjoint and only those entirely covered by y
can collide, all at the top. Thus

    |Y_B\Y_C| >= d_B−d_C−(n−|B∪C|−2).

The bound subtracts all inputs that avoid C (at most d_C);
the others hit C after joining y. Likewise in the other directions.
The upper bound |Y_B\Y_C|<=R−v_C holds because both rectangle
sides are contained in the trimmed sample.

A second height-two mechanism: suppose the tops A_B and A_C
of the two avoidance families each meet the opposite block.
Their families can overlap in at most one row: in the first
family any avoid-C row would have to omit all of A_B cap C,
and at most one proper omission contains that fixed nonempty
trace. Put I=|A_B cap A_C|. Each common-top point is outside
both blocks and is present in at least d_B+d_C−3 distinct rows
(all but one from each family, and their overlap <=1). Thus
I(d_B+d_C−3)<=2R. For each side all but at most I proper
omissions are exposed in that side's top outside the other
top, because every unexposed omission is a nonempty disjoint
subset of the joint top. Discard at most one row per side
that also avoids the other block. Then joining all exposed
rows and tops across both families gives at least

    (1+(d_B−2−I)_+)(1+(d_C−2−I)_+)

distinct F00 rows meeting both B and C. The products are
injective on the two exclusive-top projections and each
component row meets the opposite block. This gives a strong
joint obstruction when both avoidance families are large.

Exactly one attached and both-atomic (except b=c=3) remain open
in this note. No other order or complete H6 result claimed.
