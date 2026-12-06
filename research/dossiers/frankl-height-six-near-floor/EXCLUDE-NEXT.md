# The third height-six floor size is impossible

**Statement.** In the setting and with the height-five input of
the sibling [EXCLUDE-FLOOR.md](EXCLUDE-FLOOR.md), a minimum
counterexample cannot have t=2n+1, where 2t is its number of
nonempty members and n is its universe size. Combining with
the earlier two-floor result gives |F|≥4n+4. No Reimer, Vaughan,
or small-universe theorem is needed in this proof. The full
empty-set-free height-six conjecture remains open.

Inputs are [Tian arXiv:2608.25147v1, §2](https://arxiv.org/html/2608.25147v1#S2)
for minimality/parity/staircase, the [height-five theorem of
Shunpei Shimizu](https://aixiv.online/abs/2610.01371) (Zenodo
23244603 v0.4.1, independently Wang Zenodo 23252932), and the
earlier sibling proof's large-closure and realized-cross lemmas.
They are not re-formalized here. All original members have
size at least three by the elementary singleton/doubleton
injections in EXCLUDE-FLOOR.md. Hence n≥8 by height five.

## Pair and trimming

Choose critical x and a globally undominated strict-majority
partner y from the height-five x-avoiding family. Let
p=N11−(n−1) and q=t−f(y). There are n−1 staircase members
in F11 and N00=N11+q. The strict majority condition gives
2(p+q)≤2, so p+q≤1.

The x-only and y-only fibres have maxima C_y and C_x
respectively: each chosen coordinate is globally undominated,
so the opposite maximal avoiding set contains it. These
maxima contain U00=union F00. When summing the identity for
f00(z), restrict z to U00 (all other summands vanish) and
delete one or both of these maxima as specified below before
sampling complements. This deletion does not change the
complement *counts* at a coordinate in U00. All remaining
cross unions still belong to F11.

For any z outside x,y, the F11 complement count c_z satisfies
c_z−δ_z≤1 if p=0 and c_z−δ_z≤1+[z∈B] if p=1, where
δ_z=t−f(z) and B is the exceptional complement. This follows
by applying the dominance cancellation of EXCLUDE-FLOOR.md
to the staircase counts only; the one extra complement
contributes exactly [z∈B]. Every realized staircase cross
complement has size≤2 by the larger-slack lemma in that proof.

- If p=q=0, both singly counts are n+2. Trim both maxima,
  leaving n+1 each. If α,β are trimmed marginal probabilities,
  then f00(z)=(n+1)(α+β−1)+c_z−δ_z−1 ≤(n+1)αβ.
  Thus W(F00)≤2(n+1)<3(n−1)=3|F00|, contradiction.
- If p=0,q=1, the x-only count is n+2 and the y-only count
  n+1. Trim the x-only maximum only. The exact coordinate
  identity is f00(z)=(n+1)(α+β−1)+c_z−δ_z for the now equal
  trimmed samples. Thus W(F00)≤2(n+1)+|U00|≤3n.
  Here |F00|=n, so every row would be a triple. Distinct
  triples cannot have their union again be a triple.
- If p=1,q=0, both singly counts are n+1 and |F00|=n.
  Trim both maxima, leaving n each. Then
  f00(z)=n(α+β−1)+c_z−δ_z−1≤nαβ+[z∈B].
  If all realized cross complements have size≤2, this gives
  W(F00)≤2n+|B|≤3n−2, contradiction. Thus the unique exceptional
  complement B has size b≥3 and is actually realized; set
  C=U\B. All other cross complements have size at most two.

## Realized exceptional block: exact consequences

Choose x-only X and y-only Y with X∪Y=C. Every G in F00,
F10 or F01 can be joined to X or Y with compatible trace, so
C∪G is a realized cross union. Hence a nonempty trace G∩B
omits from B only an empty set or one principal closure
M_a=U\C_a of size≤2, strictly contained in B. Also for each
a∈B its closure M_a is contained in B and has size≤2, by
the earlier realized-cross lemma. Write d0 for the number
of F00 sets avoiding B. That subfamily has height≤2: extend
any chain in it by union of its top with X, then by C, then
any C_a for a∈B, then by U (all four steps strict). Hence
d0≤n−b−1, and its weight is at least (d0−1)^2 if d0>0:
if the top is m points, proper omissions disjointly occupy
at most m points, giving weight at least (d0−1)m, and
m≥d0−1. In particular U00 meets B.

Let u and v be the numbers of x-only/y-only members avoiding
B. Their Cartesian cross unions are all C: the corresponding
cross complements contain B and no other large cross complement
is possible. Their variable supports P_X,P_Y inside C\{x,y}
are disjoint, since a point omitted in either side cannot be
omitted by a row of the other side. Neither trimmed-away
maximum belongs to this rectangle (they contain U00, which
meets B). Thus u,v≤n and the trimmed exceptional probability
is uv/n². The exact trimmed bounds are

    W(F00) ≤ 2n + b + (b−2)uv/n,
    W_out  ≤ 2n − 2uv/n,

where W_out is the F00 incidence weight outside B. The second
bound uses that the exceptional event has no outside-B
intersection and the c−δ−1 contribution there is nonpositive.

For clarity all occurrences of r below mean the *untrimmed*
singly count r=n+1. For any G∈F00 meeting B, the map
X'↦X'∪G over the rectangle x-only side lands in the r−u
original x-only rows outside the rectangle; it may include the
trimmed-away maximum. The number of projections of these X'
onto P_X\G is therefore ≤r−u. Write g_X=|P_X∩G|, so the crude
cardinality bound on the other projection gives

    u ≤ (r−u)·2^(g_X),    v ≤ (r−v)·2^(g_Y).

The product bound holds because the two projections determine
the original rectangle row, all its other coordinates fixed.
In particular g_X+g_Y≤1 implies u+v≤7r/6, and g_X=g_Y=0
implies u+v≤r. The two variable supports are disjoint, so each
B-active G contributes at least g_X+g_Y to W_out.

## Attached block

If some two-point closure M_a={a,b0} lies in B, then M_b0={b0}
by inclusion and separation. Every rectangle-side chain can
extend by C⊊C_a⊊C_b0⊊U, four strict steps; that side has
height≤2. Projection to its varying support is injective,
so the height-two bound and disjointness give u+v≤n−b.

Put weight zero on the support point of every two-point
closure in B, weight one elsewhere, and let w be the total
weight. Supports are atoms, disjoint from the attached leaves,
so w≥ceil(b/2). Every possible nonempty B-trace omits at most
one weighted point. Across the three *untrimmed* fibres,
each coordinate of B occurs at most r+2 times by the F11
deficit bound, so

    (w−1)(n−d0+2r−u−v) ≤ w(r+2).

If b≥5 then w≥3, and u+v≤n−b yields
d0≥n/2+5/2. But d0≤1+sqrt(W_out)≤1+sqrt(2n),
forcing (n+3)^2≤8n, impossible. Thus b≤4, and the trimmed
total bound now gives

    W(F00)−3n ≤ b−n+(b−2)(n−b)^2/(4n) < 0

since n>b and b≤4. All attached-block cases are excluded.

## All-atomic block

Now each M_a (a∈B) is a singleton. Every nonempty trace in B
therefore contains at least b−1 points. Moreover C_x,C_y
each omit at most two points of U. Indeed F00 here has n
members on ≤n−2 points; its height exceeds two by the
height-two bound. Adjoining C_x or C_y gives height at least
four on the corresponding avoiding family, so the earlier
large-closure lemma applies. Each trimmed-away maximum
therefore omits at most one B point. The occurrence bound
r+2 per B point in the original three fibres consequently
drops to b(r+2)−(2b−2)=b(n+1)+2 in total after trimming.
Writing S=u+v this gives

    (b−1)(3n−d0−S) ≤ b(n+1)+2.                       (★)

Let E=W(F00)−3n. The elementary low-excess argument in
EXCLUDE-FLOOR.md shows E≥4: excess≤3 would give n=|F00|≤6,
contradicting n≥8. If b=3, the trimmed total bound gives
E≤3−n+uv/n≤3, impossible. If b=4, it gives uv≥n²/2.
Thus W_out≤n and S≥sqrt(2)n>7(n+1)/6 (for n≥8).
Every B-active row contributes ≥2 outside B. Adding
the weight of the d0 avoiding rows then forces

    W_out ≥ (d0−1)^2 + 2(n−d0) ≥ 2n−3 > n,

where for d0=0 use directly W_out≥2n. This excludes b=4.

For b≥5, (★) gives S≥7n/4−d0−7/4. Because u,v≤n,
uv≥n(S−n). Hence

    W_out ≤ 2n−2uv/n ≤ n/2 + 2d0 + 7/2,
    d0 ≤ 2+sqrt(n/2+13/2).

The last inequality uses (d0−1)^2≤W_out when d0>0 and
is automatic if d0=0.

For n≥14, the displayed d0 bound gives
7n/12>d0+35/12 (use d0≤5 for n=14,15; for n≥16 square,
giving 49n²−898n+2545>0). Therefore S>7(n+1)/6,
and again every B-active row contributes ≥2 outside B.
Hence W_out≥2n−3, contrary to the upper bound:
n/2+2d0+7/2<2n−3 for n≥14 (after substitution and squaring,
the difference is controlled by 9n²−134n+337>0).
Both polynomials are positive at the stated thresholds
and increasing thereafter.

If n=13, then d0≤5 and S≥21−d0. For d0≤4 this gives
S≥17>7(n+1)/6, hence W_out≥23 despite its upper bound
10+2d0≤18. For d0=5, S≥16>r=14, so every B-active row
has at least one outside coordinate. Then W_out≥16+8=24
despite the upper bound 20.

Finally for n≤12 and b≥5, the exceptional union C of two
distinct ≥3 sets has size≥4, so n≥9. Each rectangle side
now has height≤3 by extending any chain by C,C_a,U. On
m_i varying coordinates its size is ≤1+m_i+binom(m_i,2):
in the complement meet-closed family each member is the
closure of at most two elements, obtained by greedily
extending the bottom closure; each addition consumes a
strict chain step. The two ground sizes add to at most
m=n−b−2. Thus S≤2+m+binom(m,2). Using d0≤n−b−1
in (★) also gives S≥3n/4+b−3/4. At n=9,10,11 the
upper bounds are 5,8,12, all strictly below the respective
lower bounds 11,11.75,12.5. At n=12,b≥6 the upper bound
is 12 and lower ≥14.25. At n=12,b=5 the sum of varying
grounds is at most 5 and S≥14, but splits 0/5, 1/4, 2/3
give upper sums 1+12, 2+11, 4+7 respectively, using u,v≤n.
All cases are impossible. This excludes t=2n+1.
