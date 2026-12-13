# At most one realized large cross complement, s=4 p=2

Use the same two critical-coordinate fibers as NESTED-BOTH.md,
R=n+1, r=n+2, and n≥13. Write B,B' for the two exceptional
complements, each of size≥2 (a singleton complement is
principal). All original F rows have size≥3, so each is size≤n−3.
On the 00 top support of size m the pointwise trimmed estimate
is f00(z)≤R α_z β_z+[z∈B]+[z∈B']. Write W for total 00
incidence. Vaughan implies W≥3R+m−3+L0, where
L0=R−1−floor(2(n−2)/3) since only the top's size excess has
been singled out and at most floor(2m/3) rows are triples.

If no actual cross complement has size≥3, W≤2R+m+I for
I=|B∩B'∩T00|≤n−3. But even without L0 the top-size minimum
W≥3R+m−3 requires I≥R−3=n−2. Impossible.

Suppose B is the unique actual large complement, b=|B|≥3,
with rectangle counts u,v and product P=uv. Let I≤|B∩B'|.
Then W≤2R+m+I+(b−2)P/R forces
    (b−2)P/R ≥ 2R−4−floor(2(n−2)/3)−I.                 (1)
The outside-B incidence satisfies
    Wout ≤ 2R+|B'\B|−2P/R.                            (2)
Here all B-rectangle crosses omit no outside-B points and
all other actual cross complements have size≤2.

## Standard active traces

If B and B' are incomparable, the union of C_B and any
B-active single or 00 row cannot be C_B'. If B⊂B' then
C_B' is below C_B, also impossible. If B'⊊B and C_B'
is unrealized, it cannot be reached either: C_B is a
realized union of opposite single rows, and adjoining any
one of these compatible rows again gives an actual cross
union. Thus in these cases any nonempty B-trace omits at
most one small principal complement. The avoidance geometry
of NESTED-BOTH.md for the B-rectangle reduces here to one
marker-free pair: outside-B variable supports are disjoint,
the sides have height≤3, 00 B-avoiders (count d) have
height≤2, and d≤n−b−1. Both single maxima meet B and are
not counted in u,v. If B is attached, or if B'⊊B gives
extra strict C_B⊊C_B'⊊C_a⊊U for a∈B', then u+v≤n−b.

Whenever u+v≤n−b, (1) alone excludes b≤4 because
I≤b and mass ≤R/2, while (1) is at least 4R/3−2−b.
For b≥5 use weights w≥ceil(b/2)≥3 inside B, choosing
w=b in the atomic case. Then active rows have ≥w−1 weight,
all untrimmed residual coordinate counts ≤r+3, and
    (w−1)(R−d+2r−u−v)≤w(r+3).
This yields d≥R/2+b−3. But Wout≤3R−b−3≤3R−8 and
Wout≥(d−1)^2≥(R/2+1)^2, contradiction.

The unresolved type under these standard traces is atomic
B and incomparable B' or B⊂B'. If incomparable, B∩B'
is empty or its union co-member is a principal staircase
member; because B atomic, the intersection is at most one.
Use I≤1 and |B'\B|≤n−b−2. If B⊂B', use I≤b and
|B'\B|≤n−3−b. The aggregate B-active incidence after
two maxima deleted gives
    (b−1)(3R−d−u−v) ≤ b*r+3          (incomparable),
    (b−1)(3R−d−u−v) ≤ b*(r+1)+2      (nested).
The per-coordinate residual counts are r+2 unless also
in B', where r+3; each removed maximum has at least b−1
B points. The union-find shape of two rectangles is not
needed. For each B-active 00 row G, joining into a side
uses at most r−u (respectively r−v) targets; if the side has
u>(r−u)2^j, G needs ≥j+1 positions from its disjoint varying
support. In particular if u+v>4r/3 the total quota is ≥3
(only 0+2 or 1+1 could avoid it). If u+v>7r/6 the total
quota is ≥2. Add (d−1)_+² from the avoidance family.

For n≥100 use the weaker nested aggregate and outside
bonus ≤R−b−3 in both branches. If b≥5, S=u+v≥7R/4−d−3,
so Wout≤1.5R+2d−2 by P≥R(S−R), whence
(d−2)^2≤1.5R+1 and d≤R/6. Therefore S>7r/6 and the
additive lower bound gives Wout≥2R−3, contradiction.
If b=3, (1) is already >R using I≤b and R≥101.
If b=4, (1) is ≥4R/3−6, hence P≥R²/2, S>7r/6 and
Wout≤5R/3−1<2R−3, again a contradiction. The remaining
13≤n≤99 scalar parameters are checked by one_large_realized.cpp
using (1),(2), the aggregate caps, disjoint height-three
projection supports, and the additive over-avoidance
incidence bound.

## Nested smaller exception of size two, actually realized

The only unhandled trace possibility is B'⊊B, with actual
smaller B' of size two. Its C_B' cannot be principal, so
for a∈B' the chain C_B⊊C_B'⊊C_a⊊U still gives u+v≤n−b.
Writing k=b−2, if k≤4 then (1) with I≤2 requires mass >R:
it is ≥4R/3−4 and R≥14. But kP/R≤kR/4≤R.
If k≥5 use the following weighted gap argument, which
also excludes the two-realized nested large-large case
with gap≥5.

Let smaller B0⊊L0 denote the two nested realized omissions,
G0=L0\B0 and k=|G0|≥5. The L0 rectangle sides have height≤2
by the chain above, so their counts u+v≤n−|L0|. Any L0-active
single or 00 row joined to C_L0 reaches C_B0 (full on G0),
U, or a principal complement of size≤2. Give weight one
to G0 points except the lower coordinates of its attached
pairs. At least w=ceil(k/2)≥3 points retain weight, and
every active trace omits at most one weighted point.
As in the weighted inequality above this forces the number
d_L of 00 L0-avoiders ≥R/2+|L0|−3, contradicting the
five-extension height bound d_L≤1. This only requires C_B0
to be nonprincipal, whether its size is two or larger.
