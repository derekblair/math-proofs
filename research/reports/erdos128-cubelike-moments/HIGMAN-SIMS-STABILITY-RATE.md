# Quantitative square-root edit stability at 7/50

For a finite simple triangle-free graph G set k=7/50 and
Δ=k−q_min(G)/N. There is an effective absolute constant C≥1
specified below. Whenever e=√(CΔ)≤10⁻¹⁶, G can be made into
a rounded balanced Higman–Sims blowup by at most
4·10¹² e N² edge edits. In this same band G has a half
with fewer than N²/50 edges.

This strengthens the [qualitative stability theorem](HIGMAN-SIMS-SPECTRAL-STABILITY.md)
to an O(√Δ) edit rate using a direct local argument, without
spectral truncation or compactness. The conservative threshold is
not claimed to be numerically useful. It relies on the
[Cai–Chen–Zhang certificate](https://arxiv.org/html/2610.14503v1)
and the [exact nonedge-root rank witness](HIGMAN-SIMS-EQUALITY.md).
No Lean verification, independent review or solution of all #128.

The case Δ=0 is already the exact equality theorem, so in the
bounds below assume e>0.

## A. Extract two local mean-square estimates

Use a_x=deg(x)/N and c_xy=|N(x)∩N(y)|/N. Put a₀=11/50,
c₀=3/50 and h=a₀−c₀=4/25. All expectations of vertex pairs
are over independent uniform ordered vertices, with replacement.

For the two-nonedge-root type σ, let p be its conditional flag
vector, V the 57×54 matrix, and W=(q_certificate I+X_σ)/a_σ²
the fixed positive definite form from the preprint, in the scale
where the paper's equation (40) gives the flag sum-of-squares
for −trace(BF). Let v_d and v_c be the coefficient vectors for

    f_d = a_x²−a₀ a_x,
    f_c = c_xy²−(7/25)c_xy+c₀ a_x,

as conditional expectations over its three unrooted positions.
For example a square uses the proportion of ordered pairs
of distinct positions satisfying the required neighbor property.
Both vectors kill the three-dimensional kernel: on the empty
flag and the two Higman–Sims root distributions all displayed
polynomials are zero. Therefore solve V w_d=v_d, V w_c=v_c
over the rationals, using the 54 indexed rows in the rank witness.

Let Γ>0 be the minimum diagonal-dominance margin of W, and set

    C₀ = (45 trace(B)/Γ)(||w_d||²+||w_c||²),
    C = max(1,1000 C₀).

These are computable from fixed rational certificate data. The
factor 45 bounds trace(D) since each of the five preprint columns
has entries at most 3 in absolute value. To verify this, use
row sums ≤1 in M=A/N, the formulas
U₀=(M−1/50)(A_:x−A_:y), U₃=(M+2/25)U₀, and the stated
degree-difference formulas for U₁,U₂,U₄.
The preprint's signless energy inequality implies
−trace(BF)≤Δ trace(BD); its flag decomposition is nonnegative
on each type. The σ summand alone bounds
Γ E[(1−A_xy)||Vᵀp||²]. Applying Cauchy–Schwarz to each w
gives E[(1−A_xy)(f_d²+f_c²)]≤C₀ Δ.

Since the claimed band ensures q_min/N≥13/100, every a_x
is at least 13/100 by a coordinate test. Also 1−a_x≥13/100,
since x has a neighbor y and their neighborhoods are disjoint.
Thus the nonedge weight of each x is ≥13/100.
It follows that E(a_x−a₀)²≤500 C₀ Δ. For nonedges the product
(c_xy−c₀)(c_xy−a₀) differs from f_c by c₀(a_x−a₀).
At least one of the two root distances is ≥2/25, so the
distance to the nearer root is bounded by the absolute product
divided by 2/25. Squaring and using the degree estimate gives

    E(a_x−a₀)² ≤ e²,
    E[(1−A_xy) dist(c_xy,{c₀,a₀})²] ≤ e².

The corresponding global mean absolute errors are ≤e.

## B. Find large approximate twin classes, then round each block

Call x good if |a_x−a₀|≤10⁻⁴ and its own mean nonedge
squared codegree error is at most 10⁻⁸. The bad fraction
is at most 2·10⁸ e².

For good x let p_x be the proportion of y nonadjacent to x
whose codegree is nearer a₀ than c₀ (ties resolved either way).
The row identity E_y c_xy=E_z A_xz a_z differs from a₀ a_x by
at most e. Approximating nonadjacent c_xy by its nearer root
costs at most 10⁻⁴ on average in the row, while adjacent
codegree is zero. Consequently
|h p_x−[a₀ a_x−c₀(1−a_x)]|≤e+10⁻⁴, so

    |p_x−1/100| < (2.28·10⁻⁴)/h.

Among these near-root y, those with codegree error >0.003
have fraction at most (10⁻⁴/0.003)². If y is also good
and its error ≤0.003 then
D(x,y)=|N(x)△N(y)|/N≤0.0062<0.01.
Subtracting the stated exceptions gives a ball of good vertices
of radius 0.01 and mass greater than 1/200 about every good x.

Choose a maximal set of good centers separated in the row
pseudometric D by more than 0.02, and assign each good vertex
to a nearest center. The radius-0.01 balls are disjoint and
belong to their own centers, so each class has mass ≥1/200,
there are at most 200 classes, and within-class D≤0.04.
In a class any pair has c_xy≥0.1999, hence is nonadjacent
and its nearer codegree root is a₀. The global integral
of within-class D over ordered pairs of good vertices is at
most 4e, by D=a_x+a_y−2c_xy and the mean absolute bounds.

Round each class-to-class block to its majority indicator.
For a block of density p, the disagreement between two
independent random entries is 2p(1−p), at least its
minority fraction. Changing a sampled row and then a sampled
column bounds this disagreement by the sum of the corresponding
row-replacement and column-replacement disagreement fractions.
Summed over the class blocks, each of these fractions is at
most 200 times the global within-class D integral (condition on
two vertices in the same class, dividing by at most one class
mass). Thus the total ordered-pair disagreement on good
vertices is at most 1600e. Within-class blocks are zero.
Assign bad vertices arbitrarily to the existing classes,
and incur at most twice their fraction in ordered-pair changes.
The resulting template T differs from G on fraction Z≤2000e
of ordered pairs and every class has weight ≥τ=1/200.

If the class graph had a triangle, even one orientation of it
would produce triangle density at least τ³. Triangle-density
difference under Z pair edits is at most 3Z, by replacing
one factor at a time. Since 3Z≤6000e<τ³, the template is
triangle-free.

## C. Recover Higman–Sims and its weights

Use weighted degrees d_i and codegrees c'_{ij} of template T,
with class weights summing to one. The mean mismatch of each
original adjacency row from its template row averages to Z.
Within class i this average is at most Z/τ, so
|d_i−a₀|≤(Z+e)/τ<5·10⁵e.

For a nonadjacent template pair i,j, average over original
vertices in the two classes. The difference between their
original codegree and c'_{ij} is bounded by their two
row disagreements. The mean original nonedge root error
conditional on the class pair is at most e/τ². Original
adjacent pairs have conditional probability at most Z/τ²,
and can be charged at most one. Thus c'_{ij} is within
2Z/τ+(Z+e)/τ²<10⁸e of c₀ or a₀.

Merge identical rows of the template class graph; this does
not change any actual adjacency. Remaining class weights
are still ≥τ, and the same bounds hold. If distinct nonadjacent
rows had codegree within 10⁸e of a₀, their weighted row
distance d_i+d_j−2c'_{ij} would be at most 201000000e<τ.
But distinct rows differ at a class of weight ≥τ. Hence
every distinct nonadjacent pair has codegree within 10⁸e of c₀.

For each class i of weight w_i, the squared-kernel row identity yields

    Σ_j w_j c'_{ij} = Σ_z w_z T_iz d_z = a₀ d_i + O(5·10⁵e).

The same sum is w_i d_i+(1−w_i−d_i)c₀ up to error 10⁸e,
using zero codegrees on adjacent pairs and the diagonal d_i.
Together these inequalities give |w_i−1/100|<7·10⁸e.
Summing over the at most 200 classes forces their integer count
to be exactly 100: its discrepancy from 100 is ≤1.4·10¹³e<1.
The same rounding of weighted degrees and distinct nonedge
codegrees to the number of classes forces 22 and 6,
respectively (multiply by 100; the accumulated errors are <1).
Hence the quotient is the [unique srg(100,22,0,6)](https://ir.cwi.nl/pub/2554/2554D.pdf).

To balance the class sizes, choose any floor/ceiling size vector
summing to N. If 100 divides N, the total size adjustment is at
most Σ_i |n_i−N/100|. Otherwise this sum is at least 1, because
every integer n_i differs from N/100 by ≥1/100; increasing the
bound by 100 is at most a factor 101. Reassign at most half
the total adjustment and change at most N incident edges
per reassigned vertex. Including the ZN²/2 prior edits gives
the claimed 4·10¹² e N² bound.

For the sparse half use the unbalanced template directly.
The 50 fixed Higman–Sims classes inducing a 175-edge graph
have total size within 3.5·10¹⁰ eN of N/2 and at most
175(0.01+7·10⁸e)²N² edges. Rounding to floor(N/2) takes
at most twice that size error: when N is odd, the discrepancy
from N/2 is already at least 1/2. Accounting for the original
edits gives normalized edges at most

    175(0.01+7·10⁸e)² + 2000e + 7·10¹⁰e < 1/50

for e≤10⁻¹⁶. This gives the effective spectral-band threshold
Δ≤10⁻³²/C.

Run `node check-hs-stability-rate.mjs` for exact rational
constant comparisons and a separate replay of the block-majority
inequality on all 5,050 binary rectangles of sizes at most
3×4. This is not a formal verification of the general argument.
