# Thirteen unmarked vertices in a projective cubic polyhedral map

Let G be finite, simple, connected, cubic, and cellularly embedded in
the projective plane with a polyhedral embedding. If at most thirteen
vertices do not lie on original facial triangles, then G has a simple
cycle of length 4, 8, 16, or 32. This is a scoped result, with no
total-order, edge-width, or face-degree cap. It is not the unrestricted
Erdős–Gyárfás conjecture. Geometry is handwritten, not Lean.

Assume all four lengths absent. Apply the two triangle contractions,
polyhedrality, and the cycle-lift formula from the prior proof. Write
u for the original unmarked count, b for bare second-core vertices, T
for second marks, and N for second-core order. The identity u=b+T
holds. The pinned u≤12 result handles u<13; the pinned b≤10 result
handles all T≥3. The three remaining branches are u=13, T=0,1,2.

For T=0, the prior exact cap-free certificate gives
N≤(3398/1119)b−(2790/373)χ; at b=13,χ=1 this is 35804/1119<32.
For T≤2, the exact parametric cap in the neutral-conservation packet
gives N≤(546458/167241)b−(551810/55747)χ+(54902/167241)T.
Substituting b=12,T=1 gives 4956968/167241<30, and substituting
b=11,T=2 gives 4465412/167241<28. The caps permit arbitrary long
faces via the aggregate tail. N is even by cubicity. The simple dual
has F=N/2+1 vertices, 3N/2 edges, and maximum degree F−1, so N≥10.
Consequently it suffices to test all even orders from 10 through
30, 28, and 26 respectively, i.e. exactly 30 fixed cases.

In each fixed model keep every possible palette from the previous
necessary incidence model, except those ruled out by u_f≤b,
m_f≤N−b−T, s_f≤T on a simple face boundary. Remove any star count
which would force occurrence of such an excluded small palette; keep
the wildcard long-face sector. The equality incidences for the three
types of vertices count 3b, 3(N−b−T), and 3T. Face counts and stars
are nonnegative integers. There is no tail after the fixed-degree
cutoff, since dual simplicity bounds the degree by F−1.

The color-only subset Hall rows follow exactly the previous proof:
for each central state f and set K of possible unordered endpoint
color pairs, neighbors in the group which can only use K need distinct
K slots on the facial cycle. Bound these slots by the exact rotation-
fixed word DP, then add the at most F−1−d_f nonneighbors and exclude
the specified center itself correctly by the self-state adjustment.
Binary presence p_f is linked by p_f≤x_f≤Fp_f and p_f≤1.
The old color contact test conservatively enumerates all long flags
consistent with both incident palettes, then checks the interval for the
two-face simple union boundary.

For the T=1 branch, strengthen these rows by the two neutral-port
results (see PROOF.md in that packet). An S corner has two decorated
tokens, a short corner contributes (N,Q) in one order and a long
corner contributes (L,L). Across a shared edge N is preserved and
Q mates L. Counting each incidence gives exact global equalities of
the opposite decorated edge signatures. The signed-potential rows
use exact maximal potentials on every palette. Decorated Hall rows
use the same distinct slot rule, but K now describes decorated
edge pairs. The permitted selected K masks in general.py need not
include every valid row: every included inequality is necessary.
Union palette arithmetic is checked against the established lifting
interval. These constraints are valid on a nonorientable surface:
no consistent choice of traversal orientation is used.

Every fixed-order integer case has a complete split-tree certificate.
Leaves provide integer equality multipliers and nonnegative inequality
multipliers, whose combined left coefficients are nonnegative on
nonnegative variables and whose combined right side is negative.
The verifier checks exact arithmetic and both branches of each split.
The two cap witnesses use exact rational arithmetic. No optimization
solver or external cubic-graph census is needed for replay.

Pinned prior projective theorems (math-proofs #233):
u≤12, commit 7f3471141b880cbc6b188a40c76f8a23bb007e54;
bare b≤10,
https://github.com/derekblair/math-proofs/blob/6b384d6d89203dcf02b03086e1a6f94348c1062a/research/eg-projective-bare10/PROJECTIVE.md

Run `python3 check-u13.py` after validating the manifest for exact full replay.
The integer certificate log lists all orders, leaf counts and uses of
inequality rows unique to the decorated model.
