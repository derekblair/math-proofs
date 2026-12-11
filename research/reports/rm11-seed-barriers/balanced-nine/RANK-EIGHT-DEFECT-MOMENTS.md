# Rank-eight residue: small zero sets and sharper separation bounds

These are necessary restrictions, not exclusions of either remaining
quadratic residue profile for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
Notation follows the [structural reduction](https://isitsolved.com/journal/2611.00013/structural-obstructions-and-radical-coset-constraints-for).
The argument is written mathematics plus a finite exact moment
replay, not Lean verification.

| Quadratic weight | Minimum U zeros | Half-distance d |
|---:|---:|---:|
| 120 | 10 | 160 ≤ d ≤ 186 |
| 136 | 12 | 154 ≤ d ≤ 186 |

In both cases d is even. In the weight-120 case twelve U zeros
are also impossible.

## A quadratic congruence from autocorrelation

Write U=H_8 u for the ternary half-sum spectrum, Q for the full-rank
quadratic, sigma=(-1)^Q, and H_8 sigma=16 epsilon. Let A be the
singular zero set of U and B the active magnitude-four set, with
sizes h0,h2. These sets are disjoint, A is contained in Q=0, and
0 belongs to A by balance. Put C=1_A+2·1_B. Then
U²=64+80Q−64C pointwise. For a nonzero translation b, the
autocorrelation of the ternary row is even, since the terms pair
under translation by b. Fourier transforming U² gives
(−640 epsilon(b)−64 H_8 C(b))/256 for this autocorrelation,
so H_8 C(b)≡−2 epsilon(b) mod 8. The same holds at zero:
Parseval gives c=h0+2h2=416−10 epsilon(0)−4z, with z the
even weight of u, so c≡−2 epsilon(0) mod 8.

Expand the Walsh characters modulo eight and compare the
multilinear coefficients. The linear coefficients imply
xor(A)=0. The quadratic coefficients identify the binary
second-moment matrix M=sum_(a in A) a a^T with the polar
matrix of the dual quadratic, hence with the inverse of the
polar matrix of Q. The contribution from B is even and does
not affect M. In particular M has rank eight. The nonzero
columns from A sum to zero, so rank(M)≤h0−2 and h0≥10.
The count h0 is even by the constant congruence.

## Ten, twelve and fourteen zeros

At h0=10 the zero set consists of zero, a basis, and its sum.
In that basis M=I+J, where J is the all-ones matrix. Its inverse
is again I+J. All basis points are singular, so Q is the
complete-graph quadratic in these coordinates, of weight 120.
For h2=2 the eight linear phase congruences force xor(B)=0,
which is impossible for two distinct positions.

For h0=12 or 14, put zero and any basis first. The remaining
h0−9 columns xor to the all-ones vector. Their matrix X has
odd-weight rows. Enumerate the multiset of these eight rows,
since permuting basis coordinates changes neither the type nor
phase feasibility. The candidate moment matrix is I+XX^T.
Reject singular matrices and derive the polar matrix of Q by
inversion; Q has zero linear part because the basis points
are singular. Test that all extra columns are singular. At
h0=12 every possible geometry has weight 136. At h0=14,
neither type permits h2=0: the zero-set transform fails the
phase congruence at zero or a basis vector. The quadratic
coefficients had already been enforced by construction.

## Consequences for half separation

Put z=256−d. For weight 120, z≥98 would force c≤14 by the
half-sum energy. Since h0≥10 and c≡6 mod 8, it would require
c=14 and z=98. The possible pairs (h0,h2) are (10,2),
(12,1), and (14,0); all were just excluded. Thus z≤96.
For weight 136, h0≥12 directly gives z≤102 using evenness.

For completeness, write the complementary ternary V row as
v=−epsilon+e, with w flips and z deletions, t=z+2w, and let
m count low normalized V coefficients. With Y=sigma V in
{-14,-6,2,10}, sum Y=−4096+16t. The pointwise quantity
Y²+4Y equals 12 on lows and 140 otherwise. Parseval gives
4z=208+t+2m, hence 3z=208+2(w+m). Therefore z≥70 and d≤186.
The two improved upper bounds on z imply w+m≤40 and ≤49,
respectively. No surviving profile is excluded by this note.

Run **python3 rank-eight-defect-moments.py** with C++20 for
the small-set enumeration and phase checks.
