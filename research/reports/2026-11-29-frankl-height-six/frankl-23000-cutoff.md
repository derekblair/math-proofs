# A 23,000 ground-label cutoff at height six

**Theorem.** Every smallest empty-set-free strict-majority Frankl
counterexample of inclusion height at most six has fewer than 23,000
ground labels. This improves the [24,000 cutoff](frankl-24000-cutoff.md).
It is not a bound on the number of family members; the remaining finite
range has not been searched.

Use the same minimum complement normalization with n ground labels and
2t intersection-closed members; t≥2n−1 and every label occurs at least
t times. Assume n≥23,000. The [new high-mass bridge](frankl-23000-high-mass.md)
rules out t>19n: its initial square-root threshold gains from the sizes
of all three retained planes, then lowers the threshold through the
three seeded stages 171, 101, 71.

## Weighted rank-four star moment

Let the containing stars of selected rank-four closed sets have sizes
g_i≥3, with pairwise star intersection at most one. Write M=2t and suppose
g_i≤δM. As in the earlier ambient argument, a pair of distinct members
belongs together to at most one of these stars. With w_i=(g_i−1)(g_i−2),
set F(X)=Σ_{i:X in star i} w_i. Then T=Σ_X F(X)=Σ_i g_i(g_i−1)(g_i−2).
By Cauchy–Schwarz and one-point overlap,

    T² ≤ M Σ_X F(X)²
       ≤ M [Σ_i g_i w_i² + (Σ_i w_i)²]
       ≤ M [(δM−1)(δM−2) T + M²(M−1)²].

For the last inequality, w_i≤(δM−1)(δM−2) and
Σ_i w_i≤Σ_i g_i(g_i−1)≤M(M−1). The case of no qualifying star is immediate;
otherwise δM≥3. Therefore the probability p that three distinct members
fall together in a selected star satisfies

    p = T/[M(M−1)(M−2)],
    p² ≤ δ² p + M/(M−2)².

This joint constraint improves the preceding separate heavy/light estimate
in the regime needed here. No asymptotic estimate is used to choose its
numerical parameters.

For t≥15.9n, assume all rank-at-most-three sets have size at most αn
with α=.12477. Restrict attention to rank-four sets exceeding αn.
Disjoint excess gives g_i≤(1−α)n+1, and thus δ=.02753 suffices for
M≥731,400. Trace propagation gives rank-four size <.257n since
α(2−2δ)/(1−2δ)<.257. The quadratic bound at p=.00161 has positive
derivative and strict margin already at M=731,400; its right-hand
correction decreases for larger M. It follows that p<.00161, whence

    E[triple intersection size]/n ≤ .12477+(.257−.12477)·.00161 < .12499,

contrary to marginal half-frequency and sampling without replacement.
The rank-three occupancy cap remains .69t since its error is below
.0047. If every line were at most .02952n, the trace bound would force
a large rank-three set's occupancy to exceed .69t. Thus the high
regime has a line longer than .02952n.

## Remaining ambient and projected regimes

For t≤12n, retain the original .113n rank-three witness and .02607n line
bound. At n≥23,000 the low-regime star estimates hold with M≥91,998;
107 stars of size at least .01M cannot fit, total large-star sum is at
most M+5,565, and the occupancy error below .0133 still gives cap .70t.

For 12n≤t≤15.9n, retain the 24,000 middle proof with M≥552,000, α=.1242,
δ=.0365, rank-four size cap .259n, 914 large stars excluded at threshold
.002M, total large-star incidence <1.83M, and occupancy error below .0054
for cap .691t. These constants still force the .02925n line threshold.

Use the [same projected certificate as before](frankl-24000-cutoff.md)
with N=23,000 and (T,K)=(12,.02607),(15.9,.02925),(19,.02952).
The endpoint transfer inequalities remain strict: B=1−K and
S=1−[1+T(1+1/(KN−1))]/(KN) satisfy S>B, and K²N exceeds the transfer
numerator. Use thresholds 300 and 40, and minimize the overlap bound
over j=2,...,19 in each quartic cell. The impossible heavy and long
counts are (19,32),(25,51),(29,76) respectively. In the small cubic
range b>211 makes j=47 admissible. No exceptional cover-cell proof
is required at these endpoints.

The rational replay checks 1,704 / 2,351 / 3,065 positive quartic
comparisons, 50 / 84 / 82 residual contradictions and 101 cubic
checks per regime. The independently audited high bridge has 35 exact
boundary checks. Lean checks the ambient arithmetic and the exact
quadratic comparison; the combinatorial geometry and full cutoff
are written proofs, not a complete Lean formalization. No priority claim.
