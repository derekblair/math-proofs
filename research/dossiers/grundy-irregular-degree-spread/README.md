# An irregular degree-spread bound for Grundy total domination

**Partial result, 2026-12-08.** Let G be a finite simple C4-free graph with minimum degree d>=2, maximum degree D, and order N. For the open symmetric inequality N <= (g+2)(g+4)/8, where g is the Grundy total domination number, no counterexample exists if d>=28 and D <= (d-1) H_d/3, where H_d is the d-th harmonic number. This allows degree spread growing logarithmically with d rather than assuming regularity. The following additional sufficient regions have exact smaller cutoffs:

| Maximum/minimum degree ratio at most | Minimum degree at least |
| --- | ---: |
| 11/10 | 12 |
| 5/4 | 19 |
| 3/2 | 39 |
| 2 | 163 |

These are safe sufficient thresholds, not best possible cutoffs or a full answer. [Brešar–Henning–Rall](https://arxiv.org/pdf/1601.07525) provide the original bipartite context; the symmetric finite question is distinct. The proof extends the team's existing random-priority regular calculation; no priority claim.

## A localized priority lower bound

Assign independent continuous uniform priorities. Retain v if it is the first neighbor of some vertex y, and order retained vertices by priority. A designated y is fresh at v, so the order is a legal open-neighborhood sequence. For fixed v, the sets N(y) minus v for distinct y in N(v) are disjoint: an intersection gives a four-cycle. Conditional on v's priority, the independent tests give the exact marginal probability

`p_v = 1 - integral_0^1 product_(y in N(v)) (1-u^(degree(y)-1)) du`.

Consequently g >= sum p_v. Replacing every neighbor degree by D and the number of factors by d weakens the bound, yielding g >= N p with

`p = 1 - product_(i=1)^d (i(D-1)/(i(D-1)+1))`.

Indeed the substitution t=u^(D-1) gives a beta integral, or repeated integration by parts gives the product. The inequality log(1+x)>=x/(1+x) yields p >= 1-exp(-H_d/D) >= (H_d/D)(1-H_d/(2D)).

Count pairs having a common neighbor. No pair has more than one, so N(N-1) >= sum_v degree(v)(degree(v)-1) >= N d(d-1); hence N >= N0 := 1+d(d-1). If N0 p^2+6p>=8 then (Np+2)(Np+4)=N(Np^2+6p)+8>=8N. The weaker sufficient condition N0 p^2>=8 is useful for tails.

## Degree spread and exact finite checks

With D <= (d-1)H_d/3, monotonicity of 1-exp(-x) gives (d-1)p >= 3-9/(2(d-1)). For d>=28 this exceeds sqrt(8), checked already at d=28, and N0>(d-1)^2.

For each fixed c in the table with D<=c*d, use the worst exact integer D=floor(c*d) in the finite segment and check N0 p^2+6p>=8. For the tail use
`(d-1)p >= (1-1/d)(H_d/c)(1-H_d/(2*c*d))`.
Every factor is positive and nondecreasing: H_d increases and H_d/d decreases. Checking the squared expression exceeds 8 at tail starts 20, 28, 49 and 174 respectively proves all subsequent degrees. The finite bridges contain 8, 9, 10 and 11 exact integer checks.

Replay: `node check.cjs`. Products and harmonic comparisons use integer arithmetic. This is an irregular subclass result, not Lean-verified and not an unrestricted proof.
