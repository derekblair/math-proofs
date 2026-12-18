# Realized predictable budget: the sharp logarithmic exponent

Written bounds, not Lean-verified, no priority claim. In [the realized-budget setting](RANDOM-BUDGET-OBSTRUCTION.md), let G_n(s) be the supremum of E exp(sD) over all n-step adapted Bernoulli policies. For every fixed 0<s<1,
```
G_n(s) = (log n)^(s+o(1))     as n → ∞ .
```
This identifies the power of log n, not the multiplicative constant or possible smaller log-log factors.

## Upper: a shared multiplicative grid of tilts

Write F_{k,a}(λ)=λk−n log(1+(a/n)(exp(λ)−1)). The earlier exponential martingale bounds P(F_{K,A}(λ)≥y)≤exp(−y) for each fixed λ. Work first on K>A, 1≤K≤n−1. For threshold x≥1 and count k, let a_k∈(0,k) solve D(k,a_k)=x. On the target event A≤a_k. Its crossing tilt λ_k maximizes F_{k,a_k} and is positive. It belongs to a common interval:
```
x/n ≤ λ_k ≤ x+1+log n .
```
For the lower bound use F_{k,a_k}(λ_k)≤λ_k k≤λ_k n. For the upper bound, Poisson KL gives x≥k log(k/a_k)−k+a_k, so log(k/a_k)≤x/k+1. In the exact tilt log(k/a_k)+log((n−a_k)/(n−k)), the second term is at most log n.

For fixed η>0 use λ_j=(x/n)(1+η)^j, for j=0,…,floor(log(n(x+1+log n)/x)/log(1+η)). Choose the grid point immediately below λ_k. Concavity in λ and F(0)=0 show that F_{k,a_k}(λ_j)≥x/(1+η). Monotonicity in a at positive λ gives the same bound at A≤a_k. The reflected grid handles K<A; the two extreme counts K=0,n have tails ≤exp(−x) each by the earlier fixed-count argument. For x≥1 the grid count is at most
```
J = 1 + floor(log(n(2+log n))/log(1+η)).
```
Hence P(D≥x) ≤ (2+2J) exp(−x/(1+η)). Set b=1/(1+η) and C=max(exp(b),2+2J) so min(1,C exp(−bx)) covers also 0≤x<1. For s<b integration gives G_n(s)≤C^(s/b)/(1−s/b). For fixed s choose η=1/log log n for sufficiently large n. The resulting bound is O_s((log n·log log n)^s).

Numerical diagnostic (not part of the proof): 5,600 crossing-tilt/grid instances at η=.17 found minimum F(λ_j)/x about .87696 against required .85470. The proof uses no numerical threshold test.

## Lower: independent blocks at a deterministic horizon

Fix 0<ε<1, choose an iid Bernoulli success parameter q>0 small, and write σ²=q(1−q) and W_t=S_t−qt. Pick constants 0<γ<α<1 with (1−q)γ²>1−ε. At horizon n examine t_j=r^j in [n^(1/4),n^(1/2)] for a sufficiently large fixed integer r. There are Θ_r(log n) such times and their preceding blocks (t_j/r,t_j] are disjoint. Put u=sqrt(2 log log n).

First, there is a constant C=C(q) for which every preceding partial sum satisfies W_(t_j/r)≥−C σ u sqrt(t_j/r) with probability 1−o(1). Hoeffding's inequality bounds each violation by exp(−2 C² σ² u²); take C with 4 C² σ²>2 and use the union bound. Second, each independent block centered sum exceeds α σ u sqrt(t_j(1−1/r)) with probability at least c_q (log n)^(-α²)/sqrt(log log n) for all sufficiently large n. This follows from the Gaussian tail lower bound and the Berry–Esseen error O_q((t_j(1−1/r))^(-1/2)), negligible uniformly since t_j≥n^(1/4). The chance that no block exceeds this threshold tends to zero because α²<1.

Choose r so that α sqrt(1−1/r)−C/sqrt(r)>γ. It follows that with probability 1−o(1) some W_(t_j)≥γ σ u sqrt(t_j). Realize the policy by drawing Bernoulli(q) until the first such grid crossing and then padding deterministic zeros; if no crossing occurs, draw through the last grid time and then pad. At the observed crossing T≤sqrt n one has A=qT, K≥A+γ σ u sqrt T. As above, D≥(K−A)^2/(2K), and this last function is increasing in K≥A. Substitute the threshold K=A+γ σ u sqrt T. Since T≥n^(1/4),
```
D ≥ (1−q) γ² log log n / (1+o(1)) ≥ (1−ε) log log n
```
for all sufficiently large n, uniformly on crossings. Hence G_n(s)≥(1−o(1))(log n)^(s(1−ε)). Since ε was arbitrary, combine with the upper bound for the claimed exponent.

The techniques are standard in self-normalized concentration (exponential supermartingales, geometric peeling, and iterated-logarithm barriers); see [de la Peña, Klass and Lai](https://arxiv.org/abs/math/0410102) and [Howard et al.](https://arxiv.org/abs/1810.08240). The contribution here is the explicit upper and matching exponent lower for this particular deterministic-horizon, random-budget plug-in KL statistic. Do not infer that this formulation is unprecedented without a fuller check.
