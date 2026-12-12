# Independent sparse directions for random categorical budgets

Written lower bounds, not Lean-verified or independently reviewed. For n adapted draws taking one of d fixed labels, let K_i be counts and A_i the realized sum of conditional probabilities of label i. The plug-in statistic is D=∑_i K_i log(K_i/A_i), with zero terms interpreted continuously. For fixed d≥2, its worst-case moment G_{n,d}(s) satisfies
```
G_{n,d}(s) = Ω_{d,s}((log n)^((d−1)s) (log log n)^((d−1)s/2)),   0<s<1;
G_{n,d}(1) = Ω_d(n^(5(d−1)/4)).
```
Compared with using disjoint pairs, a common baseline uses all d−1 sparse directions. These are lower bounds only for d>2. For d=2 see the matching [subcritical](RANDOM-BUDGET-SHARP-ORDER.md) and [critical](RANDOM-BUDGET-CRITICAL-UPPER.md) upper bounds.

## Common-baseline phase construction

Use labels 0,1,…,d−1. Divide the deterministic horizon into d−1 groups of m=floor(n/(d−1)) trials, padding any remainder with label 0. In phase i allow only labels 0 and i, and use independent underlying randomness across phases. Each phase has an arbitrary adapted Bernoulli policy for success label i; its probabilities depend only on outcomes within that phase. Define the nonnegative Poisson score g(k,a)=k log(k/a)−k+a. Since the budgets and counts both sum to n, the actual statistic obeys
```
D = ∑_{i=0}^{d−1} g(K_i,A_i) ≥ ∑_{i=1}^{d−1} g(K_i,A_i).
```
In particular, E exp(sD) is at least the product of the independent phase moments for any s≥0. The common baseline requires no assertion that the full multinomial statistic factors.

## Subcritical phases

The stopping policy in RANDOM-BUDGET-SHARP-ORDER.md used m^{2/3}-scale blocks of rare Bernoulli draws, coupled to independent Poisson(1) block counts, and stopped at a Darling–Erdős crossing. Its lower bound already came from the Poisson score itself: on a crossing, g(K_i,A_i)≥u²/2−o(1), with u²/2=log log m+(1/2)log log log m+O(1). The crossing has probability bounded from below. Thus each phase contributes Ω_s((log m)^s(log log m)^(s/2)); take their product. The underlying maximum law is classical [Darling–Erdős](https://www.renyi.hu/~p_erdos/1956-01.pdf).

## Critical phases

Apply [the sparse Bellman lower bound](RANDOM-BUDGET-CRITICAL-LOWER.md) directly to g rather than the binary KL. On each finite Bernoulli tree choose p_t=δ a_t and pass to δ↓0. A leaf with k successes and budget coefficient B contributes
```
k^k exp(−k) · ∏_{successful t} a_t / B^k
```
to the limiting moment. The only change to the Bellman proof is terminal coefficient C_k=k^k exp(−k), including C_0=1. After dividing by (k−1)! the same terminal lower bound c sqrt(k) follows from Stirling, and the transport argument with target k on order sqrt(m) is unchanged. This gives Ω(m^(5/4)) in each phase; take the product.

For comparison, the elementary critical upper G_{n,d}(1)≤d^n extends from the binary model. On a fixed word, for each label multiply ∏ of its actual path probabilities by K_i^(K_i)/A_i^(K_i); the factor is at most 1 by AM–GM, including the zero-count conventions. The reciprocal conditional likelihood on the word is a nonnegative supermartingale, so each word contributes at most 1 in expectation. This is deliberately not a matching result. At s>1 the supremum is infinite already for a single draw with a vanishingly rare label.

The iid fixed-reference problem is treated by [Agrawal](https://arxiv.org/abs/1904.02291); it does not assume a random realized reference budget. No priority claim is made for this adaptive lower-bound construction.
