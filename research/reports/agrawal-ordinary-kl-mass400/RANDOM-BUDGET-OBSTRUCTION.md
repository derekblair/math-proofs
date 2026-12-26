# Random predictable budgets: no horizon-free KL moment bound

Written result, not Lean-verified. This sharpens the two-trial obstruction in [ADAPTIVE-BUDGET.md](ADAPTIVE-BUDGET.md). No claim of priority or of an optimal horizon-dependent rate. The setting is a deterministic horizon n and adapted Bernoulli draws X_i with means p_i=E[X_i|F_(i−1)], count K=∑X_i and predictable total A=∑p_i. Let D=n KL(K/n||A/n) for the realized budget.

## Divergence under stopping and deterministic padding

For every L>0 and ε>0 there is some deterministic n and an adaptive policy with P(D≥L)≥1−ε. Thus sup over horizons and policies of E exp(sD) is infinite for every fixed s>0; even E D is unbounded.

Use independent fair coins and let R_t be the number of heads minus tails at time t. Stop at the first t for which R_t≥sqrt(8Lt). At deterministic horizon n truncate this stopping time to T≤n; draw fair until T and then use deterministic zeros for i>T. The stop rule uses only observations so far, so p_i is predictable: 1/2 on the fair part and 0 afterwards. At the terminal horizon A=T/2 and K=(T+R_T)/2, even when T=n. For K≥A>0,
```
D ≥ K log(K/A) − K + A
  ≥ (K−A)^2/(2K)
  ≥ R_T^2/(8T).
```
The first inequality uses x log(x/y)≥x−y for the complementary bin; the second integrates the Poisson KL second derivative 1/x on [A,K], bounded below by 1/K. The event of stopping by n therefore implies D≥L. The one-sided classical fair random walk law of the iterated logarithm guarantees that R_t/sqrt(t) almost surely exceeds every fixed positive constant infinitely often. Let n grow to give crossing probability ≥1−ε. This is the usual time-uniform LIL obstruction expressed in a fixed-horizon realized-budget statistic; see [Howard, Ramdas, McAuliffe and Sekhon](https://arxiv.org/abs/1810.08240) for time-uniform context.

Finite arithmetic check: at integer L=2, an exact prefix DP adds both possible next coin outcomes, takes a crossing when 2k>t and (2k−t)^2≥8tL, and propagates its absorbed path count by doubling. It verified active plus absorbed weight equals 2^n for n=64,128,256,512,1024; absorbed fractions rounded down to six decimals were .000190, .000318, .000467, .000621, .000783. This checks the crossing recurrence, not the LIL.

## A conservative finite-horizon upper bound

For each fixed real λ, the exponential process with terminal value
```
L_n(λ)=exp(λK) / ∏_i (1+p_i(exp(λ)−1))
```
has mean one by conditioning at each step. By concavity of p↦log(1+p(exp(λ)−1)), it is at least exp(λK−n log(1+(A/n)(exp(λ)−1))) pathwise.

For each possible fixed k=1,…,n and x>0, on the upper-side event K=k, A<k and D≥x, one has A≤a, where a∈(0,k) uniquely solves n KL(k/n||a/n)=x. Choose λ>0 maximizing the exponent at a; the same exponent only increases as A decreases. For k=n take λ→+∞ at that a, bounding the event first for each finite λ. Thus Markov's inequality bounds each such event by e^(−x). The reflected argument covers lower-side k=0,…,n−1. The endpoints A=0,n are deterministic on their respective events up to a null set (at each index a zero or unit conditional probability forces its event almost surely).

This proves P(D≥x)≤min(1,2n exp(−x)). Integrating from 0 to log(2n) and then to infinity gives E exp(sD)≤(2n)^s/(1−s) for 0<s<1. The union bound is deliberately conservative. It depends on K being integer; the divergence construction already uses Bernoulli draws.
