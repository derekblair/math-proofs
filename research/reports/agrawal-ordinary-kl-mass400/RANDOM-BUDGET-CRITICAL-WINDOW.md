# Approaching the critical tilt with a finite sparse policy

Written proof, not Lean-verified or independently reviewed. For the binary realized-budget moment G_n of [the critical-order report](RANDOM-BUDGET-CRITICAL-UPPER.md), let 0<η≤1/2. For all sufficiently large n,
```
G_n(1−η) ≥ c min(n^(5/4), sqrt(n/η), 1/η).
```
In particular G_n(1−η)=Θ_b(n^(5/4)) for 0≤η≤b n^(-3/2) and any fixed b>0, using the critical upper bound. The lower envelope alone does not settle the true crossover away from this window.

## Explicit policies and a uniform finite-scale comparison

Choose any integer 2≤K≤sqrt(n)/4 and 0<α≤1/2. In the sparse-tree coordinates of [the lower-bound report](RANDOM-BUDGET-CRITICAL-LOWER.md), take the first probability coefficient to be 1. Thereafter, while no success has occurred, choose x=α until there are fewer than m₀=4K(K+1) steps left. After the first success run the normalized transport rule x=1/(Kk) for m₀ steps or until k=K, then pad zeros. If the allotted first-success window expires, also pad zeros. Here x transforms an accumulated coefficient B>0 to B/(1−x), where the increment to the coefficient is the conditional probability coefficient for that step.

The accumulated coefficient grows by a factor at most exp(2αn+12K): before the first success use −log(1−α)≤2α; the subsequent m₀≤6K² steps have x≤1/K and each increases log B by at most 2/K. Therefore a genuine finite-scale policy is obtained by multiplying every coefficient by
```
δ = (1/4) exp(−2α n−12K),
```
ensuring δ≤A≤1/4 on every path. In particular every probability is valid.

For every leaf the actual probability times exp(D) is at least 3/4 of its sparse critical weight: the success factors cancel the same powers of δ, the Bernoulli failure factors multiply to at least 1−A≥3/4, and the correction (1−A/n)^(-(n−k)) is at least 1. This compares the finite policy directly to the sparse weights, not just in a limit.

Whenever the first success comes early enough for a full transport window, the earlier lower-bound proof gives at least c sqrt(K) of normalized sparse weight on leaves that reach exactly K. Each possible first-success time after the first trial contributes a factor α, with the sparse failure weight before it equal to 1; the first trial itself contributes factor 1. There are at least n/2 such times, since m₀≤n/2. On those leaves A≤1/4<K and the complementary binary KL term is nonpositive, so
```
D ≤ K log(K/A) ≤ C (α n K + K²).
```
Reweight each critical contribution by exp(−η D). It follows that a single explicitly specified policy gives
```
G_n(1−η) ≥ c α n sqrt(K) exp(−Cη(α n K+K²)).
```

## Select parameters

For η≤n^(-3/2), take K=floor(sqrt(n)/4), α=1/2. Both terms in the exponential remain bounded, and the prefactor is Ω(n^(5/4)). The same choice gives Ω_b(n^(5/4)) for η≤b n^(-3/2).

For n^(-3/2)<η≤1/n, take K=max(2,floor(1/(4ηn))), α=1/2. Then K≤sqrt(n)/4 for sufficiently large n and K has order 1/(ηn) (up to absolute constants). The exponential terms are bounded and the prefactor has order sqrt(n/η).

For 1/n<η≤1/2, take K=2 and α=min(1/2,1/(2ηn))=1/(2ηn). The exponential terms are bounded and the prefactor has order 1/η. These are the three displayed lower regimes. For the window upper, exp((1−η)D)≤exp(D) and the critical n^(5/4) upper applies.

This is an analytic estimate with no numerical threshold condition. It does not replace the matching fixed-s subcritical result or prove the rest of the near-critical upper envelope.
