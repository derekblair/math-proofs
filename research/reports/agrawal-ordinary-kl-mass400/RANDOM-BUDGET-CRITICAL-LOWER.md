# The critical random-budget KL moment is superlinear

Written proof, not Lean-verified, no publication-priority claim. In the adapted Bernoulli model of [RANDOM-BUDGET-SHARP-ORDER.md](RANDOM-BUDGET-SHARP-ORDER.md), the worst-case critical moment satisfies
```
G_n(1) = sup E exp(n KL(K/n || A/n)) = Ω(n^(5/4)).
```
This improves the elementary linear lower bound. No matching upper bound is proved here.

## Sparse-policy limit and a finite recursion

For a fixed n choose a binary tree of conditional probabilities p_i=δ a_i along each path, with nonnegative finite coefficients fixed before δ tends to zero. The first coefficient can be 1. When there are k successes and total coefficient B=∑a_i>0, the terminal leaf contribution converges to
```
C_k · ∏_{successful i} a_i / B^k,
C_k = k^k (1−k/n)^(n−k),     C_0=1.
```
Indeed, the Bernoulli path probabilities contribute δ^k times the success coefficients, the failure factors tend to 1, and exp(D) contains δ^(−k) with the indicated constant. All limits are over a finite tree; each such policy is valid at small enough δ.

With a positive accumulated coefficient B and k previous successes, normalize by B^(−k) and discard the fixed product from past successes. The optimal remaining coefficient V_{m,k} at m future steps is independent of B. At the next step put a=uB, x=u/(1+u). A failure gives (1−x)^k V_{m−1,k}; a success gives x(1−x)^k V_{m−1,k+1}. Thus
```
V_{0,k}=C_k,
V_{m,k}=sup_{0≤x<1}(1−x)^k (V_{m−1,k}+x V_{m−1,k+1}).
```
This is an exact supremum within the sparse limiting family, not a full-class upper comparison. For k=0 it gives V_{m,0}=V_{m−1,0}+V_{m−1,1}, by finite choices of x tending to 1. The actual first trial has B=0 before it, and then B=1: its two branches yield the same sum V_{n−1,0}+V_{n−1,1} for the sparse moment. Hence the achievable supremum in this family is V_{n,0}=1+∑_{m=0}^{n−1}V_{m,1}.

## Transport to order sqrt(n)

For k≥1 put W_{m,k}=V_{m,k}/(k−1)!. The normalized transition for any fixed x is
```
(1−x)^k [W_{m−1,k} + kx W_{m−1,k+1}].
```
Choose K=floor(sqrt(n)/4)≥2 and use x=1/(Kk) until the normalized chain reaches K, then x=0. The sum of the two transition weights before absorption is at least
```
(1−1/(Kk))^k (1+1/K) ≥ (1−1/K)(1+1/K)=1−1/K².
```
After dividing by their sum, the success probability before absorption is exactly 1/(K+1), independent of k. Run m₀=4K(K+1) steps, then take coefficient zero thereafter. For n≥64, m₀≤n/2. Starting at k=1, the constant-probability chain reaches K by m₀ with probability at least 7/9: its unabsorbed binomial count has mean 4K, variance at most 4K, and Chebyshev bounds the probability of fewer than K−1 successes by at most 4/(9K)≤2/9.

The accumulated weight on those paths is at least their normalized probability times (1−1/K²)^m₀≥exp(−8), using log(1−z)≥−z/(1−z). At K the terminal value satisfies
```
W_{0,K} = K^K (1−K/n)^(n−K)/(K−1)!
        ≥ K^K exp(−K)/(K−1)! ≥ c sqrt(K),
```
where the first bound follows from log(1+y)≤y and the second is Stirling's estimate. Therefore V_{m,1}=W_{m,1}≥c′ sqrt(K) for all m≥m₀. At least n/2 terms in the k=0 sum have this size, proving Ω(n sqrt(K))=Ω(n^(5/4)).

## Controls

The one-variable update has optimal x=0 when B≤kA and x=(B−kA)/((k+1)B) otherwise for k>0, where A=V_{m−1,k}, B=V_{m−1,k+1}. Exact rational evaluations give V_{1,0}=2, V_{2,0}=177/64, and V_{3,0}=1144881053074/326371204125. A separate floating log recurrence through n=16,384 gives ratios V_{n,0}/n^(5/4) about .283, .283, .283, .284 at n=1,024, 4,096, 8,192, 16,384. These numerical fits suggest the lower exponent is natural but do not prove an upper. All limits and estimates establishing the lower bound are analytic.
