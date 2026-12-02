# The sharp order of random-budget KL moments

Written proof, not Lean-certified. For the realized-budget statistic D=n KL(K/n||A/n) of n adapted Bernoulli trials as in [the preceding report](RANDOM-BUDGET-HORIZON-EXPONENT.md), let G_n(s)=sup E exp(sD). For fixed 0<s<1,
```
G_n(s) = Θ_s( (log n)^s (log log n)^(s/2) ).
```
This is order up to a constant depending on s, not the limiting constant. No priority claim.

## Upper: quadratic tilt loss where the grid is longest

Retain the earlier crossing tilt construction. At count k∈{1,…,n−1} and threshold x≥1 in the upper tail, use the unique budget a_k<k with D(k,a_k)=x and write F(λ)=λk−n log(1+(a_k/n)(exp(λ)−1)). Its maximizing tilt λ* lies in [x/n,x+1+log n], F(λ*)=x, and F′(λ*)=0. Write V=−F″=n r(λ)(1−r(λ)), where r(λ) is a_k/n tilted in log-odds by λ. Then |(log V)′|≤1. In the range λ*≤1,
```
x = ∫₀^λ* t V(t) dt,
x−F(λ) = ∫_λ^λ* (t−λ) V(t) dt ≤ e x (1−λ/λ*)².
```
The identities use F(0)=0 and F′(λ*)=0; on [0,λ*] the maximum and minimum of V differ by at most e. Use the multiplicative grid starting at x/n with ratio 1+1/sqrt(3x) up to 1 (empty if x/n>1). Rounding λ* down incurs loss at most 1. The grid has at most O(1+sqrt(x) log n) points.

For λ*>1 use another grid starting at 1 with ratio 1+1/x up to x+1+log n. The preceding concavity argument gives loss at most 1 and the count is O(1+x log(x+1+log n)). At either grid point F only improves if the realized budget is smaller than a_k. Reflect for lower tails and use the two earlier endpoint events. The exponential martingale and union bound yield, for x≥1,
```
P(D≥x) ≤ C (1+sqrt(x) log n + x log(x+1+log n)) exp(−x).
```
The displayed constant absorbs e and reflection. A floating diagnostic at 8,128 instances (4,604 low-tilt and 3,524 high-tilt) found worst loss .321 against the proved 1; it is not part of the argument.

To integrate put L=log(en), U=log(eL), x_0=log L+(1/2)log U. For sufficiently large n, x_0≥1 and exp(x_0)=L sqrt(U). For t≥0 the bracket at x=x_0+t, divided by L sqrt(U), is O((1+t)^2), uniformly in n: x_0≤(3/2)U, log(x+1+log n)≤O(U+t), and U^(3/2)/L is bounded. Integrate the trivial bound 1 before x_0 and C(1+t)^2 exp(−t) thereafter against s exp(sx). This gives G_n(s)=O_s((L sqrt U)^s).

## Lower: Poisson blocks and the Darling–Erdős maximum

At horizon n set m=ceil(n^(2/3)) and N=floor(n/m). Draw Bernoulli(1/m) while active and check for a stop only after complete blocks of m trials. The uncensored block counts can be coupled to N independent Poisson(1) counts with joint discrepancy O(n/m²)=o(1). Indeed couple each Bernoulli(1/m) to one Poisson(1/m): the indicator of a positive Poisson count differs by success probability at most 1/(2m²), and a count of two or more has probability at most 1/(2m²). Apply the union bound and add within each block.

For iid Poisson(1) counts Y_i, the centered increments Y_i−1 have mean 0, variance 1, and finite absolute third moment. [Darling and Erdős, Theorem 1](https://www.renyi.hu/~p_erdos/1956-01.pdf) makes the one-sided maximum of the normalized partial sums exceed
```
u_N = sqrt(2 log log N) + log log log N / (2 sqrt(2 log log N))
```
with probability bounded away from zero as N grows. Indices j below J=ceil((log N)^4) can be removed with an o(1) loss: the same theorem gives tightness of the recentered maximum at horizon J, whose centering is asymptotically much smaller than u_N. Therefore the Bernoulli block path has probability at least a positive constant of a crossing (S_{mj}−j)/sqrt(j)≥u_N for some J≤j≤N.

Stop drawing at the first such check and pad the rest of the deterministic horizon by zeros, including after the final block if no crossing occurred. At a crossing, A=j and K≥j+sqrt(j)u_N, so the previous Poisson-KL lower bound and monotonicity in K give
```
D ≥ (K−j)^2/(2K) ≥ u_N²/(2(1+u_N/sqrt(j))) = u_N²/2−o(1).
```
The error is uniform over j≥J since u_N³/sqrt(J)→0. Expanding u_N²/2 gives log log N+(1/2)log log log N+o(1). The two logs at N asymptotic to n^(1/3) differ from the corresponding logs at n by a bounded constant in the first term and o(1) in the second. The positive crossing probability yields the matching lower order.

The lower bound uses a different, positive rate 1/m for each n, which is permitted by the supremum. The extremal law of the normalized maximum is classical; this result is its application together with the two-grid upper bound to the realized-budget KL statistic. Do not claim novelty without independent literature and proof review.
