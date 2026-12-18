# All syndromes of a threshold conjunction in batched meet-in-the-middle time

Given a fixed number d of rational affine threshold inequalities on n Boolean bits, and an explicit rank-r binary linear map A on the bits, compute for **every** syndrome y the number of accepting x such that Ax=y. There is a deterministic exact algorithm with time
```text
2^{ceil(n/2)+r/2} · poly(n,I)
```
for fixed d, including writing all 2^r output counts. This improves the direct half-exponential calculation repeated 2^r times. The method applies to all cosets, not just the zero syndrome.

## Exact range join with XOR tags

Split x into halves and label each half assignment by its partial real scores in d dimensions and its partial binary syndrome. Pair feasibility is orthogonal dominance between the right scores and the required shift of the left scores. Let N=2^{ceil(n/2)} and Q=2^r.

Build a standard nested orthogonal range tree on the right list. Each left orthant is the disjoint union of O(log^d N) canonical subsets. Group all left queries that use the same canonical subset into one biclique. Each left assignment contributes to O(log^d N) left lists. Each right assignment appears in O(log^d N) canonical right lists across the nested trees, by the usual tree path counting at each fixed dimension. The resulting bicliques are disjoint as sets of left/right pairs. Weak inequality and tied values stay exact under the range comparisons.

On a biclique with p left and q right assignments, histogram the XOR of their syndrome labels. Choose the faster of:
1. Enumerating its pq pairs.
2. Forming the two length-Q count vectors and taking their exact XOR convolution via Walsh transforms, at cost O(p+q+Q·max(1,r)).

The additional pair cost at this biclique is bounded by
```text
min(pq,Q·max(1,r)) ≤ sqrt(pq·Q·max(1,r))
                    ≤ (p+q)·sqrt(Q·max(1,r))/2.
```
Summing canonical list membership proves the time bound. Each transform entry and count has polynomial bit length; division by Q in the inverse transform is exact. The final output has Q entries, at most N√Q because r≤n. This is a pair-syndrome count, not distinct-color range reporting. For one requested syndrome y only, group right data by its syndrome and query just the matching group y⊕(left syndrome), which takes 2^{ceil(n/2)}·poly(n,I).

## Arbitrary affine parity slices for the Poisson–Stein certificate

This batching can be used directly with [the Gaussian certificate](STEIN-POISSON-CERTIFIED-CAPP.md), even though imposing arbitrary XOR constraints makes some naive coordinate substitutions nonlinear. Let K=ker A, choose a binary basis v_1,…,v_(n−r) of K, and on each coset use flips x↦x+v_i. These are commuting involutions preserving the coset's uniform measure, and the product Laplacian on that coset has the same integer spectrum as the full cube in dimension n−r. Every combined flip is still a fixed XOR in the original n coordinates, so it sends an LTF to an LTF.

Make one common raw Poisson operator J from the pseudorandom shifts in the kernel directions. For coset y with mean μ_y and variance σ_y²>0, the normalized potential is (J S−c_J μ_y)/σ_y; the constant term vanishes in each derivative. All raw derivative factors, and every needed product of at most four LTF indicators, can therefore be evaluated once across all y using the batched join. Conditional means, variances and the covariance and fourth-moment quantities then require only per-coset arithmetic. A constant coset is exact. Apply the same rigorous interval proof on each coset, and average their equally weighted intervals. With inverse-polynomial accuracy in the Poisson construction, this costs 2^{ceil(n/2)+r/2}·quasipoly(n)·poly(I), not an independent repeated exponential calculation per coset. A basis obtained from [heavy spectral recovery](SPECTRAL-FINGERPRINTS-AND-COUNTS.md) is one natural choice, but any prescribed parity projection is valid. The average interval need not be narrow.

Example: a score can contain a large parity-dependent discrete offset plus an independent high-effective-rank nearly normal component. Conditioning on the parity gives tight normal certificates for two separate modes even if a single normal approximation to the mixture is poor. This is a verifiable decomposition, not a theorem that arbitrary threshold circuits have a successful small parity projection.

Run `replay-batched-syndrome-dominance.cjs`: 160 exact dominance joins of dimensions one through four, 2,622 canonical bicliques, 719 actual Walsh convolutions, 1,984 full syndrome counts and 5,305 accepted pairs with exact ties. This independently tests the finite count, not the externally cited PRG or the entire conditional Stein algorithm. No priority or Lean certification claim.
