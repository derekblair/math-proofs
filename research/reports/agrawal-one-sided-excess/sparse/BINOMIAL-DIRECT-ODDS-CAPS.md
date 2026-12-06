# Direct finite-binomial odds clipping

**Status:** Written derivation and exact rational rate-budget check, not a Lean verification of this derivation. This argument does not use the binomial-to-Poisson limit. At the existing 17 rate nodes it replaces the high-intensity part of the finite binomial census once formalized. It is not a proof of the unrestricted conjecture.

Fix an integer n > 0 and 0 < p ≤ 1/2. Write q = np and residual rate a = 1 − x > 0. Let
```
z(t) = p exp(t)/(1-p+p exp(t)),
X(t) = n z(t),
V(t) = n z(t)(1-z(t)),
D(t) = n[t z(t) - log(1-p+p exp(t))].
```
For real fitted counts X in (0,n), the log-odds offset t is defined by z = X/n. Then D is the count binomial deviance, X' = V, D' = tV, and V' = (1−2z)V, directly by differentiation. The fitted probability mass of an interior integer k, evaluated at k/n, is at most (2πV(k))^(-1/2), using the previously checked interior Stirling bound. The looser factor exp(1/(12n)) on this envelope also suffices, using [Robbins' bounds](https://heuklyd.github.io/papers/pdf/Robbins-1955.pdf); the scalar replay below pays that factor.

## The clipped central sum

Clip at t = ± log 6, i.e. at counts
```
L = q/(6-5p),   U = 6q/(1+5p).
```
For s ≥ 0, put D±(s) = D(±s), V±(s) = V(±s), and E(s) = exp(s)−1−s. The derivative of V± E−D± is (V±' + V±)E ≥ 0, and it starts at zero. Hence D ≤ V E(|t|). On 0 < s ≤ log 6, 2E(s)/s² ≤ 9/4 by the [exponential ratio inequality](PoissonDensity.lean). Changing from X to u = sqrt(2 D) on each signed half bounds the transformed density relative to 1/sqrt(2π) by 3/2. The integral of the excess g(d) = exp(−ad)−exp(−d) across either clipped half is therefore at most 3C/4, where C = a^(-1/2)−1.

At L and U, V/q is respectively 6(1−p)/(6−5p)² and 6(1−p)/(1+5p)². Each is at least 1/6 on p ∈ (0,1/2]. V as a function of X is concave, so V ≥ q/6 throughout the clip. Consequently the saddle density W as a function of X is at most 1/sqrt(q), by π > 3. Extend W as a constant beyond each end of the clip. W decreases to its minimum and then increases. On either signed half, H = g(D) cut to the central interval is nonnegative and unimodal. Its maximum is at most G(a) = (1−a) min(1/(1+a+a²/2), 10/(27a)), as in the Poisson proof.

For ordered real x ≤ y, the increase of W H is bounded by sup W times the positive part of H(y)−H(x), plus sup H times the positive part of W(y)−W(x). Summing these estimates over an ordered partition bounds positive variation by two times sup W sup H: H has one increasing part; W has one increasing part as well. On each [k−1,k], the sampled value f(k) is at most its interval integral plus that interval's positive variation. Summing gives a discrete correction of at most 2G/sqrt(q). A factor exp(1/(12n)), if using the looser saddle estimate, multiplies both central terms. The clip is strictly interior; the k=0 and k=n atoms below or above it are handled by the tail estimate, not Stirling.

## Tail and exact budget

For all real t, V(t)/q ≥ (1/2) exp(−|t|). Indeed V/q = (1−p)exp(t)/(1−p+p exp(t))², whose denominator is at most exp(2t) for t ≥ 0 and at most 1 for t ≤ 0. Integrating D±' = s V± on [0,log 6] gives deviance at either clip point at least
```
(q/2)[1−(1+log 6)/6] ≥ (4/15)q.
```
Deviance increases farther out on either side. The existing signed Chernoff tail and summation by parts bound the tilted tail, and thus the excess tail, by exp(−(4/15) a q)/a. This holds with either side selected, including endpoint atoms.

If q ≥ S², then n ≥ 2q so exp(1/(12n)) ≤ 24S²/(24S²−1). The total signed excess is bounded by
```
[24S²/(24S²−1)] (3C/4 + 2G/S) + exp(−(4/15) a S²)/a.
```
Run `python3 binomial-direct-odds-caps.py poisson-reduced-rates.tsv`. At all 17 rates this is below even the reduced Poisson allowances using a rational square-root bracket and the degree-20 positive Taylor sum for the exponential. The largest required q threshold is 2,916 and every checked margin exceeds 0.00005. Some rates require much less. These are exact rational checks on the displayed formula, not a replay of its binomial proof. The lower-intensity branch and full formalization are still open in this draft.
