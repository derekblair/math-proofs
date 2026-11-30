# Inward-tail derivative bound at the two extremes of sample-scaled tilt

**Status:** written proof and exact rational scalar checks, not Lean-verified. The full sharp derivative conjecture remains open.

Suppose X~Bin(n,p), 0<p≤1/2, and M is the upper-side signed KL moment. Let q=np and σ=an for 0<a≤1. For every q≥512, the sharp derivative inequality 2a^(3/2) M'(1−a) ≤ 2/e holds if σ≤1/4 or σ≥288. By reflection this also gives the corresponding lower-sign bound when p≥1/2. Unlike a fixed lower bound on a, this covers two ranges allowing arbitrarily small a.

Use the conventions of [the clipped logit proof](DERIVATIVE-HIGH-INTENSITY.md). Write S for the sum of all n+1 self-mode masses. Split the support at n/2: the k-th interior mass on the lower half is at most 1/sqrt(π k) from Stirling, and the upper half follows by reflection. The endpoints each have mass 1. A decreasing integral comparison gives S≤2+2sqrt(2n/π). Since n≥1024, we have

    sqrt(a) S ≤ sqrt(σ)(1/16+5/3)

using π>3. Each normalized derivative summand equals its self-mode mass times 2sqrt(a)F(aD), where F(z)=z exp(−z). Applying the global cap 1/e to every summand proves the small-σ range.

For the large-σ range, take the following cutoffs.
* If p≥1/4, clip at logit displacement 1. The integral is <0.6 and V≥q/(2e) inside the clip as before. The cutoff rate is aL≥(1−2/e)σ/8>(13/400)σ.
* If p≤1/4, clip at x=n/2. Up to that point V increases with logit displacement, so D(t)=∫₀ᵗ sV(s)ds ≤ V(t)t²/2. In the integral argument the density comparison factor is now 1, giving a scaled bound of 0.5. Again V≥q/(2e). Also aL=(σ/2)log(1/[4p(1−p)])≥(σ/2)log(4/3)≥σ/8>(13/400)σ, using log(1+x)≥x/(1+x).

In each clip the positive variation of the zero-extended product is at most 2 sup g sup h as in the prior proof, so the scaled lattice error is at most 4sqrt(a)/sqrt(π e q)<0.062. For points at or beyond the cutoff, use S and the monotonicity of F on [1,∞). Their scaled contribution is at most

    2 sqrt(σ)(1/16+5/3) ((13/400)σ) exp(−(13/400)σ).

This decreases for σ≥288 because σ^(3/2)exp(−(13/400)σ) does. At σ=288, its value is <0.051. Thus the scaled derivative is <0.713<2/e.

Exact scalar replay:

```python
from fractions import Fraction as Q
from math import factorial
elo,ehi=Q(2718,1000),Q(272,100)
assert Q(5,3)**2 > Q(8,3)
assert (Q(1,16)+Q(5,3))/2 < 1
assert (1-2/elo)/8 > Q(13,400)
assert 288 < 17**2
z=Q(234,25)
assert z==Q(13,400)*288
assert sum(z**j/factorial(j) for j in range(27))>11000
assert 34*(Q(1,16)+Q(5,3))*z/11000 < Q(51,1000)
assert Q(16,1)/(3*elo*512)<Q(62,1000)**2
assert Q(3,5)+Q(51,1000)+Q(62,1000)<2/ehi
```

The middle window is compact in σ∈[1/4,288], even as p→0. A future interval certificate can parameterize k/n=sin²θ to remove both square-root endpoint weights. The log singularity at p→0 needs an analytic cap before compact interval replay.

## Removing the p→0 singularity in the middle window

For every n≥1, the inward derivative is <0.645 if 0<p≤exp(−64) and 1/4≤σ≤288 (no lower bound on q in this claim). Write r=k/n and K=KL(r||p). For r≥sqrt(p),

    K ≥ r(log(r/p)−1) ≥ 31r.

The first inequality uses (1−r)log(1−r)≥−r and the nonnegative contribution of −(1−r)log(1−p). The second uses log(r/p)≥32. Split the signed sum into three parts.

1. Below sqrt(p), the sum of the self-mode masses is at most 2sqrt(n sqrt(p))/sqrt(π), by the previous lower-half bound and decreasing integral comparison. The zero endpoint is not on the inward sign. The scaled derivative is therefore bounded by 4sqrt(σ)p^(1/4)/(e sqrt(π)) < 0.001, using sqrt(σ)<17, e>2, and p^(1/4)≤exp(−16)<2^(-16).
2. For sqrt(p)≤r≤1/2 use F(z)≤(2/e)exp(−z/2), which is the maximum bound for z exp(−z/2). In the self-mode envelope, bound the sum of k^(-1/2) exp(−31σ k/(2n)) by its integral on [0,∞), since the function is decreasing. The integral is sqrt(2π n/(31σ)). The scaled derivative is consequently at most 4sqrt(2)/(e sqrt(31)) < 0.45, using sqrt(2)<3/2, e>8/3, and sqrt(31)>5.
3. For r>1/2, aD≥31σ/2. The sum of self-mode masses is at most 1+sqrt(2n/π), including the k=n endpoint. Monotonicity of F above 1 bounds the scaled derivative by 2sqrt(σ)(1/sqrt(n)+sqrt(2/π)) F(31σ/2). Since σ^(3/2)exp(−31σ/2) decreases for σ≥1/4, evaluate at σ=1/4, and use 1/sqrt(n)+sqrt(2/π)<2 and exp(31/8)>40. The result is < 31/160 = 0.19375.

The sum is <0.645. For the elementary exponential claim, the finite sum of (31/8)^j/j! for 0≤j≤8 is >40. In particular any remaining inward continuum certificate needs only p∈[exp(−64),1/2] (or log-scaled probability on the corresponding compact interval).
