# Outward-tail derivative bound without a lower bound on the tilt parameter

**Status:** written proof and eight exact rational checks, not yet Lean-verified. The stronger derivative conjecture remains open. See [high-intensity comparison](DERIVATIVE-HIGH-INTENSITY.md) for notation and the clipped logit proof.

Let X~Bin(n,p), 1/2≤p<1, q=n(1−p), D=n KL(X/n || p), and M the upper-side moment generating function as in the preceding proof. Put τ=a q, with 0<a≤1. Then the bound 2a^(3/2) M'(1−a) ≤ 2/e holds throughout either of these two regions:

* q≥16 and τ≤1/2;
* q≥512 and τ≥60, in fact with strict cap 0.725.

By reflection this also covers the lower side for 0<p≤1/2. The restriction is on the side pointing towards the nearer support endpoint. In particular the second region includes arbitrarily small a, unlike the previous high-intensity proposition.

Let k=n−X. The self-mode mass at k=0 is 1. At each 1≤k≤q it is at most 1/sqrt(π k), using the Stirling estimate and k(1−k/n)≥k/2. Consequently the sum S of all self-mode masses on the outward side is at most 1+2sqrt(q)/sqrt(π), by comparing the decreasing function x^(-1/2) with its integrals on [k−1,k]. The normalization changing the derivative contribution of each k is exactly 2sqrt(a) times its self-mode mass times (aD) exp(−aD).

For τ≤1/2, bound (aD) exp(−aD) by 1/e on the whole side. Then sqrt(a) S ≤ sqrt(τ)(1/sqrt(q)+2/sqrt(π)) < 1, by q≥16 and (1/4+29/25)^2<2 with π>3. This proves the first range.

For τ≥60, clip at logit displacement 1 as before. The continuous part is <0.6. Use the actual coefficient 2 for the positive-variation lattice comparison; thus its scaled error is at most 4sqrt(a)/sqrt(π e q) <0.062. On the far side D≥L and aL≥(1−2/e)τ/2 >(13/100)τ. Because y exp(−y) decreases for y≥1, the far contribution is bounded by

    2 sqrt(τ) (1/sqrt(q)+2/sqrt(π)) ((13/100)τ) exp(−(13/100)τ).

The factor τ^(3/2) exp(−(13/100)τ) is decreasing for τ≥60 by differentiating. Evaluate at 60, bound sqrt(60)<8 and 1/sqrt(q)<1/22, and use exp(39/5)>2435. The result is <0.063. Adding the three bounds gives 0.725<2/e.

Exact scalar checks, using the same rational bounds on e as in the preceding note:

```python
from fractions import Fraction as Q
from math import factorial
elo,ehi=Q(2718,1000),Q(272,100)
assert Q(29,25)**2>Q(4,3)
assert (Q(1,4)+Q(29,25))**2<2
assert (1-2/elo)/2>Q(13,100)
assert 512>22**2 and 60<8**2
z=Q(39,5)
assert sum(z**j/factorial(j) for j in range(25))>2435
assert 16*(Q(1,22)+Q(29,25))*z/2435<Q(63,1000)
assert 16/(3*elo*512)<Q(62,1000)**2
assert Q(3,5)+Q(63,1000)+Q(62,1000)<2/ehi
```

The remaining near-endpoint scaling window at large q is compact in τ (1/2≤τ≤60), but generally still not covered at a<1/169. A path forward is a uniform scaled integral comparison on that window plus quantitative control of its lattice error. This argument does not treat the inward-sign tail.
