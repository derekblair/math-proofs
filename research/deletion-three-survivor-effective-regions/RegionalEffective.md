# Effective small-duty and quantitative count gap for finite three-survivor rows

This is a separate **regional** statement. It proves every nonconstant finite row for n≥36 and min(q,1−q)≤1/10 has strictly positive KKT residual against the dual defined by exact R_n and the true minimizing L_n. It also gives certified uniform reference bounds and count-curvature estimates, without claiming the full unrestricted residual. The derivative monotonicity of the reference curves is not used by this regional proof; the separate all-faces verifier uses it.

## 1. Uniform refs and basic decomposition

Let t=1/n and q=j/n, l=n−j. The count law is hypergeometric:
```
p_count = ((1−q)(1−q−t)(1−q−2t), 3q(1−q)(1−q−t),
           3q(1−q)(q−t), q(q−t)(q−2t))/((1−t)(1−2t)).
```
Write α=p_1, β=p_2, S=α+β. On every actual Hamming duty, B=H_count−R_n S≥0 by definition of R_n and the existence of a one-switch word whose output is determined by count. When both mixed types have positive mass, let m_1=P(010 | exactly one one), m_0=P(101 | exactly two ones). Let A be the chance that a uniform zero precedes a uniform one, and d=|1−2A|. Without replacement the endpoint imbalance of each normalized conditional law is exactly d: for a one with z preceding zeros, the difference of left and right positional probabilities is [choose(z,2)−choose(l−z,2)]/choose(l,2)=2z/l−1, then average over the selected one; swap colors for the other. Thus J(m,d)=H((1−m+d)/2,m,(1−m−d)/2)−L_n m and
```
Φ=H−R_n S−L_n M = B+α J(m_1,d)+β J(m_0,d).
```
At a zero-weight conditional type omit its term. The required dual inequality is Φ≥0.

For every n≥36, R_n lies between 2 ln2 and (5/2)ln2, and L_n≤(9/2)ln2. For the latter use the two-switch test witness with center nearest n/3 and balanced tails, irrespective of whether it is minimizing. The six combinations of n parity and residue mod3 make R(t),L_test(t) analytic over 0≤t≤1/36. For the small-duty proof below only their directly certified value bounds are needed, evaluated from [EventualTemplate.md](../deletion-three-survivor-eventual-template/EventualTemplate.md)’s exact block counts. In particular the exact R_n is one of the two R(t) curves and true L_n≤ its corresponding L_test(t). This regional verifier uses interval value bounds directly.

A lower bound used in the comparison patches is also direct: **L_n>2 ln 2**. By the balanced-outer-tails reduction in [the finite theorem](../deletion-three-survivor-finite/PROOF.md), it suffices to check balanced tails at each centre. In bits, the exact short-row quotient is
```
B/(α m) + H_pos/m + (β/α) h₂(u)/m,
```
where u=k/l is the outer split, m=2k(l−k)/(l(l−1)), and H_pos is the conditional entropy for one sampled one. The first term is nonnegative. If l≥8, balanced tails give m∈[1/2,4/7] and endpoint imbalance at most 1/8. Thus H_pos≥4m(1−m)+(1−m)−d²/(1−m)≥9/7−7/192>8/7≥2m. For 2≤l≤7 we have j≥29, β/α=(j−1)/(l−1)≥28/6, and h₂(u)/m≥2(l−1)/l≥1 from h₂(u)≥4u(1−u). The third term alone then exceeds two bits. The entropy bound used here follows by conditioning on the central outcome and applying h₂(x)≥4x(1−x) to both binary entropies.

## 2. Safe regions with no moment relaxation

Small duty: by complement take q≤1/10, so l≥32. A conditional single-one law is a mixture of the laws for an integer number z of preceding zeros. For a constant z-component its entropy/middle ratio is exactly the coalesced two-retention ratio at length l, minimized at balanced z; at m=0 the inequality H≥2.8m bits is trivial. The balanced conditional m lies in [1/2,16/31] with d≤1/32, and the standard inequality h₂(u)≥4u(1−u) gives
```
H >= 4m(1−m)+(1−m)−d²/(1−m)
  >= 45/31−31/15360 > (14/5)(16/31).
```
By concavity of entropy, the same entropy bound (H≥(14/5)m_1) holds after mixing. Thus J_1≥−(22/25)ln2, using L_n≤4.5 bits and m_1≤16/31. For the other mixed type, J_0≥−L_n m_0 and
```
β m_0/S ≤ q/[2(1−2t)]
```
from the maximum hypergeometric central probability j/[2(j−1)]; when j=1 the β contribution is zero. Writing r=β/S=(q−t)/(1−2t), count entropy H_count≥h(S)+S h(r) by the chain rule (h is binary entropy in nats). Therefore
```
Φ/S ≥ h(S)/S+h(r)−R_n−(22/25)(1−r)ln2−(9/2)ln2 * q/[2(1−2t)].
```
On q≤1/20 drop h(r), use 1−r≤1, R_n≤(5/2)ln2, S≤3/20, h(S)/S decreasing, and q/[2(1−2t)]≤9/340. The remaining positive constant is checked by an exact log interval. On [1/20,1/10] the verifier checks positivity on the entire (q,t) rectangle with a 175-leaf outward interval certificate using the exact balanced R curves. This also proves strict positivity for every nonconstant row in the small-duty range.

For q>.1, actual j,l≥2. A second safe region is m_1,m_0<1/32: H(position)≥h(m), and h(m)/m ≥ −ln m+(1−m) > (9/2)ln2 for 0<m≤1/16. Thus both J nonnegative. The third safe region (and its swapped version) is
```
d<2/5,  m_1>1/4,  m_0<1/20.
```
One has L_n>ln2 (by the bound above), so J(m,d) strictly decreases for m≥1/4 by J_m=ln(sqrt((1−m)^2−d²)/(2m))−L_n. For m≤1/20,d≤2/5, integrating this derivative from m=0 gives
```
[J(m,d)−J(0,d)]/m ≥ ln(10)+1+0.5 ln(297/400)−(9/2)ln2 > 0.
```
The bound holds because the sqrt expression decreases with m,d and the average of −ln(2m) from zero to m is −ln(2m)+1. The last sign is equivalent to e²>2048/297, certified by partial sum e²>7. At m=0 use continuity.

Given the mean of the integer levels z_i (# zeros preceding each of the j ones), let k be its floor and s its fractional part. Since (z_i−k)(z_i−k−1)≥0, the mixture of the two actual constant-level words z_i=k or k+1 with weights 1−s,s has the same mean A, smaller or equal second moment, thus larger or equal m_1, and m_0=0. In the safe region this mixture has no larger residual by the two J comparisons just proved (the endpoint imbalance d is fixed). Its own residual is nonnegative by concavity of entropy and the definitions of R_n and L_n: each constant-level word is short, including one-switch degeneracies. For swapped orientation exchange the colors. It is crucial that this argument applies to actual finite integer-profile rows; fake fractional tails generally violate the tight finite reference.


## Quantitative count gap and replay

With δ=1/2−q, the script certifies R_qq≥11/2+70δ² (nats) for the generalized count-ratio function on q∈[.1,.5] and t∈[0,1/36]. Integrating twice from the symmetric midpoint and using the balanced finite offset δ_bal≤t/2 gives the analytic lower bound
```
H_count−R_n S ≥ S[(11/4)(δ²−t²/4)+(35/6)(δ⁴−t⁴/16)]
```
at every actual finite duty q in this interval. The certified strict derivative guards are obtained by subtracting the stated lower bound times S³ from the exact numerator of R_qq. See [MonotoneEffective.md](../deletion-three-survivor-effective-monotone/MonotoneEffective.md) for the exact fixed-point and log enclosures. The log lower bound for h₂(u)≥4u(1−u) and the old adjacent-integer patch are analytical portions; the regional claim uses only the first safe case.

Run `node regional-effective.js`. Coverage: reference values 181 leaves /356 nodes, max depth 6, including exact 2≤R_n≤2.5 and test L≤4.5 bits; small-duty interval 175 leaves /349 nodes, max depth11; strong curvature 29,441 nodes, max depth16 and smallest scaled lower margin 1631915937. No unverified face coverage is included.
