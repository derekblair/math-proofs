# Sample sizes one and two without a two-dimensional census

This written addendum removes the former 2,056-box sample-size-two middle sector of [SMALL-MEAN-SECTORS.md](SMALL-MEAN-SECTORS.md). Two fixed-point scalar signs are checked below, but the new analytic argument has not yet been verified in Lean. The previously verified small-mass theorem discharges the n=2, p≤1/4 range; the n=2 argument for p≥1/4 is independent of the signed-bound dependency. Take 0<p≤1/2 by reflection; p=0 or 1 is deterministic.

Use the scalar envelope
```
J(D)=max_{0≤a≤1} a^(3/2) D exp(−aD)
    = D exp(−D)                  if 0≤D≤3/2,
    = c / sqrt(D)                otherwise,
c=(3/(2e))^(3/2).
```
For D>0 differentiate in a; the maximum on the nonnegative line is at a=3/(2D), and the endpoint a=1 is the constrained maximum if that critical point is beyond 1.

## n=2

The two endpoint fitted weights are 1 and the middle fitted weight is 1/2. The rates are D_0=−2log(1−p), D_1=−log(4p(1−p)), D_2=−2log p. The half-normalized derivative is bounded by J(D_0)+J(D_1)/2+J(D_2). On p≥1/4, the first two rates are below 3/2 since 2log2<3/2 (e^(3/4)>2 by its first three series terms). Set p_0=e^(−3/4). We have 25/64<p_0<1/2: the upper bound e^(3/4)≤1+3/4+(3/4)^2/(2(1−1/4))=17/8 follows by the geometric bound for the Taylor tail from degree 2.

For p≥p_0 all rates are at most 3/2. Thus the half-normalized derivative is maximized at a=1 and at most log2. In detail, the mean KL is 2[H(p)−2p(1−p)log2] and increases up to p=1/2: log((1−p)/p)≥2(1−2p) from the atanh integral, and log2<1.

For 1/4≤p≤p_0 write q=1−p, T=1−2p and D=−2log p. The separate envelope sum is
```
G(p)=−2q²log q−2pq log(4pq)+c/sqrt(D).
G′(p)=2q(1+2log q)−2T(1+log(4pq))+c/(p D^(3/2)).
G″(p)=−2+4log(4p)−2T²/(pq)+c/(p²D^(3/2)) (3/D−1).
G‴(p)=4/p+8T/(pq)+2T³/(pq)^2
        +c(2D²−9D+15)/(p³D^(7/2)).
```
Every term of G‴ is nonnegative and its first term is positive. The quadratic is positive because its leading coefficient is positive and its discriminant is −39. Therefore G′ is convex and lies above its tangent at x=25/64. The fixed-point checks establish G′(x)>0.0024 and 0<G″(x)<0.004, so
```
G′(p) ≥ G′(x)+G″(x)(p−x) > 0.0024−0.004·(9/64)>0.
```
Consequently G(p)≤G(p_0), where the envelope agrees with the a=1 mean KL, which is at most log2. This closes the middle interval without a mesh. For p≤1/4 use the existing n≥2, np≤1/2 small-mass bound for the ordinary derivative; n=2 is within the verified signed range.

Exact scalar check at scale 10^24, with all products and divisions rounded outward and square roots by integer floor/strict ceiling:

| Scalar | Lower numerator | Upper numerator |
| --- | ---: | ---: |
| G′(25/64) | 2449229572230438027139 | 2449229572230438027291 |
| G″(25/64) | 3943979746944012428276 | 3943979746944012428613 |

To reproduce the brackets, use reciprocals/sign reversal and powers of two to put each positive log input in [1,2]. With u=(x−1)/(x+1) sum 2u^(2k+1)/(2k+1) for k=0,…,31 and enclose the omitted tail by 2u^65/(65(1−u²)). Bracket e by the positive series through degree 28 and add 2/29! to its upper bound. Form c by multiplying (3/(2e)) by its square root, then evaluate the displayed derivative expressions. The table records a directed integer evaluation, not the proposed final Lean proof.

## n=1 via the same envelope

The two fitted weights are both 1. If p≥e^(−3/2), both rates are at most 3/2 and the bounded half-normalized derivative is the binary entropy, at most log2. For p<e^(−3/2), the first rate −log p exceeds 3/2; its envelope c/sqrt(−log p) increases in p. For the other rate the envelope is −(1−p)log(1−p), increasing on p≤1/2 because its derivative is 1+log(1−p)>0. The total is bounded by its value at e^(−3/2), where the envelope equals entropy. This alternative proof uses no signed dependency and no finite census.
