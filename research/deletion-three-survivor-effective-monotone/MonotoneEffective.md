# Effective finite three-survivor subproblem: the balanced one-switch dual reference is exact for every n

The finite three-survivor auxiliary channel samples three distinct positions uniformly. For binary words with one switch, R_n denotes the minimum of H/S, where H is entropy of the row and S its total nonconstant mass. This note closes the one-switch part of the finite short-prior optimization for **all n≥36**, covering the previous gap, and hence proves R_n is attained by the balanced switch for every n≥3 using the separate exact finite harness through n=35. It does not prove the two-switch or full unrestricted residual inequalities in the missing n range. It is a written analytic reduction plus exact interval certificate, not Lean.

Put t=1/n and q=j/n the Hamming duty. Writing D=(1−t)(1−2t) and l=1−q, the four nonzero row entries (p_k for sampled count k) have algebraic extension
```
(p_0,p_1,p_2,p_3)
=(l(l−t)(l−2t), 3ql(l−t), 3lq(q−t), q(q−t)(q−2t))/D.
```
They sum to 1. A one-switch word's output is determined by the sampled count, so H is exactly the entropy of this distribution. For t≤1/36 and q∈[1/10,1/2] every p_k is positive. Here S=p_1+p_2=3q(1−q)/(1−t)>0. Work in nats for derivatives (positive scale factor does not change their signs) and put R=H/S. Symmetry q↔1−q gives R_q=0 at q=1/2. If R_q<0 at q∈[1/10,9/20] and R_qq>0 on [9/20,1/2], then R decreases strictly over the entire left interval and its reflection increases, so the nearest integer j to n/2 wins among duties in the central interval.

## Exact derivative sign certificate

`node monotone-effective.js` proves both signs uniformly over the real (t,q) rectangles, including t=0. At each dyadic box, all interval endpoints are scaled integers at F=2^48. Addition and subtraction are exact; multiplication/division of bounded intervals use min and max among the endpoint pairs, rounded outward using integer floor and ceil, including negative values. Probability jets (p,p_q,p_qq) are propagated by Leibniz. The logarithm at a positive scaled endpoint is normalized to [1,2) by a power of two; on [1,2], 16 positive terms of ln x=2Σ ((x−1)/(x+1))^(2k+1)/(2k+1) are floored. The t Taylor argument error is ≤1; its square error ≤2, and scaled power error ≤4 inductively (≤4/9+2/3+1<4). Each scaled term errs ≤5 before the factor 2 and the remaining scaled geometric tail is <1 at F=2^48. Thus +200 encloses above, and opposite endpoints for negative multiples of ln2 preserve direction. Monotonicity of log gives bounds on each positive probability interval.

Since Σ p'_k=Σ p''_k=0 analytically, H' = −Σ p'_k ln p_k and H''=−Σ[p''_k ln p_k+(p'_k)^2/p_k] (prime denotes q derivative). The script proves that H'S−H S' is strictly negative and H'' S²−H S'' S−2H' S S'+2H(S')² strictly positive, respectively the numerators of R' and R'' with positive denominators. It splits any unresolved box into two closed children with shared dyadic midpoint until the exact sign passes; a resource cap turns unverified coverage into hard failure. Exact replay: first rectangle 212 leaves /423 nodes, max depth 10, minimum scaled signed margin 356846160554; second rectangle 32 leaves /63 nodes, max depth 5, minimum margin 61477010784461.

## Remaining extreme duties

For q≤1/10, S=3q(1−q)/(1−t)≤2/7 at t≤1/36. Entropy in bits satisfies H≥h₂(S), and h₂(s)/s is decreasing in s>0, so H/S≥h₂(2/7)/(2/7)>8/3. The final strict inequality is exactly 7^21>2^22 5^15 after clearing logarithms, also checked. At balanced finite counts j,l we have 4jl≥n(n−1), so S≥3/4, and H≤2 (four possible outputs), giving H/S≤8/3. Thus extreme duties cannot beat a balanced switch. Complementation handles q≥1/2. This is a complete all-n proof of the monotone subproblem.

## Why the next step must respect integrality

It is not sound to replace the finite rounded moment hull by its naive real continuation when seeking a *tight* finite two-switch reference. For n≡1,2 mod 3 and sufficiently large n, the established nearest-third center j leaves odd outer total l. The exact short-row Taylor comparison in [EventualTemplate.md](../deletion-three-survivor-eventual-template/EventualTemplate.md) tracks b_*=(243/8)ln3−36ln2−45/8>0 as the coefficient of n^−2 from the half-integer tail discrepancy. At fixed q=j/n, an analytically continued row with equal **real** tails l/2 lowers L by b_* n^−2+O(n^−3), so has strictly negative residual against the actual tight finite dual, even though its generalized row entries are positive near the large-n limit and satisfy smooth finite moment inequalities. Any tight argument must retain integer constraints or certify a local patch reducing to mixtures of adjacent integer tails.
