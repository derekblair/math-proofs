# Two-sided binomial KL derivative bound through finite sample sizes

Let D=n KL(X/n || p) for X~Bin(n,p), M(s)=E exp(sD), and C(n,p,a)=2a^(3/2) M'(1−a) for 0<a≤1. Define F(z)=z exp(−z). For k=0,…,n write D_k=n KL(k/n || p) and m_k=binom(n,k)(k/n)^k (1−k/n)^(n−k), including the usual 0^0 endpoint convention. Then

    C(n,p,a)=2 sqrt(a) ∑_k m_k F(a D_k).

**Finite-order result:** for every integer 1 ≤ n ≤ 512 and every p and a in the stated domains, C(n,p,a) ≤ 2 log 2. The proof is analytic reduction plus a directed exact interval replay, not Lean verification. The bound concerns the sum of both signed derivatives at the same parameters; it improves their separate bound of 4/e. Equality occurs at (n,p,a)=(1,1/2,1) and (2,1/2,1). The proposed universal bound is still open.

## Analytic cases and tails

Reflect p to [0,1/2]. A degenerate p=0 has C=0.

At n=1, write f_b(x)=x^b log(1/x). The normalized derivative is 2a^(3/2)[f_a(p)+f_a(1−p)]. For a≥1/2, f_a is concave on (0,1) because its second derivative is −x^(a−2)[a(a−1)log x+2a−1]. The maximum at fixed a is therefore at p=1/2 and equals 4a^(3/2)2^(−a)log 2, increasing through a=1. For a<1/2, F(z)≤1/e gives C≤4 sqrt(a)/e<2 log 2.

At n=2, use an analytic corner p∈[7/16,1/2] and a∈[7/8,1]. Put b=2a and δ=1/2−p. The endpoint contribution is 4a^(3/2)[f_b(p)+f_b(1−p)]. Throughout x∈[7/16,9/16] and b∈[7/4,2], we have f_b''(x)≤−13/10. In fact log x>−17/20 by the degree-three exponential lower sum, x^(b−2)≥1, and the concave quadratic −(17/20)b(b−1)+2b−1 is at least 13/10 at both ends. Thus the endpoint sum loses at least (26/5)a^(3/2)δ² relative to p=1/2. The middle count has m_1=1/2 and D_1=−log(1−4δ²)≤(256/63)δ². Its scaled contribution is at most a^(3/2)D_1, so the lost endpoint mass dominates. At p=1/2 the normalized derivative is 8a^(3/2)2^(−2a)log 2. It increases through a=1 because 2log 2<3/2, giving 2 log 2. The replay closes the complement of this corner.

For 2≤n≤1023 and p≤2^(−60), q=np<exp(−34). The published-to-repo inward tiny-q argument gives at most 2/e. The outward sign only has count zero and contributes at most 4q since D_0≤2q. Their sum is below 1.386. The same proof covers every n whenever q≤exp(−34). For an≤1/16, use the fitted-mass sum S≤2+2sqrt(2n/π) and F≤1/e. Then sqrt(a)S<1, so this tail also obeys the strict bound. [Prior compactification](https://github.com/derekblair/math-proofs/blob/64af3491f3ead6f354752da01836d180072a6b3c/research/reports/agrawal-one-sided-excess/sparse/DERIVATIVE-FINITE-ORDER-REDUCTION.md)

## Exact joint replay

The companion JS script bounds both signs jointly by enclosing D_k on each p interval. The upper score is the larger of the endpoint upper scores by convexity. The lower score uses the closer-in-probability endpoint on the side of k/n, or zero if k/n lies inside the interval. Multiplying the tilt interval and using the single peak of F encloses each summand. The coarse mesh and every subdivision are exact dyadics. The threshold is the integer test 1000 times the stored upper numerator < 1386 times the scale. The positive atanh series gives log 2>0.693 already after four terms.

Logarithms use the same 16-term directed atanh enclosure as PR #218. The exponential grid uses the same directed recurrence. The scored endpoint products are <2^51 because D_k<60n and n≤1023. The mass and F products are at most 2^36. The final sum times the outside factor is below 2^48. All divisions used in the rounded Number computations are by powers of two, so those computations are exact. A lower score of at least 32 uses the directed F bound at 32 by monotonicity. The four boxes handed to the n=2 analytic corner require no numerical estimate.

Run `node replay.js 2 512`, or use the [16 separate range invocations](replay-ranges.jsonl). A fresh independent V8 replay of the unchanged script from n=2 through 512 accepted exactly 4,027,696 leaves plus four analytic corner exclusions. A separate reviewer checked the bounds and exact rounding and replayed n=2 through 16. Native Node CLI execution and Lean kernel replay were not verified. [Replay source](replay.js) [One-sided proof and original arithmetic](https://github.com/derekblair/math-proofs/blob/64af3491f3ead6f354752da01836d180072a6b3c/research/reports/agrawal-one-sided-excess/sparse/DERIVATIVE-SHARP-FULL.md)

## Candidate all-order regions (not needed for the finite result)

The following estimates were not part of the independent finite audit. For q≥12,000 and a≥1/169, reuse the clipped-logit proof. Each side’s integral is <0.6 and its lattice error <0.02. The signed Chernoff tail contributes at most 2(1+z)exp(−z)/sqrt(a) with z≥[q/(2·169)](1−2/e)>9. Thus it is <260/(2.7)^9<0.035, and the two-sided cap here is <1.31. The scalar comparisons follow with e>2.718 and π>3. For n≥256 and an≤9/8, use the all-support mass estimate S above. Then 2sqrt(a)S/e ≤ (2/e)(1/8+8/5)(17/16)<1.35. [Clipped-logit proof](https://github.com/derekblair/math-proofs/blob/64af3491f3ead6f354752da01836d180072a6b3c/research/reports/agrawal-one-sided-excess/sparse/DERIVATIVE-HIGH-INTENSITY.md)

The remaining large-n central regime needs joint rather than separate outward and inward maxima at the same (p,σ=an). A candidate envelope is the joint angular integral plus directed lattice errors and both endpoint atoms, using the original proof’s separate signed estimates where they already give strict joint margin. There is no unbounded coverage or priority claim.
