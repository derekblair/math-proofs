# A 1.7 billion ground-point cutoff at height six

A smallest counterexample to the empty-set-free height-at-most-six strict-majority Frankl statement must have fewer than **1,700,000,000 ground labels**. This improves the preceding 3×10^15 finite cutoff. The remaining finite range is unresolved. The new step uses the rank-three block incidence inequality twice, first to bound the number of blocks as a fraction of n and then to bound it absolutely. [Frankl draft #147 and the earlier cutoff](https://github.com/derekblair/math-proofs/pull/147)

## A stronger rank-two line bound

Use the previous proof's minimum normalization and size interval 2n−1≤t≤20n, where G is the intersection-closed complement family with 2t members. Put n₀=1,700,000,000 and suppose n≥n₀. Write g(S) for the number of members containing S. Let H be a rank-two line of size k and suppose
```
k > (47/10)√n + 10,500.
```
Such a line has closed constituent singletons. Its proper traces contain at most one point. Counting incidences with H gives kt≤kh+(2t−h), so h≥(k−2)t/(k−1) and |R|=2t−h≤(1+1/(k−1))t, where R consists of members not containing H. The transferred-witness and pair-avoidance bound from the finite reduction therefore gives every exterior y at least
```
g(H+y) ≥ n−(n+|R|)/k > n−22n/k = s.
```
We have k>200,000 and k²>22n, hence s>.9998n and s>n−k. The second inequality means every H+y has rank-three closure, by the rank-four container cap. These closures partition the exterior into b≤n−k blocks on which the h H-containers form a rank-at-most-three intersection-closed family D with all singleton blocks. The minimum frequency of its blocks is at least s and h≤40n.

For a rank-two line L in D, its container count is at most b and every proper trace has size at most one, so |L|(s−b)≤h. This also bounds intersections of any two distinct D-members by h/(s−b), since their common rank is at most two and h/(s−b)≥1. Counting block and unordered member-pair incidences gives
```
b ≤ h³/[s(s−1)(s−b)].
```
The singleton upper-fiber bound gives s≤(b²−b+2)/2≤b²/2, where b≥2 is automatic from s>1. In particular b≥100.

Each block occurs in at least h−t members of D, since its full G frequency is at least t. Each distinct pair has at most b joint containers in D. Applying the first two inclusion-exclusion terms to any q distinct blocks gives
```
h ≤ q t/(q−1) + q b/2.
```
For q=7 this gives h<27n. Also s(s−1)>.999n². Put r=(47/10)√n>193,000. Since r²>22n and x−r²/x is increasing for x>0,
```
s−b ≥ k−22n/k > 21,000−10,500²/(r+10,500) > 20,400.
```
The first use of the incidence inequality gives b<.97n. This forces s−b>.0298n, so the second use gives b<700,000. Now take q=100 to obtain h<20.23n. The improved b implies s−b>.999n. A final application gives b<8,400, contrary to b²≥2s at n≥n₀. Hence every rank-two line has size at most K=(47/10)√n+10,500. In particular K<.000121n because √n≥√n₀>41,230.

## Large planes exhaust the remaining case

Use the geometric proof of the previous finite cutoff with threshold T=.0192n and occurrence error δ=.00635. The relevant constants and their consequences are as follows.

- The proper trace of any rank-three plane has size at most K. Each of the m planes of size at least T therefore has at least (1−δ)t containers, since K/(T−K)<δ. Two distinct rank-three planes meet in at most K points.
- There are at most 65 such planes, since 66 would have union at least 66T−binom(66,2)K>n.
- Their union has exterior e≤.23052n. Indeed, a rank-at-most-three member meets that exterior in at most T points. As in the previous proof, the rank-four propagation multiplier is at most three from g(X)≤n−3<t/2. At rank five it is (2t−1)/(t−1)<2.001 by maximality. Half frequency then gives e≤2·3·2.001T<.23052n. In particular m≥1.
- For 3≤m≤65, Cauchy–Schwarz on plane incidences gives the following lower bound on the joint-container sum divided by n, using t/n≥2−10^−6.
```
(2−10^−6)[m²(1−δ)²/4−m(1−δ)/2].
```
- The rank-four joint capacities give an upper bound on the same normalized sum of
```
binom(m,2)(1+.000121001) − (m−1)max(.76948,.0192m).
```
Here the total plane size is at least both n−e and mT. The exact rational lower bound is larger for each of the 63 possible m, so m≤2.
- If m=1, the lone plane P has size at least .76948n. Choose an exterior point and its transferred witness z. Summing the pair-avoidance count over P gives g(P+z)≥n−(2n+40nK)/|P|>.99n, while the rank-four cap is at most n−|P|≤.23052n.
- If m=2, any point outside both planes has at most n+2e+2δt+1<2n−1 containers from the two individual plane classes and the class containing neither, as in the previous proof. Hence the two planes cover U. The cover-product injection would give at most 2t for the product of the two occurrence counts, while that product is at least (1−δ)²t²>2t.

This exhausts the cases. The [exact-margin replay](frankl-height-six-finite-billion-replay.js) checks the substitutions and all 63 plane counts with integers. The [Lean companion](frankl-height-six-finite-billion-audit.lean) checks the symbolic three-step frequency/block contradiction, underlying constants and all 63 rank-three joint-capacity inequalities, plus the terminal quantitative comparisons. All printed Lean theorems use only the standard axioms. The point-closure, block projection and plane arguments inherit their stated scope from the previous reduction; the entire theorem is a written proof, not end-to-end Lean. The refinements were independently audited. Direct live Google access remained unavailable; no priority claim is made. [Current Frankl draft](https://github.com/derekblair/math-proofs/pull/147) [Tian's minimum-family bound](https://arxiv.org/html/2608.25147v1#S2)
