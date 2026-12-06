# Sharpened finite cutoff at height six

A smallest counterexample to the empty-set-free height-at-most-six strict-majority Frankl statement would have fewer than **3×10^15 ground labels**. This sharpens the [first explicit finite reduction](frankl-height-six-finite-reduction.md). The remaining finite range is not enumerated and is far beyond naive enumeration. No conjecture resolution or priority claim is made.

Use the same minimum normalization and notation as that proof, with |G|=2t and 2n−1≤t≤20n. Suppose n≥3×10^15. The point-closure transfer, the all-singleton property on long rank-two lines, and the pair-frequency lower bound are unchanged.

## Sharpen the maximum line length to 6,000√n

Test a rank-two line H of size k>6,000√n. The original argument still gives every outside point at least s=n−41n/k occurrences with H. Each resulting H-plus-point closure is rank three, since k²>41n, and the exterior partitions into its rank-three blocks. The relative family of H-containers, of size h, is a rank-at-most-three family on b blocks with all singleton blocks.

The original coarse intersection estimate and pair incidence still give b≤41³n/k<12√n: proper traces on a rank-two block line are singleton or empty, the line occurrence cap is b, and s−b≥k−41n/k≥40k/41 as before. The coarse derivation only uses k²≥1681n and s−1>.989n, both valid here.

The sharper singleton fiber estimate is
```
s ≤ B(b−1) = (b²−b+2)/2 ≤ b²/2.
```
There are at least two blocks, since otherwise the singleton frequency would be one. Therefore b≥√(2s)>(7/5)√n, in particular b≥100. Select 100 blocks. Each occurs at least h−t times in the H-container class because it occurs at least t times in the full family and there are only 2t−h other members. Pair intersections of occurrence classes have size at most b. The two-term inclusion–exclusion lower bound gives
```
h ≥ 100(h−t)−binom(100,2)b,
h ≤ 100t/99+50b < 20.21n.
```
Here b<12√n and √n>50,000,000. For any rank-two block line L, the incidence over its blocks gives |L|(s−b)≤h. Thus any two distinct H-containers intersect on at most h/(s−b) blocks. The same pair-of-members incidence now yields
```
b·s(s−1) ≤ h(h−1)·h/(s−b).
```
We have s(s−1)>.999n² and s−b>.999k, using s=n−41n/k, k>6,000√n and b≤n−k. Hence b<8400n/k<(7/5)√n, contradiction. So every rank-two line has size at most K=6,000√n≤11n/100,000.

## Revised large-plane parameters

Set T=11n/600 and δ=1/165. Each rank-three plane of size at least T has at least (1−δ)t containers because its proper traces have size at most K and K/(T−K)<δ. Distinct rank-three planes meet in at most K labels. At most 69 planes can have size at least T: 70 such planes would have union size at least 70T−2415K>n.

Let m be their number and E the ground outside them, with e=|E|. Rank-at-most-three sets meet E in at most T labels. At rank four the marginal propagation multiplier is at most three as before. At rank five the occurrence count of a closed member is exactly one, since it is maximal, so the multiplier is (2t−1)/(t−1)<2.001 here. Therefore every member meets E in at most 3·2.001T points and e≤2·3·2.001T<.221n. In particular m≥1.

For m≥3, the same Cauchy–Schwarz calculation (monotone in the total plane incidence above t) lower-bounds the joint count after dividing by n by
```
(2−10^(−6))[m²(1−δ)²/4−m(1−δ)/2].
```
The size sum of the large planes is not merely at least n−e: it is also at least mT. This gives the upper bound, after division by n,
```
binom(m,2) (1+.0001101) − (m−1) max(.779,11m/600),
```
since K+1≤.0001101n under our threshold assumption. The lower bound exceeds the upper for every integer 3≤m≤69. This is checked directly in Lean by the 67 cases with exact rational arithmetic, and independently by the companion replay. Thus m≥3 is impossible.

For m=1, |P|≥.779n; the same transferred witness sitting outside P forces g(P+z)≥n−(2n+40nK)/|P|>.99n, versus the higher-rank cap n−|P|≤.221n. For m=2, any label outside both would have frequency at most n+2e+2δt+1<2n−1, so the planes cover U and their container product injects into G as in the original proof. That is impossible since both contain at least (1−δ)t members.

Therefore n<3×10^15. The sharpened argument was independently audited. The [Lean companion](frankl-height-six-finite-tighter-audit.lean) checks the decisive exact inequalities and the earlier finite report links full Lean verification of several normalization and witness-transfer steps under explicit hypotheses. The full finite reduction is a written proof, not end-to-end Lean. No finite counterexample range is enumerated.
