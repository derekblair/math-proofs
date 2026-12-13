# A linear stretch factor for strict balance on a binary chain

A poset is given by a fixed chain, an explicit poset of k labeled exceptions, and an allowed interval of chain gaps for each exception, as in [the exact balance index](poset-chain-balance-index.md). Replace each old gap by d consecutive new gaps, preserving allowed intervals by stretching their endpoints and retaining all exception relations.

For k≥8, the **minimum uniform stretch factor is floor(k/2)+2**. For k=1 through 7 the exact minima are **2, 4, 4, 4, 5, 6, 6**. At the stated factor (or any larger factor when k≥2), every exception has an incomparable comparison with a chain label whose probability is strictly between 1/3 and 2/3. At k=1, d=2 gives an exact 1/2 comparison. This is a theorem about the stretched family, not about preserving balance in the unstretched input or proving the conjecture for arbitrary posets.

## 1. The median-gap problem

Partition chain gaps into constant-eligibility bands. Every band in the stretched input has width a positive multiple of d. Fix an exception x, and take the first gap g where its cumulative mass reaches 1/2. Set u=Pr(x lies before g), v=Pr(x lies at or before g), and A=v−u. The better of its two neighboring balance scores is max(u,1−v). A positive lower bound gives a real chain comparison, not an end sentinel. If A<1/3, the scores sum to 1−A>2/3, so the guarantee is strict.

Conditional on the assignment of all exceptions to bands and their local within-band orders, weakly increasing within-band gap lists are independent and uniform, by the positive counting bijection. If x is assigned to the band of g with s occupants and local rank e, its atom can be studied through s distinct stars-and-bars positions among m+s−1, where m is band width. If x is assigned elsewhere its contribution to A is zero.

## 2. Interior atoms by two disjoint swaps

At an interior gap let a=s−1, b=m−1 and D=a+b. Conditional on the star at the position for x, the other chosen stars are a uniformly random a-subset of D positions. Its x-rank demands a specified count of stars to the left. Both left and right populations are nonempty. If a side has only one slot and b≥a, the conditional atom is at most b/D. Including the star at x, the atom is at most sb/[(s+b)(s+b−1)]≤(s+b)/[4(s+b−1)]<1/3 for s≥2,m≥4. For s=1 the atom is 1/m.

Otherwise pair two left positions with two distinct right positions. Given the remaining choices and how many of each pair are used, each split pair contributes an independent fair bit to the required count. Whenever there is at least one split, any atom is at most 1/2 (also for two splits). A specified pair splits with probability 2ab/[D(D−1)]; both split with probability 4a(a−1)b(b−1)/Q, where Q=D(D−1)(D−2)(D−3). Thus for s≥3 the atom is at most
```
(s/(D+1)) · [1−2ab/(D(D−1)) + 2a(a−1)b(b−1)/Q].
```
For s=2 the one remaining draw has a point count probability at most (D−2)/D since both sides have at least two positions, so the atom is ≤2(b−1)/[(b+2)(b+1)]<1/3.

The numerator of one third minus the displayed upper bound after multiplication by 3(D+1)Q is
```
(D+1)Q − 3(a+1)[Q−2ab(D−2)(D−3)+2a(a−1)b(b−1)].
```
If m≥s+1 (b≥a+1), substitute a=2+V, b=a+1+W; the result has 21 positive coefficients and constant 72. The remaining m≤s cases use the exact stars-and-bars formula
```
C(y+e−1,e−1) C(m−y+s−e−1,s−e) / C(m+s−1,s).
```
Here y is zero-based gap offset and e is one-based local rank. For each 6≤m≤20, all m≤s≤2m−3, all real interior gaps and all local ranks, the replay checks that these atoms are strictly below 1/3. This is the entire finite window required below, since the allowed parameter range always gives m≥k/2+3/2, and s≤k. When m=s=5 the maximum is 20/63<1/3. Other width-five cases with m≤s cannot arise at the stated sufficient factors. Width four with s=4 is handled next; smaller s have m≥s+1.

**Width four.** At y=1 and m=4, enumerate 1≤s≤4 and 1≤e≤s. The conditional cumulative pair always satisfies v≤(4/5)u+2/5, with equality only for (s,e)=(3,1), (4,1), (4,2): their points are (1/2,4/5), (4/7,6/7), (2/7,22/35). Outside-band pairs (0,0),(1,1) are strictly below the line. Exact enumeration from the binomial formula is in the replay. If u≤1/3 and v≥2/3, then u=1/3 and every positive conditioning class is an equality case. Let their weights be α,γ,δ respectively. The mean condition gives 9α+12γ=2, so γ≤1/6 and δ≥7/9.

All four labels must be eligible in the band, and every ordering of their exception poset occurs with equal mass when all four are there. Therefore x has maximal possible local rank at most two and sometimes rank two. If x has no predecessor, each rank-two order can swap x with its preceding incomparable label to give a distinct rank-one order. This gives γ≥δ, impossible. If x has one predecessor, it must be first when all four are present, x always second, and the other two must be successors by the earliest/latest rank formulas for a finite poset. Then γ=0 and α/δ=2/7. In the three-occupant case only that predecessor can be outside and it must be earlier. Keeping the same local ordering of x and its two successors, even one earlier legal gap for the predecessor gives a ratio at least C(6,3)/C(7,4)=4/7 of three-occupant to four-occupant orders, another contradiction. Two predecessors are impossible by the rank bound. Offset y=2 is the dual. This proves strict balance at any interior median of width four.

## 3. Interior atoms for m≤s, m≥21

Let a=s−1, b=m−1 and D=a+b. Here a≥b≥20, and m≥k/2+3/2≥s/2+3/2 gives a≤2b−2. In the conditional hypergeometric draw, let v and t be the chosen counts to the left and right, u and w the unchosen counts. Thus a=v+t and b=u+w. Both failure counts are positive at an interior gap: they are exactly the numbers of gaps before and after its gap. If a success count vanishes, its side must omit any fixed position there, giving probability at most b/D≤1/2.

If all four counts are positive, adjacent feasible count probabilities divided by the chosen conditional atom are
```
u t / [(v+1)(w+1)]  and  v w / [(u+1)(t+1)].
```
Their product is the product of all four fractions x/(x+1). If all counts are at least three, it is >1/4. If at most one is at most three, it is at least (1/2)(4/5)^3>1/4. In either situation the sum of the ratios is >1 and the chosen conditional atom is <1/2. Otherwise exactly two counts are at most three, one success and one failure (both totals are ≥20). If on opposite sides, one ratio is at least 17²/16>1. If on the same side, that side has size L≤6. Its designated success count r has the exact hypergeometric atom
```
C(L,r) (a)_r (b)_(L−r) / (D)_L,
```
where the subscript falling factorial denotes a product of that many descending consecutive integers. For L≥3 it is bounded above by
```
C(L,r)(r/L)^r(1−r/L)^(L−r) · 40^L/(40)_L.
```
Indeed the powers a^r b^(L−r) bound their falling factorials, the binomial factor in the sampling proportion is maximized at r/L by differentiation, and D^L/(D)_L is decreasing for D≥40. By symmetry the possible (L,r) are (3,1),(4,1),(4,2),(5,2),(6,3). Each displayed rational is <1/2 (all five exact comparisons are replayed).

The remaining same-side case L=2,r=1 has conditional atom 2ab/[D(D−1)]. Including the sampled star for x gives the unconditional atom (a+1)·2ab/[(D+1)D(D−1)]. It is <1/3: the difference after clearing denominators is
```
(D+1)D(D−1)−6(a+1)ab = (a−b)^3+2b^3−6ab−a−b
                           ≥ b(2b²−12b−3)>0.
```
The bound uses b≤a≤2b−2 and b≥20. All other cases had conditional atom at most 1/2, multiplied by s/(m+s−1)<2/3 from m≥s/2+3/2. Thus all interior atoms are strictly below 1/3 apart from width four, already settled via its mixture.

## 4. Endpoint atoms and moving the first exception

If m≥k+2, the earlier endpoint bound (m−1)/(2m+r−2), where r≤k is the number of eligible exceptions, already gives strict balance. If m=k+1, only r=k needs care. Its first-gap atom has upper bound w/2 where w is the inside-band mass. The maximum of the two neighboring scores is at least max((1−w/2)/2,w/2), and equality at 1/3 forces w=2/3, all remaining x mass earlier, and saturation of the atom on every inside assignment. Saturation forces all k labels inside the band and x first. A preceding band permitting x exists and has width M≥d≥4 for the k≥2 thresholds here. Relocate x there while leaving the other labels in their original band. The within-band gap-list counts show a target-to-source ratio at least M·k/(m+k−1)=M/2: the source order of all labels is recovered by prefixing x to the retained local order. This contradicts earlier to inside mass ratio 1/2. For k=1 we use the direct proof instead.

For the remaining endpoint case m≤k, all stated sufficient factors give **m≥k/2+3/2**. Let U be earlier mass and w the inside mass, c=(m−1)/5, s₀=m−1−c, and p₀=s₀/(m+s₀−1)=4/9. All local ranks ≥2 have first-gap atom at most
```
k(k−1)/[(m+k−1)(m+k−2)] ≤ 4/9.
```
This follows from monotonicity of the two occupancy factors in s, and the denominator is ≥(9k²−1)/4. First-rank cohorts of size s≤s₀ are also bounded by p₀. The first-rank cohort with s>s₀, mass Q_s and t=k−s, has atom upper bound p_s=s/(m+s−1).

If U=0, the first-gap atom is at most k/(m+k−1)<2/3, giving strict balance. Otherwise the immediately preceding physical band is eligible for x by interval contiguity and has width M≥d. In this regime the median band has width m=d, because every band width is a positive multiple of d and 2d>k. Thus M≥m. Fix a source band assignment and the local orders in a first-rank cohort with s>s₀. Let j≤t be the number of occupants in that previous band. Move x after those j occupants, preserving the relative order of all labels. The ratio of available target gap lists to source lists is
```
s/(m+s−1) · (M+j)/(j+1) ≥ s(m+t)/[(m+s−1)(t+1)] = R_s.
```
This is the ratio of consecutive binomial coefficients for the two bands. From any target, moving x back to the front of the following band recovers its source fiber (band assignment and local orders). The targets are disjoint across fibers and s, so U≥Σ_s R_s Q_s.

Now (p_s−p₀)/(1−2p₀)=9p_s−4<R_s. After cancellation the required strict difference is exactly
```
F(t)=4t²+(3m−4k+1)t+k(m−5)+4m−4.
```
This increases in m for t≥0. At m=k/2+3/2, 64F(t)=(16t+11−5k)²+7(k+1)²>0. Thus the atom A≤p₀w+L U for a constant L<1−2p₀ (the maximum of the finitely many ratios (p_s−p₀)/R_s, or zero). Since w≤1−U, if U≤1/3 then v≤p₀+(1+L−p₀)U<2/3. If U>1/3 the other neighboring score already suffices. Reversing gives the last gap. Together with the interior cases this proves every sufficient threshold.

## 5. Lower bounds and checks

For k=1 the allowed gap interval has even size after doubling and x is uniform over it, so its middle chain comparison is exactly 1/2. Without stretching the original chain can be empty, which gives no comparison. For any k≥2, take an empty original chain and k ordered exceptions. After stretching into d gaps the first label has first-gap atom k/(k+d−1); if d≤floor(k/2)+1 then it cannot have a strict comparison. In addition three gaps fail for independent exceptions in an empty original chain (each label is uniform on three gaps, best comparison exactly 1/3). These give the lower bounds for k=2,3,4 as stated. For k=5,d=4, a one-element original chain and five exceptions p<x<a,b,y, with a,b,y pairwise incomparable, suffice: p,x,a,b are allowed only in its first gap and y in either gap. In the stretched input the median-neighbor counts for x are 200 and 416 among 616 orders, so its best balance is 25/77<1/3. For k=6,d=5, take an empty original chain and six ordered exceptions. The second label has mass 1/3 in the first gap and 1/3 in the second, so its best is 1/3. For k=7,d=5, a one-element original chain with exception gap intervals [1,1], [1,1], [0,1], [1,1], [0,0], [1,1], [1,1] and predecessor bit masks [0,1,3,2,0,12,31] has best 1400/4200=1/3 for exception label 1 (labels are 0 through 6). The replay gives all exact counts. The general ordered-example lower bound excludes all smaller d when k≥8 and every remaining smaller d for k≤7. This proves all the optimality claims.

Run `node poset-chain-two-swap-replay.js` and `python3 poset-chain-optimal-stretch-replay.py`. The JavaScript replay includes 35,290 atom and 1,191 stretched-exception checks. The Python replay independently checks the complete finite window of 46,950 interior atoms, 228,318 endpoint cohort inequalities, the five exact unbounded-envelope constants, and every sharp lower-bound exception profile shown above. The [Lean companion](optimal-chain-stretch-audit.lean) verifies the positive-coefficient identity, completed square, two-position atom inequality, and exact scalar envelope and mixture facts. The band assignment, transport and mixture proof are written arguments, not an end-to-end Lean theorem. No priority claim.
