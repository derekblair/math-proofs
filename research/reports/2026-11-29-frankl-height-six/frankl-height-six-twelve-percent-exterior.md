# A rank-two line must leave more than twelve percent outside

Let G be an intersection-closed family on n points. Assume its inclusion rank is at most five, it contains the empty set but not the whole ground set, and every point occurs in at least half its members. If H is a rank-two member with at least three points and every singleton contained in H is a member of G, then for n≥10^8 it leaves more than 3n/25 points outside. Asymptotically the exterior is more than δn for any fixed δ<(9−√57)/12, about 12.0847%. The family need not contain singletons outside H or be separating there. In particular this applies to a smallest counterexample to empty-set-free strict-majority Frankl at height six.

Rank counts strict inclusions from the empty set. The singleton condition on a large line holds in the smallest-counterexample setting: in a separating family every rank-one member is a singleton. For each x, if coordinate deletion had no collision it would preserve all other frequencies and counterexample status at the same height, contrary to minimality. Projected chains lift by cumulative intersections, and no complement is the full remaining ground set since a singleton in the original family would force strict majority. Intersecting the lower member of a collision with the closure of x gives that closure minus x in G. If the closure of x∈H were not a singleton, it would be H itself (a proper nonempty subset of H has rank one). But H−{x} is too large for a proper closed subset of H, a contradiction. The published [normalization](frankl-height-six-rank-two-near-cover.md) gives the same consequence. Nothing below requires control of singleton closures outside H.

## Improve the pair lower bound and the family-size cap

Put k=|H|, d=n−k, |G|=2t, A={X∈G:H⊆X}, h=|A|, and R=G−A. Every proper trace on H has size at most one, so h≥(1−1/(k−1))t and |R|≤(1+1/(k−1))t. For x∈H and y outside H, the empty set and the other k−1 line singletons all avoid x,y. The half-frequency inequalities imply that the number containing both is at least the number avoiding both. Thus g({x,y})≥k. Summing over x, each R-member contributes at most once, so g(H+y)≥k−|R|/k. This observation from the independent Neon XHigh review avoids the earlier dominator penalty.

For a fixed y, the number of A-members containing y is at most B(d−1), where B(m)=1+m+binom(m,2), since its upper fiber is intersection-closed of rank at most two on at most d−1 free labels after removal of its minimum. These caps follow from the VC bound (a shattered set gives a projected chain, which lifts by cumulative intersections), and similarly a rank-one fiber on m free labels contains at most m+1 members. A nonempty intersection-closed subfamily can always remove its common minimum first.

For k−1≥30,
```
t ≤ (9/2)(B(d−1)+n).
```
Indeed if this fails, any one to four exterior labels have more than (9/10)t−4B(d−1)>n common containers in R by the union bound. Their closure has rank at most three, so greedy rank growth gives a closed Q of rank at most three containing all exterior labels. Its generating labels have a common R-witness, so |Q∩H|≤1 and |Q|≤d+1. Since H∪Q is the full ground set and that set is absent, a member of A is determined by a proper closed trace on Q. The trace family has rank at most two and thus at most B(d+1)≤4B(d−1) members. This contradicts h≥(29/30)t.

Now assume d≤3n/25. For n≥10^8, |R|≤1.01t≤(91/20)(d²/2+n+1) and k≥22n/25. Exact rational comparison gives
```
g(H+y) ≥ k−|R|/k > (421/500)n.
```
The Lean companion verifies this comparison, including the constant terms.

## Transfer through the block and trace argument

Every closure of H+y has rank three, since one of higher rank would give at most d+1 containers. These planes meet pairwise exactly at H, partitioning the exterior into b≤d blocks. The A-family on its block labels has rank at most three, contains every block singleton, and has minimum block frequency s>(421/500)n≥2b. Apply the [rank-three cubic-moment bound](frankl-height-six-block-frequency.md): h≥s^(4/3)/2. Hence t≥h/2>n^(4/3)/8>405b at n≥10^8. Also b≥√s≥16. Distinct block pairs have at most b joint containers. The [16-block union budget](frankl-height-six-linear-exterior.md) gives h≤16t/15+8b, so at most four high blocks have frequency ≥2t/9.

Any at most four low labels have more than (1/9−3/(k−1))t>n common R-containers. Greedy rank growth as above gives a rank-at-most-three Q containing every low exterior label, with |Q∩H|≤1. Fix a low label y. A closed trace on Q containing y lies between its nonempty closure L₀ and Q. Strict intermediate traces are incomparable by the rank budget. Two distinct such traces have intersection L₀: a larger intersection would give a strict 4-step chain from the empty set to Q. Thus intermediates use nonempty disjoint sets of points outside L₀. With endpoints there are at most |Q|+1≤d+2 traces, even if L₀ is not a singleton.

Each A-member containing y with at most one high block is determined by its trace on Q and one of at most five high choices. Those containing two or more high blocks are bounded by 2b+6, as in the [projected rank-two/rank-three pair argument](frankl-height-six-linear-exterior.md): at most two rank-two lines through the low block absorb two high blocks each, and at most six rank-three closures arise from the high pairs. Therefore
```
g(H+y) ≤ 5(d+2)+2b+6 ≤ 7d+16 < (421/500)n,
```
a contradiction.

## Asymptotic constant

The exact uniform cap behind the first argument is
```
t ≤ max((4B(d−1)+n)/(1−3/(k−1)), B(d+1)/(1−1/(k−1))).
```
For d≤δn and k≥(1−δ)n with fixed δ<1/8, it gives t≤2d²+O(n) and |R|≤2d²+O(n). Consequently g(H+y)≥(1−δ−2δ²/(1−δ))n−O(1). For δ below (9−√57)/12 this coefficient exceeds 7δ; it also exceeds 421/500 throughout that interval, because δ<0.121. Thus the same block argument eventually contradicts g(H+y)≤7δn+16 at any such fixed δ.

The paper proof and exact numeric margins were independently checked. The exact replay covers 64,000 parameter tuples, including boundary values and n as large as 10^17. Lean verifies key rational margins only, not the rank or asymptotic argument. These are restrictions on potential counterexamples, not a proof of height six or a priority claim.
