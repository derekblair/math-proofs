# A connected separator needs early private releases

We retain the width-three separator notation of [SeparatorFrontier.md](SeparatorFrontier.md). Let t≥2 and suppose all five local margins are strict. Let a and c be the upper rival heads and b the pivot in T. In the case not already excluded by a forced comparison, these are precisely the three minima of T. If the parent poset has no balanced pair, its two rival heads have a strict majority order; name them so the parent has P(a<c)>2/3. Then in a uniform extension of T,
```
P(the second vertex is not one of a,b,c) > 0.0437.
```
This conclusion holds for connected upper tails. In particular the whole class in which every nonminimal vertex has at least two minimal predecessors is eliminated. In a width-three cover the second vertex, when not a head, must be the next vertex on the chain of the first head; every other chain still has its head present. Thus the theorem forces a positive amount of private release, not just one possible release in a very unlikely extension. It does not settle the general two-slot separator or width three.

## Pairing the first two vertices

Label the six head-order chambers by `bac,bca,abc,acb,cba,cab`. On extensions that start with two heads, swapping those two is a bijection in the full extension space of T: both heads are minimal and occupy adjacent first positions. Consequently the masses of these six chambers are
```
x+A, y+B, x+C, z+D, y+E, z+F,
```
where A,…,F count the exceptional part in the given chamber and ε=A+B+C+D+E+F is its total mass. This is an equality for arbitrary cross-chain relations. In particular 2(x+y+z)+ε=1.

As in the separator proof, q=1/R=P_T(b first)=x+y+A+B, with majority-branch mass p=1/(1+ρq)>2/3. The full parent distribution on upper head orders is the T distribution tilted by 1+ρ on the first two chambers (when b is first) and by 1 on the others. To see this directly, in the minority branch b precedes a₂ and both rival heads, and the suffix order is uniform in T−b, i.e. T conditioned on b first.

The strict parent margin for b<a therefore implies
```
p·(1−q−y−E) < 1/3,
so y+E > 2/3−q(1+ρ/3).
```
The strict parent margin for a<c requires the following weighted sign to be positive:
```
S = (2+ρ)(x−2y)−z + (1+ρ)(A−2B)+C+D−2E−2F.
```
Using x−2y=q−A−B−3y and z=1/2−q−ε/2+A+B in this expression proves a stronger directional inequality:
```
(9/2+3ρ)(E−B) + (3/2)(C+D−A−F)
  > (2+ρ)(2−(4+ρ)q)+1/2−q.
```
In particular since all six masses are nonnegative and ρ≥1,
```
ε > ((2+ρ)(3/2−4q)+1/2−q)/(9/2+3ρ),
```
where the weaker right side uses ρq<1/2.

## Uniform numerical lower bound

The separator lower inequality gives R>2797/1000 when t≥2: its decreasing left lower bound `1+((R+2)/(2(R+1)))²` is still above R/2 at that rational point. Let Q=1000/2797, B₀=2797/2000. For ρ≤B₀ the displayed fraction is minimized by replacing q with Q and taking ρ=B₀. The fraction decreases in q, and for fixed q≤Q it decreases in ρ by differentiating the fractional linear expression. For ρ≥B₀ insert q≤1/(2ρ) instead, giving
```
(3ρ/2+3/2−9/(2ρ))/(9/2+3ρ),
```
which is increasing in ρ>0 (the derivative numerator is 9/4+27/ρ+81/(4ρ²)). So the universal lower bound is the same endpoint fraction, which the Lean integer certificate puts strictly above 437/10000. When ε=0 one can also read the contradiction immediately: b winning the head comparisons in T implies x,y>z; an unbalanced rival order after the tilt implies x>2y or y>2x. Then q=(x+y)/(2(x+y+z))>3/8, inconsistent with q<Q.

## Why a six-chamber relaxation is not enough

Here is an explicit pair of abstract head distributions, with masses per thousand in the order used above:
```
upper:  7  302 237 171 247 36
lower: 66  397 192  43 233 69
```
For the lower table read b as the distinguished first head in the reverse lower order. These abstract tables satisfy all six common-pivot front/back Shepp inequalities strictly in both halves, and both winning distinguished heads satisfy the 0.2877 head bound. Assign the smallest two-slot insertion count 1+1[b first] on the lower table; then ρ=1463/1000 and R=1000/309. Apply the resulting upper tilt and lower slot tilt. All five strict separator margins hold, and both remaining rival comparisons are strict: the preferred direction is c<a in each abstract table. The minimum of these seven margins exceeds 0.687. The tables are NOT claimed to be realizable posets; instead they show that the six Shepp inequalities, the first-place bound, the exact scalar separator odds and the seven strict margins, taken as numerical constraints alone, cannot establish the desired contradiction. The first-two-head equality and directional defect above are realizability information these constraints do not capture.

## Verification

Five Lean certificates check the rational cutoff and abstract margins and correlations without axioms. An independent literal replay checks the swap map and the weighted sign identity on 411,281 linear extensions of 901 three-chain posets, including a connected tail with no exceptional mass. The separator argument, pairing proof and rational-function minimization are written, not formalized end to end. Sources checked include [Shepp's original theorem](https://doi.org/10.1214/aop/1176993791), [Chan–Pak’s survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf) and the [general bound of Aires–Chan–Pak–Panova](https://arxiv.org/abs/2609.30888). No full conjecture or priority claim.
