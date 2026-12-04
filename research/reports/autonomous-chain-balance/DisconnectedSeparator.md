# A disconnected upper tail cannot hide a two-slot separator

Use the separator setup and five strict 2/3 margins of [SeparatorFrontier.md](SeparatorFrontier.md), with the same lower D, upper T, pivot b, and notation R, ρ, p. Suppose the poset has width at most three. **If the comparability graph of T is disconnected and t≥2, the parent poset has a balanced pair.** Thus any remaining two-slot separator in a hypothetical counterexample must have connected upper tail; by order duality the same statement applies to the reversed configuration. This is a condition in the width-three reduction, not a solution of width three or the full conjecture.

Write a,c for the two upper rival heads. If either head is absent or either comparison is forced, the previous one-sided slide bound applies. If a,c are comparable, b preceding the earlier one puts b first in T, so the strict upper margins make R<2; impossible under ρ≥1 and p>2/3. Thus in the unresolved case T has exactly the three minima a,b,c.

## What disconnection gives

Any component not containing b is shuffled independently in both T and T−b. All its internal relative-order probabilities are preserved in the parent mixture. Each such component has width at most two, and if nonchain its balanced pair (Linial's width-two theorem) lifts to the parent. We may therefore assume all components not containing b are chains.

If the three heads lie in three components, width at most three forces three disjoint chains. Write B,A,C for their lengths. The upper margins imply B>max(A,C): conditional on the branch aₜ<b, b precedes each rival with probability >1/2. The relative upper-rival precedence has probability A/(A+C) in both branches, so a no-balance hypothesis also forces max(A,C)>2min(A,C). It follows that R=(A+B+C)/B<5/2. But t≥2 forces R>25/9: the prior separator inequality yields ρ>1+[(R+2)/(2(R+1))]², and for R≤25/9 this exceeds 25/18≥R/2, contradiction.

The only unhandled disconnection is T=S ⊔ C with a,b both minimal in S and c the first element of the chain C. Let m=|S|, d=|C|, x=m/(m+d), and β=P_S(b before a). Since S has precisely these two minima, β=P_S(b first). The exact head probability in T is q=1/R=xβ. As just shown, t≥2 forces q<9/25. Since β=P_T(b<a), the upper strict margin for b versus a implies β>1/2 and hence x<18/25. In T, if b is first in S, c precedes b with probability 1−x; otherwise b has rank at least two and c precedes b with probability at least 1−x². The parent failure probability for b versus c is only from the majority branch of probability p. Therefore
```
p (1−x)(1+(1−β)x) ≤ P_parent(c<b) < 1/3.
```
Because p>2/3 and q<9/25, this implies (1−x)(1+x−9/25)<1/2. That concave quadratic is above 1/2 at both 0 and 59/100, so x>59/100. In particular d<m.

## The rivals themselves are balanced

In the majority branch, a is first in S with probability 1−β and otherwise has rank at least two. In the minority branch any rank of a in S−b gives c before a with probability ≥1−x. Therefore
```
P_parent(c<a) ≥ (1−x)(1+p q) ≥ (1−x)(1+x/3) > 1/3
```
using p>2/3, β>1/2, and x<18/25 (the last function decreases up to 18/25).

For the other direction, let K be the rank of a in a uniform extension of S. By Stanley's rank log-concavity, the tail ratios P(K>j+1)/P(K>j) are nonincreasing while defined. Indeed, the ratio of consecutive masses is nonincreasing on the interval support, so at any threshold the normalized tail sum divided by its first mass is nonincreasing; this is increasing hazard. The rank support begins at 1 because a is minimal. Thus P(K>j)≤β^j. Uniform S−b is exactly S conditioned on b first with b deleted, so its a rank has tail P(K>j+1)/β≤β^j too.

Let J_M be the number of S-side entries before c in a uniform shuffle of M entries with the d-element chain. Its tail is
```
P(J_M≥j) = (M)_j / (M+d)_j
```
with falling factorials, for 1≤j≤M. Given the branch, the shuffle is independent of the order in S or S−b. Hence c before a has probability at most E[β^J_M], with M=m in the majority branch and M=m−1 otherwise. Write E(M,d,z) for that expectation with parameter z; it is increasing in z and decreasing in M by the shuffle-tail formula. The identity
```
E(M,d,z)=1−(1−z) Σ_{j=1}^M z^{j−1} (M)_j/(M+d)_j
```
is discrete summation by parts. With β₀=(9/25)/x and p>2/3 we may upper bound the parent probability by (2E(m,d,β₀)+E(m−1,d,β₀))/3.

* If 2≤m≤49, the axiom-free bounded certificate checks this upper bound is below 2/3 using only its first four nonnegative saving terms, for every integer d with 59/100<x<18/25 except (m,d)=(3,2). There S has two minima and one other element, so β is in {1/3,1/2,2/3}; none lies in (1/2,3/5), as required by q<9/25 at x=3/5.
* If m≥50, it suffices to bound the minority expectation alone. For the first four factors of its shuffle tails, the smallest ratio is at least (m−4)/(m+d−4) ≥ 46/(50/(59/100)−4) > 569/1000. This uses x≥59/100 and monotonicity in m. Consequently each of the first four tails is at least (569/1000)^j. Monotonicity in β lets us set β=36/59 before using these tail bounds. The resulting four-term saving is greater than 1/3 by the exact large-range certificate.

This proves 1/3<P_parent(c<a)<2/3 and completes the disconnected case. It uses upper connectivity in a substantial way: a connected T does not admit an independent shuffle, and changing the law because of the lower-word multiplicities cannot be ignored.

## Why the five margins alone cannot do it

Take three disjoint lower chains of lengths 12,7,7 ending at a₁,b₋,c₋. Put a₂ immediately above all three ends. Above a₂ take disjoint upper chains of lengths 26,27,26, except the first element b of the middle chain is incomparable with a₁,a₂. Its lower predecessors are b₋,c₋ and the penultimate element of the lower a₁-chain (and their downsets). Keep the rest of the middle chain above a₂. The resulting poset has a three-chain cover and 106 vertices, with a reference extension having the consecutive a₁,a₂,b run. In lower extensions b has two slots exactly when a₁ is last among the lower chain ends, and one otherwise. Thus ρ=19/13, R=79/27, p=1027/1540. Both upper sentinel successes equal 1−1027·26/(1540·53), and both lower successes equal 1−1378·7/(1540·19). All five margins exceed 2/3. The upper rival pair has probability exactly 1/2. An independent prefix DP verified the literal poset and all six margins. Thus the new conclusion cannot be replaced by a five-margin contradiction even for disjoint upper chains.

## Verification

Seven Lean certificates check the small shuffle range, the large-range arithmetic, the elementary numerical cuts, and the counterexample margins without axioms. The independent BigInt replay uses all terms on 374 small parameter pairs and counts exact linear extensions of the 106-vertex poset over 21,246 prefix states. Neither the classical rank inequality, its tail argument, nor the complete separator deduction is formalized in Lean here. See [Chan–Pak's survey, Theorems 8.1 and 9.1 and references for Linial and Stanley](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf) and the current [general bound by Aires–Chan–Pak–Panova](https://arxiv.org/abs/2609.30888). No full conjecture or priority claim.
