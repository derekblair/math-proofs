# Linear size for a minimum height-six counterexample

Let F be a smallest counterexample to the empty-set-free height-at-most-six strict-majority form of Frankl, minimizing family size then ground-set size. If the ground set has n≥64,000,000 labels, then
```
|F| ≤ 78 n.
```
The argument also applies directly to the intersection-closed normalization below whenever rank-one closed sets are singletons and every rank-two closed set of size at least 2,001 has closed constituent singletons. It eliminates the entire superlinear-family-size regime, not failures of linear size or at smaller n. The full conjecture is not proved.

Write G for the ground-set complement family and |G|=2t. It contains ∅ but not U, has inclusion rank at most five, and each label occurs in at least t members. By the [minimum-counterexample normalization](frankl-height-six-twelve-percent-exterior.md), rank-one closed sets are singletons and every rank-two closed set of size at least three has closed constituent singletons. We use only the latter property for the selected long lines.

Suppose t>39n. Call a rank-two line long if its size k is at least 2,001. For such a line, g(H)≥(1−1/(k−1))t≥(1999/2000)t: a proper trace on it has size at most one, and summing its point marginals gives k t≤k g(H)+2t−g(H).

## At most three long lines

Suppose first that three long lines are not in a common rank-three plane. For Z the number of these lines fully present in a member, binom(Z,2)≥Z−1, so the sum of the three pair counts is at least (1997/2000)t. A pair without rank-three closure has at most n containers. If none of the three closures has rank three, the sum is at most 3n, impossible. Otherwise let A count members containing at least one of the s existing pair planes, 1≤s≤3. These planes are distinct and any two share a rank-two marked line. If s=1, missing pair classes cost at most 2n. If s=2, the missing class costs n and the plane overlap costs n. If s=3, every member containing two planes contains all three, and that joint class has size at most n, so the double-count loss is at most 2n. In all nonzero cases
```
A ≥ (1997/2000)t−2n.
```

We also have A≤(4/5)t+(28/5)n. To see this, suppose not and let M be the union of the s planes. Any exterior point lies in at least t−sn members outside all these plane classes: above a plane plus a new point the rank is at least four, with at most n containers. The residual class has size 2t−A. Thus up to three exterior points have at least 2A−t−3sn common residual containers, exceeding (3/5)t+(11/5)n and n. By the [universal plane cap](frankl-height-six-universal-plane.md), all these closures have rank at most two. Greedy generation closes the exterior in one closed W of rank at most two. A pure container of a plane is fixed on M, since each other plane meets it in a rank-two line; on the exterior all traces come from closed traces on W. There are at most n+2 such traces (proper nonempty subsets are disjoint rank-one sets). If M=U this pure count bound is automatic. At most n members contain multiple planes, by the same overlap description. Therefore A≤3(n+2)+n=4n+6, contradictory. Comparing the two bounds on A forces t≤(15200/397)n<39n. Hence every three long lines are coplanar.

If there are four long lines, they consequently lie in one plane P: each of two triples containing the same distinct pair determines that same rank-three closure. A member outside its container class contains at most one of the four lines. With p=g(P) the four marginals then give
```
(1999/500)t ≤ 2t+3p ≤ (19/5)t+(33/5)n.
```
This forces t≤(100/3)n<39n. Thus there are at most three long lines.

## Propagate the exterior bound through the remaining ranks

Let E be the points outside the union of **all** long lines. By the independently proved [one- and two-line bounds](frankl-height-six-exterior-low-plane.md) and the [three-line bound](frankl-height-six-three-pair-planes-final.md), |E|>n/10. Every closed set of rank at most two meets E in at most 2,000 points: a long line is removed wholly, every other line has that size cap, and a rank-one set is a singleton.

For a closed set X let h=|X∩E| and g=g(X). If each closed proper trace on X meets E in at most b points, summing the E-point marginals on X shows
```
h t ≤ h g + b(2t−g).
```
Indeed full X-containers contribute h, and all other members meet X in a proper closed trace. At rank three the universal bound gives g≤(3/5)t+(11/5)n<2t/3. Thus h≤4b and with b=2,000 every plane meets E in at most 8,000 points. At rank four and five the occurrence cap is g≤n<t/2, so h≤3b. The successive caps are 24,000 and 72,000. Therefore every member meets E in at most 72,000 points. But the average intersection size is at least |E|/2 by half frequency, giving |E|≤144,000, contradictory for n≥64 million.

This proves t≤39n. The written family proof was independently audited. Lean checks the decisive rational thresholds and propagation inequalities, not the full family proof. For comparison, [Tian’s minimum-counterexample analysis](https://arxiv.org/html/2608.25147v1#S2) gives a lower bound near 2n for t; the interval between that and this upper bound is not resolved here. No priority claim.

On Nov 29, 2026, indexed primary-literature searches were rechecked and direct Google results were inaccessible. This report makes no priority claim or numerical assertion about minimum counterexamples at smaller n.
