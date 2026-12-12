# A 40n family-size bound at height six

A smallest counterexample to the empty-set-free height-at-most-six strict-majority form of Frankl, on n≥64,000,000 labels, has at most **40n sets**. This strengthens the [78n bound](frankl-height-six-linear-39.md), not the conjecture itself.

Use that report's normalization: G is the intersection-closed complement of the minimum family, contains ∅ but not U, has rank at most five, and each label occurs in at least half its |G|=2t members. Rank-one closed sets are singletons and long rank-two sets have closed constituent singletons. Write g(X) for the number of members containing X. We use the [universal plane cap](frankl-height-six-universal-plane.md), g(P)≤(3/5)t+(11/5)n for every rank-three plane P, and g(X)≤n for rank at least four.

Suppose t>20n and call a rank-two line long if its size is at least 2,001. Then g(H)≥(1999/2000)t for every long line, by summing its point marginals and using that every proper trace contains at most one point.

## Noncoplanar long triples are impossible

For three such lines, the sum of all their pair counts is at least (1997/2000)t by the pointwise relation binom(z,2)≥z−1 on their number z of contained lines. If the three do not lie in one plane, the s existing rank-three pair planes are distinct, with each pair of planes sharing a rank-two marked line. There is at least one rank-three pair plane, since otherwise all three pair counts are at most n. Let A be the number of members containing one or more of these s planes. Then
```
A ≥ (1997/2000)t−2n.
```
With s=1 there are two missing pair planes, with s=2 there is one missing and the pairwise plane overlap, and with s=3 every member in an overlap contains all three. In all cases the loss is at most 2n: each missing or joint higher-rank count is at most n.

A pure occurrence class of a plane consists of its containers that contain none of the other s−1 planes. Retain the planes whose original pure class has at least t/200 members. At least one is retained, since otherwise A<3t/200+n, conflicting with the displayed lower bound. All multi-plane members stay in some retained class: whenever there is more than one plane, any member containing two contains all the marked lines and hence all existing pair planes. Thus dropping planes loses fewer than 2t/200 members, unless none are dropped. Let s′ be the number retained and A′ the union size of their classes. Then
```
A′ ≥ (1977/2000)t−2n.
```

Write M for the geometric union of the retained planes and E′=U−M. Each exterior point occurs in at least t−s′n members outside all retained classes (a fixed plane plus a new point has a rank-at-least-four closure if it occurs at all). The residual class has size 2t−A′. Therefore any one to four exterior points have at least 3A′−2t−4s′n common residual containers, by the intersection union bound. This is greater than n, since s′≤3 and t>20n. Such closures have rank at most three. By greedily adjoining exterior labels outside the current closure, at most three generators suffice to close all E′ inside a closed W. Then g(W)>n. If E′ is empty take W=∅, again with g(W)>n.

For each retained plane Pᵢ independently choose Xᵢ from its **original** pure class; choose Y independently from the W-container class. The map
```
((Xᵢ)ᵢ,Y) ↦ (Xᵢ ∩ Y)ᵢ
```
is injective. In fact Xᵢ has trace exactly Pᵢ on M: it intersects each other plane in the closed rank-two shared line, since any larger trace would contain the other plane. On E′ its trace is recovered from the intersection because Y contains E′. Conversely Y on every Pᵢ is recovered from the corresponding intersection, since Xᵢ contains Pᵢ; these traces recover all of Y on M, and its trace on E′ is fixed. This is valid also for one retained plane or an empty exterior. Thus
```
g(W)(t/200)^{s′} ≤ (2t)^{s′},   g(W) ≤ 400^{s′} ≤ 64,000,000 ≤ n.
```
Contradiction. Every triple of long lines is coplanar.

## At most four lines, then the exterior contradiction

Five long lines would all lie in a single plane P, since any two distinct marked lines determine the rank-three plane containing them and every triple is coplanar. Each member outside its class contains at most one of those lines. The five marginal bounds would yield
```
(1999/400)t ≤ 2t+4g(P) ≤ (22/5)t+(44/5)n,
```
impossible for t>20n. Hence there are at most four long lines.

Remove all long lines from the ground and call the remaining set E. Every rank-at-most-two closed set meets E in at most 2,000 labels. If every proper closed trace of X meets E in at most b, summing point marginals over X∩E gives
```
|X ∩ E| t ≤ |X ∩ E| g(X) + b(2t−g(X)).
```
At rank three, g(X)≤0.71t under t>20n, so this multiplies b by at most five. At rank four or five, g(X)≤n<t/2, so it multiplies b by at most three. Thus every member meets E in at most 90,000 labels. Half frequency gives |E|≤180,000.

The union of the long lines therefore covers at least n−180,000 labels. If there are at most two, this contradicts the [earlier one- and two-line bounds](frankl-height-six-exterior-low-plane.md). Otherwise they are coplanar. Discard lines of size less than n/48, losing at most n/12 total. The remaining coplanar line union has size at least n−180,000−n/12 > 173n/200, impossible by the [crowded-plane bound](frankl-height-six-crowded-plane.md). Its size thresholds apply to all retained lines; if there are only one or two, the same earlier line bounds suffice.

Therefore t≤20n in this setting. The argument was independently audited. The [Lean multiway companion](frankl-height-six-linear-20-audit.lean) verifies simultaneous set recovery and the scalar margins. The [Lean propagation companion](frankl-height-six-linear-20-propagation.lean) additionally verifies the full incidence/trace induction and conditional 40n conclusion under the provided dense-long-line-union premise and universal rank-three cap. It does not prove the minimum normalization or the density premise; the full normalized-minimum theorem is therefore still a written proof. The JavaScript replay checks 97,460 exact recovery tuples in 273 coverings and 50,000 scalar margins. The remaining linear regime is open. No priority claim.
