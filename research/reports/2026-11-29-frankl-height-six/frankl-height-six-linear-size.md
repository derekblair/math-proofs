# Linear family size in the short-line height-six case

For the improved coefficient four and a strict gap, see [the follow-up](frankl-height-six-short-line-gap.md).

Fix K≥2. Consider an empty-set-free height-at-most-six counterexample to the strict-majority form of Frankl on n points. Suppose all singleton deletions are present and the rank-two closed sets in its intersection-closed complement family G have size at most K. Then the family has fewer than 20n members once n is sufficiently large in terms of K. In fact for every ε>0 the same argument gives fewer than (10+2ε)n members for sufficiently large n depending on K and ε. Neither minimality nor a supply of exact pair deletions is assumed.

In particular the number of rank-two lines is O(n), improving the previous coefficient 27/1024 in the quadratic bound. Since every pair has a closure of rank at most three, the result forces pair closures of size Ω(√n) in this branch. It excludes any fixed bound on the sizes of rank-two and rank-three pair closures taken together. The general height-six problem remains open.

Definitions and supporting trace facts are in [the rank-two/plane analysis](frankl-height-six-two-large-planes.md). The pair-rank bound, upper-fiber capacity and trace classification are also given in [the large pair-closure note](frankl-height-six-large-pair-closures.md). The proof below chooses a cutoff from the actual family size and then bounds that size. [Height-three container bound, Lemma 4.1](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/#manuscript)

## A cutoff depending on t

Let |G|=2t. Every point occurs in at least t complements. To prove the bound 20n, assume t≥10n and put A=1024K² and T=A√(t/n). Consider sufficiently large n with n≥4A². A rank-three closed set is a plane. Any proper closed trace in it has size at most K. Call a plane large if it has size ≥T. When T>n there are no large planes.

For any large plane P, its container count is at least (1−δ)t with δ=K/(T−K)≤2K/T and δ≤1/10. This follows from summing the half-frequency inequalities over the points of P. The joint containers of two distinct planes have rank at least four and number at most n−3.

First there can be at most one large plane. For two such planes, complements containing neither are at most 2δt+n−3. A point outside their union belongs to at most n−3 containers of each plane. Its total frequency would be at most 2δt+3(n−3)<t. Their union must therefore be the ground set, and there are at most 2δt complements containing neither. Each of those contributes at most K² cross pairs between the two exclusive sides. So at most 4K³t/T cross pairs appear in a complement containing neither plane. After removing any at most 17 vertices, the larger exclusive side still has size at least n/3, and the smaller at least T/2. Indeed their original sizes are respectively at least (n−K)/2 and T−K, and n,T dominate K+17 under the cutoff assumptions. So at least nT/6 cross pairs are available. Since T²>32K³t/n, the dirty bound is smaller; thus there is a clean cross pair, meaning one in no complement outside both plane-container classes.

For a clean cross pair x∈P−Q,y∈Q−P, a container of P including y is determined by its trace on Q. There are at most 1+(|Q|−1+d_Q(y))/2 choices, where d_Q(y) counts exact pairs through y in Q. Each nonexact rank-two line through y uses at least two other points, and the lines use disjoint sets of those other points. Count the analogous class above Q as well. A first clean cross pair therefore has no more than |P|+|Q|≤n+K containers. If G has E exact pairs, any pair is avoided by at least E−n+2 complements, counting the empty set, the other singletons and exact pairs disjoint from it. It is also avoided by at least n−1. Half-frequency implies at least the same counts for pair containers. Thus E≤2n+K−2. There are at most 17 vertices with exact-pair degree at least n/4 for large n. A second clean pair after discarding them has fewer than 3n/4+(K+2)/2<n−1 containers, contradiction. This is the cross-pair obstruction with the adaptive cutoff.

## A single large plane would force a second

Suppose P is large. Let R be the complements that fail to contain P. Then |R|≤(1+δ)t. Every outside point x belongs to ≥t members, and at most n−3 of them contain P because adding x to P raises closure rank. Therefore x occurs in at least t−(n−3) members of R.

For any set S of one to four outside points, the number of R-members containing all of S is at least

    |S|(t−(n−3)) − (|S|−1)|R| ≥ (1−3δ)t−4(n−3) > n−3.

The first inequality is the union bound on the missing-point events. The final strict inequality uses t≥10n and δ≤1/10. Thus S has a closure of rank at most three, because any rank-four-or-higher closure has at most n−3 containers. Starting from ∅, choose outside points one by one whenever they are not already in the current closure. Each step strictly increases rank. Since any selected set of at most four points has a closure of rank at most three, the process stops after at most three selections and gives a closed set Q of rank at most three containing the entire outside set.

If the outside set has ≥T points, Q has rank three because T>K. Then Q is a second large plane, distinct from P. If the outside set has fewer than T points, the height-three container bound for P gives at most (T+1)²/2≤2T²=2A²t/n≤t/2 containers, contradicting the lower bound (1−δ)t. Hence there are no large planes.

## The fourth moment forces t=O_K(n) and finishes the argument

A four-set is active if it has a triple not on a rank-two line. At most binom(n,2)(K−2)(K−3)_+/12 four-sets are inactive, by packing the pairs contained in distinct lines. In every complement family under consideration, average set size is at least n/2. Jensen on the convex extension of binom(z,4) gives a fourth moment of at least 2t binom(n/2,4). Subtracting the inactive four-sets with their full possible multiplicities gives an active fourth moment M≥tn⁴/384 for all sufficiently large n in terms of K. For example, (1−2/n)(1−4/n)(1−6/n)≥3/4 and the number of inactive four-sets is at most n⁴/1536.

Every active triple in a rank-three plane generates it, so planes have disjoint active triple budgets. An active four-set has at least three active triples, since two collinear triples sharing a pair would put the whole four-set on one line. Thus a plane of size <T has at most T/3 times its active-triple budget in active four-sets, each of container capacity ≤n²/2. Rank-four-or-higher closure fibers have capacity at most n−3. There are no large planes, giving

    M ≤ n⁵/24+n⁵ T/36.

Consequently t/n≤16+(32/3)A√(t/n), so t/n is bounded by a constant depending only on K. The cutoff T is now bounded by a constant depending only on K as well. Finally every pair occurs in at least n−1 complements because ∅ and the other singletons avoid it and the half-frequency condition reverses that inequality. Its closure has rank at least two by the singleton chain, and at most three by container capacity. Since all planes are smaller than T and all lines have size ≤K, only O_K(1) pairs can generate any one closure. The O_K(n) family members cannot account for all binom(n,2) pairs for sufficiently large n. This contradicts t≥10n.

For the stated improved asymptotic, start instead with t≥(5+ε)n. Choose A still larger in terms of K and ε so (1−3δ)(5+ε)>5 and 2δ+3/(5+ε)<1. The common-container count for four outside points still exceeds n−3, the two-plane covering argument still holds, and the other estimates use only larger cutoff constants. This gives |G|< (10+2ε)n for all sufficiently large n. The simpler 20n version has the explicit cutoff constants above.

## Slowly growing line bound

The same conclusion holds along sequences in which the maximum line size K satisfies K=o(n^(1/9)). For fixed ε>0, set A=Cε K^(3/2) instead, choosing Cε large enough that A²>32K³ and the same two trace-deficit inequalities hold uniformly for K≥2 and t≥(5+ε)n. In such a sequence n≥4A² eventually; T≥2(K+17), and after deleting 17 vertices the large side remains at least n/3. The number of inactive quadruples is O(n²K²)=o(n⁴), so the same fourth-moment comparison gives t/n=Oε(A²) and T=Oε(A²). The number of distinct pairs that all closures can generate is then at most 2t·O(T²)=Oε(n A⁶)=Oε(n K⁹)=o(n²), again impossible. This argument gives the family-size bound, not an unconditional Frankl result.

## Replay and status

The replay checks the local cross-pair and outside-coordinate inequalities on 802 generated families, including 454 covering plane pairs and 5,536 clean cross counts. It checks exact inequalities for the adaptive cutoff over 100 line-size parameters and a deterministic grid of t/n values. Run `node frankl-height-six-linear-size-replay.js`. These tests support the local inequalities. An independent proof audit checked the cutoff, cross-pair bounds and outside rank argument. The Lean companion checks supporting arithmetic, not the entire theorem. No priority claim.
