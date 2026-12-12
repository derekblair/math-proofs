# A stronger universal rank-three plane bound

Let G be a finite intersection-closed family on n labels, containing ∅ but not U, of inclusion rank at most five. Every point is assumed to occur in at least half the members. Write |G|=2t. For every rank-three closed P, its number p of containers satisfies
```
p ≤ (3/5)t+(11/5)n.
```
There is no separation or singleton-closure assumption for this theorem. If p>t/2+(11/4)n, then the exterior of P is covered by at most six rank-two closed sets. These bounds concern a hypothetical half-frequency family, not a proof that such families cannot exist.

## Four exterior generators

The exterior E=U−P is nonempty. Since P has rank three and is proper, n≥4. A closed rank-at-least-four set has at most n containers: its distinct strict containers have disjoint excesses, or there is at most one if rank five. In particular for every y∈E at most n P-containers contain y. The class R₀ outside the P-containers, of size 2t−p, therefore contains at least t−n occurrences of each y.

Assume p>t/2+11n/4. Any one to three exterior labels have at least 2p−t−3n common members of R₀, by the intersection lower bound for up to three subsets of a common finite family. This is greater than n, so their closures exist and have rank at most three. Greedily choose exterior labels outside the current closure. If at most three generate a closed W covering E, then g(W)≥2p−t−3n>n. Since P∪W=U, the intersection map injects the product of the P and W occurrence classes into G: each original member is recovered from the intersection and its own fixed closed set. The product p·g(W)>2t (p>t/2 and g(W)>n≥4), a contradiction. Thus greedily choose four distinct exterior labels b₁,…,b₄ whose common closure is absent or has rank at least four.

Every triple of these labels has rank-three closure Tᵢ, with i the omitted label. If a triple closure has rank at most two, greedily at most two of its labels generate it, so replacing that triple by the generators makes the four-label closure (or nonexistence) equal to that for at most three labels, impossible. Similarly every pair closure has rank two. No triple closure contains its omitted label, since otherwise its rank-three closure would also contain all four. Thus Tᵢ∩Tⱼ is rank two, as it is a proper subset of Tᵢ but contains the closed join of the two shared labels. An intersection of three Tᵢ has rank one: it contains their one shared basis label, but is a proper subset of the two-plane intersection because one of that intersection's two basis labels is omitted by the third.

## Count the four support buckets

Let z(A) be the number of the four basis labels in A∈R₀. The sum of z(A) is at least 4(t−n). At most n members contain all four labels. Hence the number of members of R₀ with at most two basis labels is bounded above by the total positive deficiency from three:
```
Σ(3−z(A))_+ = 3(2t−p)−Σz(A)+#{A:z(A)=4} ≤ 2t−3p+5n.
```
Including the all-four bucket leaves at most 2t−3p+6n members outside the four exact triple buckets. The bucket corresponding to Tᵢ consists of members containing the i-omitted triple and not bᵢ. It has size at most t−p+n, by the marginal of bᵢ in R₀. If y∈E is outside Tᵢ, it occurs in that bucket at most n times, since a container of Tᵢ plus y is above a rank-at-least-four closure.

If an exterior label belongs to at most one Tᵢ, designate one bucket whose index contains all such memberships (choose any if there are none). The designated bucket has size at most t−p+n, and each of the other three omits the label at the plane level and contributes at most n. Thus its R₀ count is at most
```
(t−p+n)+3n+(2t−3p+6n) = 3t−4p+10n < t−n,
```
a contradiction. So E is covered by the six rank-two intersections of two Tᵢ. This proves the exterior statement.

For the universal cap, suppose p>(3/5)t+11n/5. Since p≤2t, this implies t>(11/7)n and in particular 2p−t−3n>n. The cover-product argument also applies since p>t/2. Thus the same four exterior generators, rank-three closures and bucket estimates exist (they need only 2p−t−3n>n and p>t/2). If an exterior label belongs to at most two Tᵢ, pad its index set to exactly two, use the size bound t−p+n on these two buckets, and use at most n on each of the remaining two. This gives count at most
```
2(t−p+n)+2n+(2t−3p+6n)=4t−5p+10n<t−n.
```
Every exterior label therefore lies in at least three Tᵢ. The four intersections of three Tᵢ are distinct rank-one atoms, one for each shared basis label. They are disjoint, and disjoint from P: any nonempty intersection with P is a closed subset of the atom and would force the exterior basis label into P. Together these atoms cover E. Every member of G either wholly contains an atom or misses it, so the exterior trace of a P-container has at most 2⁴ possibilities. Thus p≤16. But n≥7 (three labels in P and four outside), and p≤2t together with the assumed lower bound forces p>16. This proves the cap.

## Consequence: at most three very long lines at superlinear family size

First consider s distinct rank-three planes which pairwise meet along closed rank-two lines (the common line may vary by pair). Let A denote the number of members containing at least one of these planes. Then
```
A ≤ (4/5)t+(s²+3s+5)n.
```
Indeed let M be the union of these planes. Every pure plane container is fixed on M: its trace on any other plane contains their rank-two intersection, so a larger trace would contain the other plane. If M≠U, any exterior y has at least t−sn occurrences among the 2t−A members outside all the plane classes. If the asserted bound failed, any one to three such labels would have at least 2A−t−3sn common residual members, greater than the universal cap (3/5)t+11n/5 and than n. Their closures therefore have rank at most two. Greedy closure yields a rank-at-most-two W covering the exterior of M. Its proper nonempty closed subsets are disjoint rank-one sets, so there are at most n+2 possible traces on that exterior. Every pure class therefore has at most n+2 members. If M=U, the pure bound is automatic. The multipane class is at most binom(s,2)n, giving A≤s(n+2)+binom(s,2)n, a contradiction to the asserted failure. The s=0 case is trivial.

Fix α>0 and n≥16/α. For a selected rank-two line H with at least αn labels and closed constituent singletons, the [uniform trace cap](frankl-height-six-exterior-five-block.md) gives t≤2.5n², and its marginal gives g(H)≥t−(5/α)n. A noncoplanar triple of such lines has total pair count at least t−(15/α)n: per member binom(z,2)≥z−1, where z counts its full marked lines. Each pair without a rank-three closure contributes at most n. The remaining distinct planes (at most three) pairwise intersect in a rank-two line. Subtract at most 3n for omitted pair classes and at most 3n for overlapping plane classes. Their union has at least t−(15/α+6)n containers, hence by the plane-union bound t≤(75/α+145)n.

If four such lines are not all in a common plane, there is a noncoplanar triple (two marked lines determine any rank-three plane containing them). If instead all four lie in a common rank-three P, a member outside the P class contains at most one of them, so
```
4t−(20/α)n ≤ 2t+3p ≤ (19/5)t+(33/5)n,
```
forcing t≤(100/α+33)n. Thus for fixed α, any sequence with t/n→∞ has at most three such lines eventually, and every such triple is coplanar. This does not control sublinear line sizes or the linear-size-family regime.

The written argument was independently audited, including the greedy closure step without matroid exchange. The [standalone Lean file](./frankl-height-six-universal-plane-full.lean) verifies the full finite-family plane cap and six-rank-two cover, including the greedy closure, atomic cover, and padded bucket counts. Its rank map is strictly inclusion-increasing and bounded by five, and the rank-three plane is assumed to have at least three points, as holds for inclusion rank. Both exact theorems use only standard Lean axioms. The long-line corollary below these two universal theorems is a written consequence, not part of this formalization. No conjecture resolution or priority claim.

The replay checks 3,373 eligible closed families, including 2,493 six-line cover instances and 1,658 atom partition instances, 17,353 exterior-label checks, 69,412 bucket checks, and 50,000 margins. Related bounded-height literature includes [Tian](https://arxiv.org/abs/2608.25147) and [the height-five proof](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/), which address different scopes. Direct Google exact-query results were inaccessible on Nov 29, 2026.
