# Finite reduction for the empty-set-free height-six Frankl problem

If an empty-set-free height-at-most-six family without a strict-majority element exists, a smallest such family has ground size n<10^24. This reduces the problem to finitely many ground sizes. No enumeration of that range is supplied. The proof uses the existing 40n family-size result for n≥64,000,000 and the minimum-counterexample normalization. [40n family-size theorem](frankl-height-six-linear-20.md) [Tian, Proposition 2.5](https://arxiv.org/html/2608.25147v1#S2)

## Normalization and two-point counts

Let G be the intersection-closed ground complement of a minimum-size counterexample, minimizing ground size among ties. It contains ∅ but not U, has rank at most five, and each point belongs to at least t of its 2t members. The smallest-counterexample bounds give 2n−1≤t≤20n when n≥64,000,000. Separation gives distinct point closures and singleton rank-one members. Every point closure has at most two labels, as proved in the draft's minimum near-cover normalization. Its rank bound gives rank at most two for every point closure, with singleton closures for dominated labels. Deleting x creates a collision by minimality, since an injective projection preserves the family size, half frequencies, exclusion of U and the rank bound. Intersecting the lower member of a collision with cl(x) makes cl(x)−{x} closed. If this had two points, one of their closed singletons would yield a three-step chain from ∅ to cl(x), contrary to rank at most two. [Minimum near-cover normalization](frankl-height-six-rank-two-near-cover.md)

Put p(x)=#{z:x∈cl(z)}. For any x≠z at least n+1−p(x)−p(z) distinct closed sets avoid both, by using ∅ and the n distinct point closures. Half frequency therefore gives at least this many joint containers. If y is any point, either p(y)=1, or y∈cl(z) for some z≠y. In the latter case cl(z)={z,y}, so p(z)=1: any other point closure containing z would also contain cl(z) and have to equal it. Thus for any closed S missing y, we can choose a point z outside S with p(z)=1 and cl(z) containing y. This transfers a frequency lower bound for z to y.

## Every rank-two line has size at most 70,000√n

Let H be a rank-two line of size k>70,000√n, and let A be its h container members. The known normalization makes all points of H singleton-closed. Every member outside A has at most one H point. Also ∑_{x∈H}p(x)≤n, since each point closure contains at most one H point. For each exterior y use the transferred witness z above and sum the two-point count over all x∈H. Then
```
g(H+y) ≥ g(H+z) ≥ n−(n+|G∖A|)/k ≥ n−41n/k.
```
This exceeds n−k, so every H+y has rank-three closure: a rank-four or higher closed member W has at most n−|W|+1 containers. The reason is that distinct strict containers have disjoint nonempty differences over W. The rank-three closures of H+y partition U∖H into whole blocks, since two such closures intersect precisely in H. Project A to these b≤n−k blocks. This gives an intersection-closed family D of rank at most three with ∅ and all b singleton blocks, h≤40n members, and every block of frequency at least s=n−41n/k>0.99n.

Each rank-two block line L has at most b containers and all its proper closed traces have size at most one. Point incidence over its points gives |L|(s−b)≤h. Hence the intersection of any two distinct D members has at most 41n/k points. Indeed its rank is at most two, and s−b≥k−41n/k≥40k/41. Count triples (block, unordered pair of distinct members containing it). This gives b·s(s−1)≤h(h−1)·41n/k, so b≤41³n/k, since s−1>0.989n and 40/0.989<41. The singleton upper fiber has rank at most two on b−1 free points, hence size at most 1+(b−1)+binom(b−1,2)≤b² by the rank or VC bound. It follows that b≥√s>0.99√n, so k<(41³/0.99)√n<70,000√n. Contradiction.

## The ground is almost covered by at most two large planes

Now suppose n≥10^24. Set K=70,000√n, T=n/200 and δ=1/40,000. Call a rank-three closed set large if its size is at least T. Distinct rank-three planes meet in a closed set of rank at most two, hence of size at most K≤n/10,000,000. All proper traces on a large P have size at most K. By summing the point marginals on P, g(P)≥(1−δ)t, since K/(T−K)<δ.

There are m≤399 large planes. In fact a selection of 400 would have union size at least 400T−binom(400,2)K>n. Let E be the set of points outside all large planes, and e=|E|. Every closed member of rank at most three meets E in at most T points. For any fixed closed X with proper closed traces on X meeting E in at most b points, summing the marginals over X∩E gives
```
|X∩E|t ≤ |X∩E|g(X)+b(2t−g(X)).
```
For rank at least four, g(X)≤n−3<t/2. So the bound on proper traces multiplies by at most three. Applying this at ranks four and five shows all members meet E in at most 9T points, and e≤18T=0.09n by half frequency. In particular m≥1.

For m≥3 let Z(X) count the large planes contained in X. If S=∑ Z(X), Cauchy–Schwarz gives ∑ binom(Z(X),2)≥S²/(4t)−S/2, an increasing function for S≥t. Using S≥m(1−δ)t then gives
```
Σ_{i<j}g(P_i ∪ P_j) = Σ_X binom(Z(X),2)
  ≥ t [m²(1−δ)²/4−m(1−δ)/2]
  ≥ n m(m−2)/2−nm/80.
```
The last inequality uses t≥(2−10^−6)n, m≤399 and δ≤1/40,000. On the other hand a joint container count is at most n−|P_i∪P_j|+1, since any such closure has rank at least four. The sum of plane sizes is at least n−e; hence the joint sum is at most
```
n(m−1)(m−2)/2 + (m−1)e + binom(m,2)(K+1).
```
Subtracting, the nominal gap is n(m−2)/2≥nm/6. The error terms together are less than 0.104nm, using e≤0.09n and K+1≤n/5,000,000. Thus m≥3 is impossible.

## One and two large planes both contradict the point marginals

If there is one large plane P, then |P|≥0.91n. Choose y outside P, which exists since U is absent, and take a transferred witness z outside P with p(z)=1 and y∈cl(z). Since ∑_{x∈P}p(x)≤2n, sum the two-point counts over x∈P. Proper P traces have size at most K, so
```
g(P+z) ≥ n−(2n+40nK)/|P| > 0.99n.
```
Its rank-four-or-higher closure has at most n−|P|≤0.09n containers, a contradiction.

If there are two large planes P,Q, their joint count is at most e+1, where e=n−|P∪Q|. Thus at most 2δt+e+1 members contain neither. For any y outside both, upper bounds for its occurrences with P and with Q are n−|P| and n−|Q|. Its total frequency is at most
```
2n−|P|−|Q|+2δt+e+1 ≤ n+2e+2δt+1 < 2n−1≤t.
```
Hence P∪Q=U. Now intersecting an ordered choice of one P-container and one Q-container is injective, since each is recovered from its trace on the other plane and its own known full plane. Therefore g(P)g(Q)≤2t, contrary to both counts being at least (1−δ)t and t≥2n−1.

All cases contradict n≥10^24. This proof uses the published draft's written 40n theorem, the standard rank upper-fiber size bound and the stated minimum-counterexample normalization. The replay checks all exact integer margins, 22,417 transferred witnesses, 457,351 local fiber implications, 5,042 block-projection intersections and 46,257 pair-plane capacities across 2,360 intersection-closed fixtures. The fixture checks do not exhaust counterexamples. The written argument and replay were independently audited. The [scalar Lean file](frankl-height-six-finite-reduction-audit.lean) verifies the key exact thresholds. The [point-witness Lean file](frankl-height-six-finite-reduction-point-witness.lean) verifies the projection/deletion dichotomy under the explicit normalized-minimum assumptions, point-closure size consequences under the stated rank assumptions, witness transfer, pair counts, and the rank-two seeded incidence bound. It does not formalize the entire minimum-counterexample translation or the finite reduction. The full finite height-six case remains open.

Primary literature recheck, Nov 29, 2026: Tian’s Proposition 2.5 is stated for any height-minimal counterexample and is applied here at height six; [the subsequent height-five proof](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/) addresses a smaller height bound. Direct Google exact-query access was unavailable. No priority claim.

**Sharpening:** [the companion cutoff proof](frankl-height-six-finite-tighter.md) improves 10^24 to 3×10^15, without enumerating the remaining finite range.
