# Dense exact pair deletions force a majority at height six

Let F be a nonempty union-closed family of nonempty sets on n≥2,000 ground coordinates, with inclusion height at most six. If at most 61n²/500 of the exact two-element deletions of its maximum are missing from F, then some element belongs to strictly more than half its members. This applies without minimum-counterexample hypotheses and without assuming singleton deletions. In particular a height-six counterexample on n≥2,000 must omit more than 24.4% of all exact pairs. This extends the earlier exact-pair clique result to density. [Height-three size bound, Lemma 4.1 in Math-7809](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/#manuscript)

## Shallow members and the fourth moment

Use G={U−A : A∈F}, an intersection-closed family containing ∅ and excluding U. Let e be its number of exact pairs, b=binom(n,2)−e its number of missing pairs, s its number of singletons, and S=1+s+e its number of members of size at most two. Assume for contradiction that all elements belong to at most half of F. Write |G|=2t, allowing t to be a half-integer. Every coordinate occurs in at least t of G and in at most n shallow members, so t≥S−n. Put A=S−2n, y=t−(S−n)≥0 and D=2t−S=A+2y. Then A≥(1/2−b/n²)n²−3n, hence positive in the stated range.

The deep members have total size at least nt−s−2e≥n(t−n)=n(A+y). Their average size is at least a=n(A+y)/D. Set u=a/n∈(1/2,1] and note D(2u−1)=A. Put λ=(1−2/n)(1−4/n)(1−6/n). Let M count incidences of four-subsets in the deep members. The continuous function equal to zero on [0,3] and to z(z−1)(z−2)(z−3)/24 on [3,∞) is convex and nondecreasing. Jensen and a≥n/2 give M≥D n⁴ λ u⁴/24.

## Quadruples with zero or one usable pair

An exact pair is usable here if at least one of its endpoints is also a present singleton in G. Any exact pair with an incident second exact pair at one endpoint is usable, by intersection. The discarded exact pairs are thus disjoint isolated edges of the exact-pair graph, at most n/2. The graph of pairs that are not usable has b'≤b+n/2 edges. Write β=b'/n².

A four-set is inactive if none of its pairs is usable. It has three perfect matchings of nonusable pairs. Each unordered pair of disjoint nonusable edges specifies a unique four-set, so the total number of inactive four-sets is at most binom(b',2)/3≤b'²/6. A four-set with exactly one usable edge has two perfect matchings made of nonusable edges, so the number of these four-sets is at most binom(b',2)/2≤b'²/4.

Let M_good count incidences from the other four-sets. Since each inactive four-set occurs in at most D deep members,

    M_good ≥ D n⁴ (λu⁴−4β²)/24.                      (1)

## Charge all other quadruples to their triple closures

Say an active triple or four-set contains a usable pair. When it has a container in G, its closure is the intersection of all containers. That closure has rank at least three, because there is a strict chain from ∅ to the corresponding singleton, exact pair and closure. For a rank-three member P, every active triple contained in P therefore has closure P. It follows that their counts g(P) sum to at most binom(n,3).

Write k=|P| and q(P) for the active four-sets contained in P. Each has closure P. Write q1(P) for those with exactly one usable pair. Every active four-set has at least three active triples if it contains two or more usable edges, and has precisely two if it has one usable edge. Counting extensions of active triples within P yields 3q(P) ≤ (k−3)g(P)+q1(P). The q1(P) sum is at most b'²/4 because each such four-set has a unique closure.

The number of G-members above P is at most B(n−k), where B(m)=1+m+binom(m,2). This follows from the height-three size bound in the complemented principal downset. Quadruples whose closure has rank at least four have at most n−3 containers because the complemented principal downset has height at most two and universe at most n−4. A four-set with no container contributes zero.

For k≥4, B(n−k)≤(n−k+1)^2/2≤n²/2. Putting x=k−3 and L=n−2 gives (k−3)B(n−k)≤x(L−x)^2/2≤2(n−2)^3/27. The last inequality follows from 4L³−27x(L−x)^2=(L−3x)^2(4L−3x). Thus the upper bound is

    M_good ≤ binom(n,4)(n−3)
             + binom(n,3)·2(n−2)^3/81
             + n²b'²/24
           ≤ n⁶/24 · (1/n+8/81+β²).                  (2)

The final term comes from the one-usable-edge correction to the triple charge. With all other four-sets, each rank-three incidence uses at least three of its triples.

## An exact rational separation

For x=107/200, convexity gives u⁴≥2x³(2u−1)+x³(2−3x). If b≤61n²/500 and n≥2,000, then λ≥497/500, β≤489/4000 and A/n²≥753/2000. The following two strict comparisons are rational identities by cross multiplication.

    (497/500)x³(2−3x) > 4(489/4000)^2,
    (753/2000)(497/500)2x³ > 8/81+(489/4000)^2+1/2000.

The first comparison absorbs the inactive-quadruple penalty in (1). Using D(2u−1)=A, (1) gives M_good≥n⁶/24 · (A/n²)λ2x³. The second comparison makes this strictly larger than (2). This is a contradiction.

Also, in the graph of exact missing pairs in any such counterexample there is a nonempty induced subgraph of minimum degree greater than 61n/500. If repeated deletion of vertices of degree at most 61n/500 removed every vertex, at most 61n²/500 original edges would be charged along the deletion sequence.

## Verification and scope

The replay at frankl-height-six-dense-pairs-replay.js checks the rank and fiber cap, triple charge, both missing-pair perfect-matching bounds and final rational inequalities. It tested 1,300 generated families, 68,559 active quadruple fibers, 8,346 fibers with one usable edge, 32,042 inactive four-sets, and 11 discarded isolated exact pairs. The paper argument closes the stated density regime. General height six, complete Lean verification and live Google priority review remain outstanding.

## Refinement: one shared disjoint-edge budget
The zero/one cases draw on the same pool of unordered disjoint pairs of nonusable edges. If I,J count the inactive and one-usable-pair four-sets, respectively, then 3I+2J ≤ binom(b′,2). The whole fourth moment satisfies
M ≤ B₀ + D I + (n²/6) J, 
where B₀ = binom(n,4)(n−3) + binom(n,3)·2(n−2)^3/81 ≤ (n⁶/24)(1/n+8/81). This is the original upper bound keeping the two exceptional costs unrounded. Since D≥A≥n²/4 on the regimes below, D I+(n²/6)J ≤ (D/3)(3I+2J) ≤ D b′²/6. Thus the lower comparison is unchanged but the separate β² term is removed from the right-side baseline coefficient. It is sufficient to choose a rational x with λ x³(2−3x)>4β² and (A/n²)λ2x³>1/n+8/81. The quartic tangent u⁴≥2x³(2u−1)+x³(2−3x) follows from (u−x)²(u²+2ux+3x²)≥0, and D(2u−1)=A.
For n≥N and b≤cn² use A/n²≥1/2−c−5/(2N), β≤c+1/(2N), λ≥1−12/N (expanding a product of factors in [0,1] or inducting). The rational choices (N,c,x) are (600,61/500,1033/2000), (2000,31/250,5111/10000), (5000,249/2000,5097/10000), and (100000,78/625,5089/10000). Thus the original 24.4% regime already works at n≥600, the n≥2000 bound improves to 24.8%, and a counterexample on n≥100000 must miss strictly more than 24.96% of exact pairs. The minimum-degree induced missing-pair subgraph improves to >cn in each regime by the same deletion argument. This is a paper proof for the whole density branch, not a solution of height six.
Lean 4.34.1 checked the joint penalty inequality, quartic tangent, and all four rational margin claims (standard three axioms only). The modified exact JS replay asserts the shared budget on 1,300 generated families with the listed counts and was independently rerun. Files: frankl-height-six-shared-pair-budget.lean and frankl-height-six-shared-pair-budget-replay.js. Lean does not formalize the global counts or Jensen. No priority claim, no public write.
