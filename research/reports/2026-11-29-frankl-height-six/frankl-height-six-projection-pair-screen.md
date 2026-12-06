# Pair closures screen coordinate projections in Frankl counterexamples

Let F be a finite union-closed family of nonempty sets on U, G its intersection-closed complement family, and p,q distinct coordinates. If any G-member contains both, let P_{pq} be the intersection of all those members. Define a p-match in G as X∈G with p∈X and X−{p}∈G. The following equivalence holds without height assumptions.

    A p-match contains q if and only if P_{pq} exists and P_{pq}−{p} belongs to G.

To prove necessity, a match X containing q contains P_{pq}. Intersect X−{p} with P_{pq}. For sufficiency, use X=P_{pq}. Consequently the union of the upper members of p-matches, with p removed, is exactly the set of q passing the pair-closure condition. This is a local geometric test for the support of matching counts, independent of their multiplicities.

## Which coordinates can gain a majority after projection

Suppose F is a counterexample of minimum family size and then minimum ground size among all families with height at most h. Let |G|=2t and let g(q)≥t be a complement frequency. No singleton {p} can belong to F, since union with it injects F-members avoiding p into those containing p, with {p} itself an additional one. The p-projection therefore preserves absence of ∅. It preserves union closure and cannot increase height, because a strict projected chain lifts by successively taking cumulative unions of preimages. It also decreases ground size by one. Hence even if the projection collapses no pairs, it must have a strict-majority coordinate by lexicographic minimality.

Write m(p) for the number of p-matches in G and m(p,q) for the number of these containing q. The projected complement family has 2t−m(p) members and q-frequency g(q)−m(p,q). Thus q becomes a strict-majority element of projected F exactly when

    2m(p,q)−m(p) > 2(g(q)−t).

This is the complement form of the standard matching-count identity. In particular every p needs an allowed q, and the pair-closure test can exclude impossible endpoints before counting anything. When all singleton deletions are present, {p} gives one match missing every q, so m(p)≥3. Also m(p)≥1+deg_exact(p), since every exact pair involving p gives a match. [Tian, §6](https://arxiv.org/html/2608.25147v1#S6)

## Consequences when all singleton deletions are present at height six

For a minimum counterexample, every pair closure has rank two or three by the known height-six avoidance argument. Rank counts strict inclusions starting at ∅. A rank-two closed set is a line, with only singletons and ∅ as proper closed subsets. For a rank-two pair closure, the deletion test succeeds if and only if it is the exact pair. Thus a long line excludes rescue between all its points in either direction. In particular a pure rank-two geometry with no exact pair incident to some point cannot occur in a minimum counterexample. This includes the Steiner-triple closure geometry at all ground sizes as a restriction on minimum counterexamples.

A rank-three pair closure can support p only if P_{pq}−{p} is a rank-two line. If |P_{pq}|≥4, there is at most one such point p in the closure. Otherwise two different rank-two lines would intersect in |P_{pq}|−2≥2 points. With no exact pairs, every allowed direction comes from a plane of size at least four and points outward from its unique point whose removal leaves a line. Since every coordinate must have an outgoing direction, this directed graph contains a cycle of length at least three. It also needs at least n distinct rank-three pair closures. A local three-cycle is possible for an intersection-closed family satisfying the support geometry alone. The replay includes this example, so cycle existence is a necessary filter rather than a contradiction.

More generally there are at least as many rank-three pair closures as coordinates incident to no exact pair. Such a coordinate needs a rank-three closure from some allowed outgoing direction. A closure of size at least four has at most one supporting deletion point. In a rank-three closure of size three, two such deletion points would force an exact pair incident to each of them, also impossible for two coordinates of exact degree zero. This bound combines with the existing O(1) plane estimate when t=O(n²) and there are quadratically many exact pairs.

The successful candidates satisfy additional capacity constraints. For a candidate q, m(p,q) is at most the number of members containing its closure, so that capacity must exceed m(p)/2+g(q)−t. If q and r are successful and their closures are distinct rank-three planes, their matching supports each exceed half of the common universe of p-matches. Their intersection contains more than (g(q)−t)+(g(r)−t) members, yet it has at most n−3 members by the joint-plane capacity. Thus the sum of their two deficits is strictly below n−3. If m(p)>6(n−3), at most two different rank-three planes can support successful candidates for p. Otherwise choose three witnesses attached to distinct planes. The union of their three matching supports is larger than (3/2)m(p)−3(n−3)>m(p), a contradiction. These capacity bounds do not require near-pencil planes of uniform size.

## Replay and scope

The independent projection replay enumerated 2,320 intersection-closed families through four coordinates and 900 seeded larger families. Across 81,484 ordered pairs it compared the exact Boolean support condition, the projected size and the projected frequency identity. There are separate Fano-line and directed three-cycle fixtures. See frankl-height-six-projection-pair-screen-replay.js. The support equivalence is general, while the line and plane classifications use the stated all-singleton-deletions and height-six assumptions. These are written restrictions on hypothetical minimum counterexamples and await independent review and full Lean verification.

## Directed packing refinement in the no-exact-pair regime
Fix a supported direction p→q where p has no incident exact pair, with plane P and closed base L=P−{p}. Every r∈L also has pair closure cl(p,r)=P: a proper closure containing p and r would be a rank-two line, intersecting L in at most one point and thus equal to the forbidden exact pair {p,r}. Accordingly P has L as its only rank-two line. In the no-exact-pair case this gives outdegree at least three at each coordinate. The support digraph has no bidirected edges (a pair has just one closure and it has at most one apex).

Choose one such base L_p for every p. The apex/base pairs {p,r} for r∈L_p are distinct, because they are directed arcs with no reverse. They are also disjoint from all pairs within the distinct bases, which generate rank-two closures rather than planes. Distinct bases meet in at most one point. Consequently \(3n+3b\le \binom n2\), where b is the number of distinct chosen bases. In fact b≥3: one base cannot serve its own points; with two bases, an intersecting point could choose neither, and if the bases are disjoint then every point of either base must choose the other, causing bidirected pairs. Hence this topology forces n≥9. These are structural necessities, not a contradiction for unbounded n or a complete formalization.
