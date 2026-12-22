# A near-covering line forces order n^(4/3) members

Let F be a smallest height-six counterexample to the empty-set-free strict-majority form of Frankl on n≥1,000 points. Let G be its intersection-closed complement family and |G|=2t. Suppose G has a rank-two closed set H of size at least 99n/100. Then

    t ≥ (1/4)(n/2)^(4/3).

The same applies without minimality to a counterexample that contains all singleton deletions. This gives a superlinear family-size lower bound in the near-covering-line regime. It complements the upper bound for the short-line regime. It does not change the previously published n^(2/3) exterior exponent or settle height six. The local frequency exponent 4/3 used in the proof is sharp, via the two-affine-plane construction below.

Use the established height-six normalization in the minimum case: distinct point closures, every rank-one member a singleton, and point closures of size at most two. In particular each point of a rank-two line of size at least three has a singleton closure. The published line exterior argument derives the cross-pair lower bound used here. [Current height-six proof packet](https://github.com/derekblair/math-proofs/pull/147) [Tian’s minimal-counterexample setup](https://arxiv.org/html/2608.25147v1#S2)

## A uniform bound above a near-covering line

Put k=|H| and d=n−k≥1, and let B(m)=1+m+binom(m,2) for m≥0. Write A for G-members containing H, R for the rest, and h=|A|. The trace on H of any R-member has size at most one. By half-frequency, h≥(1−1/(k−1))t and |R|≤(1+1/(k−1))t.

For any outside point y, at most B(d−1) members of A contain y. Indeed H+y forces rank at least three and uses all H points and y. The upper fiber complements to a union-closed family of height at most three on at most d−1 free points. The bound B is the standard height-three size estimate. [Height-three size bound, Lemma 4.1](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/#manuscript)

The uniform upper bound is t≤16(B(d−1)+n) when k≥7. Suppose otherwise. Each outside point occurs in at least t−B(d−1) members of R. By the union bound, any one to four outside points have at least

    (1−3/(k−1))t−4B(d−1) > n

common R-members. The smallest closed container of such a subset must have rank at most three. A rank-four-or-higher member has at most n−3 containers by the height-two upper-fiber bound. Greedily adding an outside point beyond the current closure increases rank strictly, so after at most three steps a rank-at-most-three set Q contains every outside point. The selected generators have an R-container, hence Q∩H has size at most one and |Q|≤d+1.

Since H∪Q=U, every A-member is determined by its intersection with Q. This intersection is a proper closed subset of Q, hence has rank at most two. Rank-one subsets are singletons. Rank-two subsets pack pairs, because two distinct rank-two members meet in a closed set of rank at most one. Thus h≤B(d+1)≤4B(d−1). This contradicts h≥(1−1/(k−1))t and the assumed lower bound on t.

## Project the members above H onto exterior blocks

A ground point is in at most d+1 distinct point closures because the k points of H have singleton closures. Since each ground point has frequency at least t in G, each cross pair x∈H, y outside H has at least n−2d−1 containers. Count the empty set and all point closures avoiding both, then use the two marginals to transfer the avoidance lower bound to the joint count.

Each R-member contains at most one point of H, so summing these cross-pair counts over x∈H gives

    g(H+y) ≥ n−2d−1−|R|/k.

Here g(S) denotes the number of closed sets containing S. With d≤n/100 and n≥1,000 the uniform upper bound above and |R|≤2t give g(H+y)≥n/2. For example B(d−1)≤d² gives |R|/k≤(32/0.99)(d²/n+1)≤(32/0.99)(n/10,000+1), which suffices. A rank-four-or-higher closure of H+y has at most d+1 containers, below n/2. So the closure of H+y has rank exactly three.

Distinct such rank-three closures intersect at H. Their nonempty differences from H partition the exterior into b≤d blocks. Every A-member consists of H and a union of whole exterior blocks. Restricting to the blocks gives an inclusion-isomorphic intersection-closed family D on b points, with ∅ and all singletons, rank at most three, h members, and minimum point frequency s≥n/2≥2b. This block partition works as well for any sequence d=o(n). Along such a sequence the quantitative lower bound above gives s≥(1−o(1))n.

## A sharp rank-three frequency inequality

For any intersection-closed family D as just described, with rank at most three, h members and minimum point frequency s≥2b, one has h≥s^(4/3)/4.

For a rank-two line L of size k, let g(L) be its number of containers. Its proper closed traces have size at most one. Also g(L)≤b by the height-two upper-fiber bound. Counting incidences from points of L gives k s≤k g(L)+h−g(L), hence k≤h/(s−b)≤2h/s. Distinct lines meet in at most one point.

If h>bs/4, the result follows from b≥√s: the upper fiber of any singleton has height at most three and cardinality at most B(b−1)≤b². Otherwise the mean member size is at least bs/h≥4. Jensen applied to the convex extension of binom(z,3), zero up to z=2 and polynomial thereafter, shows

    sum over X of binom(|X|,3) ≥ b³s³/(16h²).

Each triple not contained in a line occurs in at most one member because its closure has rank three, the top allowed rank. Every other triple lies in one line and occurs in at most b members. Since lines pack pairs and their lengths are at most 2h/s, the cubic moment is at most

    binom(b,3)+b sum over lines L of binom(|L|,3)
      ≤ b³(1+2h/s)/6 ≤ b³h/(2s).

The final inequality uses h≥s. Thus h³≥s⁴/8 in the second case. In the first case h>bs/4≥s^(3/2)/4. Consequently h≥s^(4/3)/4 always, and h≥s^(4/3)/2 when s≥64. In the exterior block application, s≥n/2≥500 and h≤2t, giving the claimed constant for t.

## The local exponent is attained

Take disjoint A and B, each an affine plane of prime order q with q² points and q(q+1) affine lines. Include ∅, every singleton, every affine line contained in a part, and every exact cross pair. Include also every set L+x with L an affine line in one part and x a point in the other.

This family is closed under intersections. Two affine lines in one part meet in at most one point unless they coincide. Two extended lines with their lines in the same part intersect in a line, a cross pair or a smaller listed set. Extended lines based in opposite parts intersect in at most one point in each part. All remaining intersections are immediate from these same cases. The rank is three, with extended lines above the rank-two affine lines and cross pairs. Direct counting gives

    b = 2q²,
    h = 3q⁴+2q³+4q²+2q+1,
    s = q³+3q²+2q+2   at every point.

Thus h=Θ(s^(4/3)) with s/b→∞, and the exponent 4/3 cannot be increased using only the local rank and frequency hypotheses. These local examples are not claimed to extend to global Frankl counterexamples. The replay frankl-height-six-linear-exterior-replay.js verified formulas for q=2,3,5,7,11, with exhaustive intersection and rank-label checks for q≤5 and 25,000 intersection samples each for q=7,11. The proof and construction were independently audited. The affine examples are auxiliary, not global Frankl counterexamples.
