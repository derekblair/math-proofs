# A rank-two line must leave more than 5n/32 points outside

In a smallest empty-set-free height-six Frankl counterexample on n≥64,000,000 points, a rank-two closed complement set of size at least three must leave more than 5n/32 points outside. More generally, as in the [twelve-percent formulation](frankl-height-six-twelve-percent-exterior.md), the bound only needs closed singleton constituents on the line in an intersection-closed family of rank at most five with ∅ present, U absent, and every point frequency at least half. Asymptotically any fixed exterior fraction below (7−√33)/8≈0.15693 is excluded. This strengthens the twelve-percent conclusion in draft PR #147. The argument keeps the existing block-frequency and low-point closure steps, then counts zero-high and positive-high members separately. [Current Frankl draft](https://github.com/derekblair/math-proofs/pull/147)

Let H be the rank-two line, k=|H|, d=n−k, G the complement family and |G|=2t. Write A for the members containing H, h=|A|, and R for the remaining members. All H points have singleton closures under the existing minimum-counterexample normalization. Each point of G occurs in at least t members, and every proper trace on H has size at most one. Thus h≥(1−1/(k−1))t and |R|≤(1+1/(k−1))t. Write B(m)=1+m+binom(m,2). The height-three upper-fiber bound B is the same as in the prior proof. [Height-three size bound, Lemma 4.1](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/#manuscript)

## Prepare the block argument

Assume d≤5n/32. The uniform trace proof of [the earlier exterior proof](frankl-height-six-twelve-percent-exterior.md) gives the slightly sharper t≤(401/100)(B(d−1)+n). Indeed, for k≥2,000, if t exceeded that bound then every set of at most four exterior points would have more than

    (1996/1999)(401/100)(B(d−1)+n)−4B(d−1) > n

common R-containers, because each exterior point occurs in at most B(d−1) members above H. Greedy rank growth would place the exterior in a rank-at-most-three closed set Q with |Q|≤d+1. Intersecting H-containers with Q gives injective proper traces, all of rank at most two. They number at most B(d+1)≤4B(d−1), incompatible with h≥(1−1/(k−1))t.

If x∈H and y is outside, ∅ and the k−1 other H singletons all avoid x,y. The half-frequency marginals imply at least k joint containers. Sum over x and use the trace cap of one in R to obtain g(H+y)≥k−|R|/k. Let c=(1001/1000)(401/100)(32/27). Since k≥27n/32, |R|≤(1001/1000)t, and B(d−1)≤d²/2+1,

    g(H+y) ≥ [27/32−c(5/32)²/2]n−c(1+1/n) > 25n/32+1.

The last inequality holds at n=64,000,000 and the normalized loss decreases with n. Rank-four-or-higher closures of H+y have only d+1 containers, so H+y generates a rank-three set. These rank-three closures partition the exterior into b≤d blocks by their differences from H, and each A-member is determined by the blocks it selects.

The block family has rank at most three and contains all singleton blocks. Minimum block frequency s>25n/32 is greater than 2b. Its singleton upper-fiber bound gives b≥√s≥16. The earlier sharp frequency inequality gives h≥s^(4/3)/2, so t≥h/2>n^(4/3)/6≥(400/6)n>405b. We use (25/32)^4>(2/3)^3 here. See the [rank-three cubic moment bound](frankl-height-six-block-frequency.md).

Each distinct block pair has at most b joint containers in the block family because its closure has rank at least two. Every block has A-frequency at least h−t. Inclusion-exclusion on 16 blocks gives h≤16t/15+8b, and five blocks of frequency ≥2t/9 would have union at least 10t/9−10b>h. Call blocks of frequency at least 2t/9 high, so their number r is at most four. Every other exterior point appears in more than 7t/9 members of R. Any one to four such points have more than (1/9−3/(k−1))t>n common R-containers. They therefore have rank-at-most-three closures. Greedily adding points beyond the current closure gives one closed set Q containing all low-frequency exterior points, of rank at most three with |Q∩H|≤1. At least one low block exists since b≥16.

## Count a fixed low block without multiplying choices

Fix a low block J and a point y∈J. For A-members containing J and any high block, use the joint-container bound directly on (J,high block). Taking the union of these r classes gives at most rb members. This counts every A-member that selects at least one high block.

For members containing J and selecting zero high blocks, their trace on Q determines the entire member: Q contains every low block, the exterior contains only low blocks in the member, and H is fixed. If there is at least one such member, let L be the closure of J together with H∩Q, which exists inside Q and lies in all its traces. All strict intermediate traces between nonempty L and Q have rank at most two. They are pairwise incomparable and any two intersect in exactly L, or their common intersection would give a strict four-step chain up to Q. Each strict intermediate trace selects a low block other than J not wholly contained in L: otherwise its trace would be fixed by L, since its H part is fixed and no highs are selected. Two distinct intermediate traces cannot select the same such block because each would then contain the whole block and so would their intersection L. Thus at most b−r−1 intermediate traces, plus at most one each for L and Q. If L=Q there is just the one possible trace. In all cases the zero-high count is at most b−r+1. Combining,

    g(H+y) ≤ rb+(b−r)+1 ≤ 5b+1 ≤ 25n/32+1.

This contradicts the lower bound. If L has rank at least two, there is at most one proper trace (L) and at most one full trace (Q), giving the stronger g(H+y)≤rb+2≤4b+2. In particular, rank(L)≥2 if Q meets H, because the H-point is a closed singleton and J is nonempty exterior. Also rank(L)≥2 if J is nonsingleton and every rank-one closed set is a singleton, as in the separating minimum-counterexample or all-singleton-deletions case. A nonsingleton J alone does not imply this in the more general formulation with possible exterior atoms of size greater than one.

## Asymptotic and structural form

For any fixed exterior fraction δ≤1/4, the same uniform proof gives t≤(4+o(1))(B(d−1)+n) when d≤δn, with |R|≤(1+o(1))t. Thus the minimum block frequency s is at least [1−δ−2δ²/(1−δ)−o(1)]n. On the range δ≤1/4 this still exceeds 2b for sufficiently large n, so the same moment and four-high arguments apply. Combining with s≤5b+1 shows that b/n≥[1−δ−2δ²/(1−δ)−o(1)]/5. It excludes δ<(7−√33)/8 by solving 1−7δ+4δ²>0.

If a low block has rank at least two in the sense above, or if Q meets H, the improved 4b+2 bound excludes any fixed δ<1−√(2/3)≈0.18350 by solving 1−6δ+3δ²>0. Therefore below that larger fraction, the low-point closure must be disjoint from H and every low block must lie in a rank-one closed set. In the normalized minimum-counterexample and all-singleton cases the low blocks are therefore singletons. This is conditional structural information, not a global 18% exterior theorem.

## Verification

The accompanying Node replay checks the exact rational margins and independently verifies the zero-high and positive-high counts on 854 generated closed families, including 1,681 fixed low-block fibers, 493 where Q meets H and 286 with a nonsingleton low block. The paper proof, including the closure correction for exterior atoms, was independently audited. Lean checks the cap constants, closing union comparison and exact finite frequency and growth margins, not the full geometry or asymptotics. The general height-six case remains open.
