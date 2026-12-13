# Every rank-two line leaves a linear-sized exterior at height six

For n≥2,000,000, a rank-two closed complement set of size at least three in a smallest height-six counterexample to the empty-set-free strict-majority Frankl statement leaves more than n/20 exterior points. The result also holds for a counterexample of this height with every singleton deletion present, without requiring minimality in that case. For n≥100,000,000 the stronger conclusion d>n/10 follows below. These strengthen the [two-thirds-power exterior bound](frankl-height-six-line-exterior-two-thirds.md). Configurations with both a large line and a large exterior remain in scope.

The proof uses the normalization and the uniform bound from [the block-frequency lemma](frankl-height-six-block-frequency.md). In the minimum setting, point closures are distinct and points on a rank-two line of size at least three have singleton closures. Also every rank-one member is a singleton. Those facts are automatic under the all-singleton-deletions assumption. [Existing reductions in PR #147](https://github.com/derekblair/math-proofs/pull/147)

## The block family on an exterior of at most n/20

Suppose H is a rank-two line with d=n−|H|≤n/20. Write k=|H|, |G|=2t, A={X∈G:H⊆X}, R=G−A, and h=|A|. For g(S)=#{X∈G:S⊆X}, the half-frequency and trace bounds give h≥(1−1/(k−1))t and |R|≤(1+1/(k−1))t. Assume d≥1, since the full ground set is absent from G.

The uniform bound gives t≤16(B(d−1)+n), where B(m)=1+m+binom(m,2). For any y outside H, count all cross pairs H×{y}. Each such pair has at least n−2d−1 containers from half-frequency and the distinct point closures. Each R-member contains at most one H-point. Consequently

    g(H+y) ≥ n−2d−1−|R|/k
             ≥ (9/10−8/95)n−1−640/19
             > (81/100)n.

For the second inequality use |R|≤2t, B(d−1)≤d², d≤n/20, and k≥19n/20. The last inequality holds already at n=2,000,000.

Every H+y closure has rank exactly three. Any higher rank would give at most d+1 containers. Distinct such planes meet exactly in H, so they partition the exterior into b blocks and the members of A are determined by their chosen blocks. The projected block family has rank at most three with all singleton blocks. Its minimum frequency s is greater than 81n/100, and b≤n/20 ensures s≥2b. Also b≥√s≥16 by the height-three upper-fiber bound on a singleton. By the rank-three frequency inequality in the companion note, h≥s^(4/3)/2, so

    t ≥ s^(4/3)/4 > (7/40)n^(4/3) > (175/8)n > 405b.

Here (4/5)^(4/3)>7/10 and n^(1/3)>125. Every two distinct blocks occur jointly in at most b members of A. Their closure in the block family has rank at least two, so its upper fiber has height at most two and at most b members.

## At most four high-frequency blocks

Every exterior coordinate occurs in at least t members of G, and at most 2t−h of these are in R. So every block occurs in at least h−t members of A. Select any 16 blocks. Their 16 occurrence classes have union size at least 16(h−t)−120b by subtracting all pair intersections. This union is contained in A, yielding h≤16t/15+8b.

Call a block high-frequency if its A-frequency is at least 2t/9. Five such blocks would have union size at least 10t/9−10b, which exceeds 16t/15+8b because t>405b. Hence there are at most four high-frequency blocks. At least one block is low-frequency since b≥16.

## All low-frequency points fit in one small-rank closed set

Each point in a low-frequency block occurs in more than 7t/9 members of R. For any set S of up to four such points, the number of common R-containers is at least

    (1/9−3/(k−1))t > n.

The first bound is the union bound using |R|≤(1+1/(k−1))t. The strict inequality follows from k≥19n/20, coefficient greater than 1/10, and t>10n. Therefore the closure of S has rank at most three. Otherwise a rank-four-or-higher member would have at most n−3 containers by the height-two fiber bound.

Greedily choose a low-frequency point outside the current closure whenever possible. Each choice strictly raises rank, while each set of at most four choices has rank-at-most-three closure. After at most three choices, a closed set Q contains every low-frequency point. The selected generators have an R-container, which implies Q∩H has at most one point, and |Q|≤d+1.

Every A-member is now specified by its trace on Q and which high-frequency blocks it selects. The trace specifies all low-frequency points, the chosen blocks specify all remaining exterior points, and H is fixed. Fix a low-frequency point y. A trace containing y is either Q itself, the singleton {y}, or a rank-two line through y, because Q has rank at most three. The lines use disjoint sets of other points, so there are at most |Q|+1 choices for the trace. At most four high blocks give at most 16 choices for the extra data. It follows that

    g(H+y) ≤ 16(|Q|+1) ≤16(d+2)≤(4/5)n+32 < (81/100)n.

This contradicts the lower bound from the first section and proves d>n/20.

## Stronger constant: at least ten percent outside for $n\ge10^8$

Suppose instead $d\le n/10$, so $k\ge9n/10$. In this range the uniform bound can be shortened to $t\le5(B(d-1)+n)$. Indeed if not, then $k-1\ge15$ and any collection of at most four exterior points has more than
$
(4/5)\cdot5(B(d-1)+n)-4B(d-1)=4n
$
common residual containers. As in the [uniform-cap proof](frankl-height-six-block-frequency.md#a-uniform-bound-above-a-near-covering-line), a rank-at-most-three closed set $Q$ then contains the entire exterior, has an $R$-container and yields $h\le B(d+1)\le4B(d-1)$ by proper traces. But $h\ge14t/15>4B(d-1)$, a contradiction.

Since $B(d-1)\le d^2/2+1$ and $|R|\le2t$, the cross estimate becomes
$
g(H+y)\ge 4n/5-1-n/18-100/9-100/(9n)>37n/50.
$
The block partition and cubic-moment bound still apply: minimum frequency $s>37n/50>2b$, with $b\le n/10$. They give $t\ge s^{4/3}/4>n^{4/3}/8>405b$, because $n^{1/3}>460$ and $b\le n/10$. In particular $b\ge16$. Thus the same 16-block union estimate gives at most four high blocks, and the same common-container argument gives a rank-at-most-three $Q$ containing every low-frequency point with $|Q|\le d+1$.

Fix a low-frequency point $y$, in block $\ell$. A member of $A$ containing it and selecting at most one high block is specified by its trace on $Q$ and one of at most five choices (no high block or one of the four). There are at most $5(d+2)$ such members. For a member selecting at least two high blocks, choose two of them, $u,v$. In the projected block family, a closed container of $\{\ell,u,v\}$ has rank at least two. If the closure has rank three, it has only one container, and there are at most six high pairs of this kind. Otherwise it is a rank-two line through $\ell$. There are at most two distinct such lines containing two or more high blocks, because their high-label sets are disjoint. Each has at most $b$ containers. Thus
$
g(H+y)\le 5(d+2)+2b+6\le 7n/10+16<37n/50,
$
the required contradiction. The ten-percent bound uses the same hypotheses as the five-percent bound.

## Scope and verification

The proof relies on the rank-three block-frequency inequality. Its exponent is attained by the two-affine-plane local construction, but these are local families, not counterexamples. The global low-frequency trace step is additional. The calculation above is the extra global obstruction. The companion replay verifies the construction and exact numerical margins. The written proof was independently reviewed; the full proof is not formalized in Lean. The theorem does not settle general height six.


The exact replay checks the formulas on five affine orders, 2,559,930 exhaustive intersections at orders at most five, 50,000 deterministic sampled intersections at orders seven and eleven, and both sets of rational margins. Lean verifies the 16-versus-five block arithmetic and the decisive margins for the ten-percent bound with no `sorryAx`.
