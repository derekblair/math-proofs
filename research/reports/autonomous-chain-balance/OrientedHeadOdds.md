# Exact oriented rank inequalities for arbitrary exclusive heads

In addition to the universal rank-tilted moment theorem, there is a direct coefficientwise argument when the all-after event forces a to be first. It gives an explicit quantitative cost for private tail vertices preceding a, without any bound on the length or width of the tails.

Let Q be any finite poset with exactly three minima a,x,y, and put N=|Q|−1. Let A=e(Q−a) (extensions in which a is first). For k,l≥1 let B_k count extensions with exactly k elements before a, including x but not y; let C_l count the symmetric y-only event. Let D_{xy,t},D_{yx,t} count extensions with both heads before a and exactly t elements before a, distinguishing their relative order.

For each 2≤t≤N,

$$
A D_{xy,t}\ge
\sum_{k+l=t}
\binom{t-1}{l}
\frac{N!(N-t)!}{(N-k)!(N-l)!} B_k C_l ,
$$

and the analogous bound for D_{yx,t} has binomial coefficient binom(t−1,k). Here all displayed terms are nonnegative; the sum has no conditioning on any particular exterior order.

## Proof

Remove a, and write R=Q−a. A predecessor ideal I contributing to B_k contains x and not y, and excludes all successors of a. Every point of I is above x and not above y: otherwise a predecessor among the missing minima a,y would have to be present. Similarly an ideal J contributing to C_l lies in the exclusive y-branch. It follows that I,J are disjoint and have no relations between them. Their union determines them uniquely, by their exclusive minimal ancestor. Distinct pairs cannot overcount the union.

The complement upper ideals R\I and R\J have union R and intersection R\(I∪J). Apply the normalized Fishburn ideal inequality in the dual poset:

$$
\frac{e(R\setminus(I\cup J)) e(R)}{(N-t)!N!}
\ge
\frac{e(R\setminus I)e(R\setminus J)}{(N-k)!(N-l)!}.
$$

Each B_k fiber count is e(I)e(R\I), and similarly for J. In the union fiber, the two independent prefix words can be interleaved in binom(t,k) ways. Since their first elements must be x and y, respectively, exactly binom(t−1,l) interleavings put x before y, and exactly binom(t−1,k) put y before x. There are no additional prefix restrictions between the two ideals. Multiply the normalized tail inequality by the two prefix counts and the relevant interleaving count. Sum over all distinct pairs I,J. The union fibers are all distinct; any additional fibers (e.g. ideals with shared descendants of both heads) only add nonnegative contributions. This proves the coefficientwise statements.

The factorial ratio is at least one, and for k,l≥1 the two oriented binomial coefficients are respectively at least k and l (increasing the other arm length from one increases their values). Write B=ΣB_k, C=ΣC_l, B'=Σk B_k, C'=Σl C_l and D_xy,D_yx the sums over t. Then

$$
A D_{xy}\ge B'C,\qquad A D_{yx}\ge BC',\qquad
A(D_{xy}+D_{yx})\ge B'C+BC'.
$$

In particular the total odds factor is at least λ=B'/B+C'/C, the sum of the two conditional mean singleton ranks before a, if B,C>0. For k=l=1 the exact stronger coefficient is N/(N−1) in each oriented cell, recovering 2N/(N−1) for the total. The coefficients grow when either singleton contains additional tail points. For a chain headed by a plus two isolated x,y, both oriented bounds are equalities (only k=l=1 contributes).

The argument extends to any number of heads other than a when they comprise all other minima of Q: singleton predecessor ideals have mutually disjoint exclusive-minimum ancestries and no cross relations, and their union determines all constituents. Iterate normalized Fishburn on the complementary upper ideals. Replace the two-arm interleaving coefficient by the number of interleavings of all constituent words, or by the number with a specified order of first occurrences of their heads. The factorial ratio for s participating heads is N!^{s−1}(N−Σk_i)!/∏(N−k_i)!. For the two-head application the explicit oriented binomial formula above is enough; we do not claim an end-to-end formalization of the general graph/order reduction.

## Application without any tail-size restriction

Return to the two-minimum poset P and exclusive branch S from RankTiltedOdds.md. Suppose S\{b} has exactly two minimal heads x,y, and a beats each with probability strictly above 2/3. Conditional on b first, Q=P−b has exactly minima a,x,y. Use p=Pr(a first), q=Pr(b first, a second), B,C,D the corresponding unconditional masses of the b-first cells. Use B',C' for the rank-weighted counts in those same mass units (ranks in Q, not in P). Then

$$
qD\ge B'C+BC'.
$$

As before q≤p, J=p+q, B,C>2/3−J, D<J−1/3. In a hypothetical counterexample with p<1/3, this gives the quantitative necessary condition

$$
\lambda=\frac{B'}{B}+\frac{C'}{C}
<
\frac{p(2p-1/3)}{(2/3-2p)^2}.
$$

To derive it, use q≤p, J≤2p and the strict marginal bounds. More generally if λ≥L, solve (1/2)J(J−1/3)>L(2/3−J)^2. In particular if the sum of singleton-rank conditional means is at least three (one expected additional tail point in total), then p>4/15=0.26666...; at p≤4/15 the upper bound qD is at most (4/15)(3/15), whereas 3BC is strictly greater than 3(2/15)^2. The basic λ≥2 recovers the previous tail-independent 0.257095... bound.

The oriented bounds give a stronger restriction on the losing head. If x beats y with probability strictly above 2/3, then the probability of y<x includes C and D_yx, so C+D_yx<1/3. Since qD_yx≥BC', this also implies C'/C < (1/3−C)q/(BC). The analogous bound holds for the other direction. These are concrete restrictions on the amount of a private tail that can precede a. They do not rule out all long tails, nor do they establish the full conjecture.

## Checks

OrientedHeadCutoffArithmetic.lean kernel-checks exact combination of the two oriented inequalities and the rational 4/15 head threshold (standard propext/Quot.sound only). oriented-head-odds-replay.cjs tests 2,800 seeded posets with exactly three minima, 11 sharp chain instances, and 3,500 additional two-minimum graphs with arbitrary tails, for 78,028 coefficient inequalities, 12,622 oriented aggregate inequalities, 6,311 combined scalar checks and 80 minority/head-direction cases. The sample has no head-direction case with λ≥3, so the 4/15 result rests on the proof and kernel arithmetic, not a claimed nonvacuous random witness. The written combinatorial inequalities rely on classical normalized Fishburn (credited in RankTiltedOdds.md). No priority or full 1/3–2/3 solution claim.
