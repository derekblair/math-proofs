# Short lines at height six without assuming any co-singletons

The [fifth-moment refinement](frankl-height-six-cuberoot-lines.md) improves the exponent below from $1/9$ to $1/3$.

For all sufficiently large $n$, a smallest counterexample to the empty-set-free strict-majority Frankl statement at height at most six has a rank-two closed complement of size at least $c n^{1/9}$, for some absolute $c>0$. Here smallest means fewest members and then fewest ground coordinates among all counterexamples of that height. There is no assumption that any specific singleton deletions are present. The result rules out the short-line geometry asymptotically, not every possible geometry or every finite ground size.

More generally, the strict size gap of [the short-line argument](frankl-height-six-short-line-gap.md) extends to every *separating* counterexample, meaning no two ground coordinates have identical occurrence sets. For absolute $c,\eta>0$ and all sufficiently large $n$, maximum rank-two line size $K\le c n^{1/9}$ forces $|F|/2\le(2-\eta)n$. This is incompatible with [the height-minimal lower bound $|F|/2\ge 2n-1$](https://arxiv.org/html/2608.25147v1#S2). Separating follows for a height-minimal counterexample by identifying equal occurrence columns; this preserves union closure, nonemptiness, height and the exact frequencies.

## Recovering the usable geometry

Let $G$ be the complement family, let $|G|=2t$, and recall that every complement frequency is at least $t$. For each $v$ define $C_v$ to be the union of members of $F$ avoiding $v$, and $P_v=U\setminus C_v$ its complement. The avoidance family is nonempty by the frequency assumption and has maximum $C_v$. Thus $P_v$ is the smallest closed complement containing $v$. It consists exactly of the coordinates $x$ dominated by $v$, here meaning that every original member containing $x$ contains $v$. Separation makes the $P_v$ pairwise distinct: equal $C_v$ give identical avoidance families, since each is a principal ideal. It also makes domination a partial order. Call a coordinate maximal if it has no strict dominator. There are at least two maxima: a unique maximum would dominate every label, and therefore belong to every nonempty member of $F$.

Every rank-one closed set $H$ is a singleton. All $P_v$ for $v\in H$ are nonempty and contained in $H$, hence equal to $H$ at rank one; distinctness gives at most one label in $H$. Thus every rank-two set is still a line with proper traces empty or singleton, each pair in one line generates it, and distinct lines meet in at most one point. Planes and the height-two and height-three container caps are unchanged.

For distinct maximal $u,v$, the $n-1$ sets $U$ and $C_x$ for $x\notin\{u,v\}$ all contain both maxima, so at least $n-1$ members of $G$ avoid both. The half-frequency inequalities imply at least as many members of $G$ contain both. A closure of rank four or higher could have at most $n-3$ containers, since it has size at least four. Thus the pair has a closure of rank at most three. It strictly contains $P_u$, since maximal $v$ is not in $P_u$. Consequently every maximal label has singleton closure of rank at most two. Every other label lies below a maximal label in the domination order and has its singleton closure properly contained in the latter's, so its singleton closure has rank one. In particular every $P_v$ has size at most $K$ (take $K\ge2$).

Let $d_x=|\{v:x\in P_v\}|$ count dominators including $x$. Double counting gives $\sum_x d_x\le nK$. For any distinct $x,y$, all but at most $d_x+d_y$ of the $C_v$ contain both $x,y$, and so does $U$. In $G$ these become both-avoiding members; half frequencies turn them into the lower bound

$$
 g(\{x,y\})\ \ge\ n+1-d_x-d_y .
$$

## Only two changes to the short-line proof

**Pair-closure counting without all singleton deletions.** At least $3n/4$ labels have $d_x\le4K$. Each pair of these labels has at least $n+1-8K$ containers, so its closure exists for large $n$. If its closure $H$ has rank at least four, the container cap $n-|H|+1$ forces $|H|\le8K$. With no large rank-three planes, every such pair therefore has closure size at most $\max(8K,T)=T$. There are $\Omega(n^2)$ such pairs. Thus the adaptive proof with no large planes still has the contradictory $O(nK^9)=o(n^2)$ pair budget. At the critical cutoff $T=\sqrt n/100$, $2t\binom T2$ is also too small to cover even the pairs of the low-domination labels.

**Clean cross pairs without all singleton deletions.** In the two-plane case the exterior argument again gives $P\cup Q=U$. Its trace count for a clean pair is unchanged. Let $E$ be the number of exact closed pairs. Even without singleton members, the empty member and exact pairs disjoint from a given pair contribute at least $E-2n+4$ avoiders. The first clean pair, with at most $n+K$ containers, yields $E\le3n+K-4$ by the half-frequency inequality. At most 25 vertices can then have exact degree at least $n/4$ for large $n$ with $K=o(n)$; at most $16K$ can have $d_x\ge n/16$. Discard all these vertices. Choose the adaptive cutoff constant large enough to ensure $T\ge2(17K+25)$; the critical cutoff also has this property. After deletion, at least $nT/6$ cross pairs remain, because the smaller side still has size at least $T/2$ and the larger at least $n/3$. The same dirty-pair budget, at most $4K^3t/T$, is smaller than $nT/6$ since $T^2>32 K^3t/n$. So a second clean pair exists with two low exact degrees and low dominator counts. The upper bound on its containers is $3n/4+(K+2)/2$, while the lower bound $n+1-d_x-d_y$ is greater than $7n/8$. Contradiction.

Everything else in the preceding size proof uses only the half-frequency inequalities, the trace sizes of rank-two lines, the container caps, and intersection closure. In particular the exterior rank induction and concentration of the plane count near $t=2n$ do not assume every singleton is present. Applying the two replacements proves the same uniform strict gap for separating families. For a smallest counterexample, this contradicts $t\ge 2n-1$ when $K\le c n^{1/9}$, as stated.

No priority claim. The open case has rank-two members of growing size. The supporting Lean files in this draft check local inequalities and the greedy closure step, not the full paper proof.

## Verification

A separate paper audit checked the two replacements and the inheritance of the earlier estimates. The deterministic replay `node frankl-height-six-short-lines-no-cosingletons-replay.js` checked 595 separating families, 1,178 instances of missing co-singletons, 27,003 pairs, 12,773 light-pair bounds, and 8,586 maximal-label pair-closure checks. One explicit rank-four fiber exercises the compression bound. Lean 4.34.1 kernel-checks the high-rank compression and cross-pair arithmetic with no `sorryAx`; it does not formalize the asymptotic proof.
