# One or two rank-two lines cannot nearly cover a minimum height-six counterexample

The [block second-moment refinement](frankl-height-six-line-exterior-two-thirds.md) strengthens the single-line estimate below to more than $n^{2/3}/100$ when $n\ge1000$.

Fix $\gamma<1$. For sufficiently large $n$, in a smallest counterexample to the strict-majority Frankl statement for an empty-set-free family of height at most six, two distinct rank-two closed complement sets of sizes at least three cannot cover all but at most $\gamma\sqrt n$ coordinates. No assumption on singleton deletions or on the largest line is needed. The argument also works directly for any counterexample in which all singleton deletions are present. A single such line also cannot leave at most $\beta\sqrt n$ points uncovered, for any fixed $\beta<\sqrt2$. The statement does not eliminate all configurations of long lines.

Let $G$ be the intersection-closed complement family, $|G|=2t$, $U$ its ground set with $|U|=n$. All coordinates occur in at least $t$ members; $\varnothing\in G$, $U\notin G$. Ranks count strict inclusions starting from $\varnothing$, and are at most five. As in [the co-singleton-free argument](frankl-height-six-short-lines-no-cosingletons.md), a minimum counterexample is separating. Its singleton closures $P_x=\operatorname{cl}\{x\}$ are distinct. It has at least two undominated coordinates; the pair closure of any two undominated coordinates has rank at most three. Every singleton closure has rank at most two, and those of dominated labels have rank one and are singletons.

In fact the singleton closures have size at most two in a minimum counterexample. A minimal counterexample cannot contain a singleton in the original family $F$, since such a singleton immediately gives a strict majority by union injection and an additional unmatched singleton. Thus erasing $x$ from $F$ preserves nonempty members, union closure and the height bound; strict projected chains lift by cumulative unions of preimages. If there were no matched pair differing just in $x$, erasure would be injective, would preserve frequencies of surviving labels, and would contradict lexicographic minimality. A matched pair in $G$ gives a closed set $P_x-\{x\}$ by intersecting its lower member with $P_x$. If this set had two or more points, each is dominated by $x$ and has a singleton closure, so $\varnothing\subsetneq\{y\}\subsetneq P_x-\{x\}\subsetneq P_x$ would give rank at least three, impossible. Hence every $P_x$ has size at most two. In particular any label on a line of size at least three has $P_x=\{x\}$, since otherwise its rank-two closure would be the entire line. These conclusions also hold when all singleton deletions are present, without minimality.

Let $d_x=|\{v:x\in P_v\}|$ include the self-dominator. The preceding bound gives $\sum_x d_x\le 2n$. The distinct $\varnothing$ and $P_v$ supply at least $n+1-d_x-d_y$ members of $G$ avoiding any pair $x,y$, so by the half-frequency inequalities
$$g(\{x,y\})\ge n+1-d_x-d_y,$$
where $g(W)$ counts closed members containing $W$.

## Count members that contain neither line

Let $H_1,H_2$ be two such lines, with sizes $k_1\ge k_2\ge3$ and exterior size $d=n-|H_1\cup H_2|\le\gamma\sqrt n$. They intersect in at most one point. A proper closed trace on either line is empty or a singleton; summing the $k_i$ point marginals gives
$$g(H_i)\ge (1-1/(k_i-1))t.$$

The principal fiber above $H_1$ has height at most four. Its members are fixed on $H_1$ and restrict to an intersection-closed family over at most $n-k_1\le k_2+d$ coordinates. In an intersection-closed family of height $h$, any shattered set of size $h$ would give a projected chain of $h+1$ members, which lifts by cumulative intersections. Sauer–Shelah thus bounds the cardinality by the sum of binomial coefficients through degree $h-1$. It follows that $g(H_1)\le\sum_{j=0}^3\binom{n-k_1}{j}$ and $t=O((k_2+d+1)^3)$. Any joint closure of the two lines has rank at least three and leaves at most $d$ free labels. Thus its container count is at most $B(d)=1+d+\binom d2$. Let $R$ be the family of complements containing neither line. By inclusion-exclusion,
$$
 |R|\le \frac{t}{k_1-1}+\frac{t}{k_2-1}+B(d)
       =O((k_2+d+1)^3/k_2+d^2+1).
$$

## Cross pairs require too many members of that residual family

For cross labels $x\in H_1-H_2$ and $y\in H_2-H_1$, members containing $H_1$ and $y$ but not $H_2$ have fixed trace $\{y\}$ on $H_2$. The class is empty if that conflicts with the intersection with $H_1$. Otherwise the class is intersection-closed, has at most $d$ free labels, and each of its members has rank at least three because it strictly contains $H_1$. Its height is at most three and the same bound gives at most $B(d)$ members. The analogous class containing $H_2$ and $x$ but not $H_1$ has the same cap.

If the joint closure $P=\operatorname{cl}(H_1\cup H_2)$ exists and has rank three, both partial classes are actually empty. Indeed if $X$ is closed and contains $H_1$ and $y$, then $X\cap P$ also contains them, hence has rank at least three, and as a subset of the rank-three set $P$ it must equal $P$. If the joint closure exists with rank at least four, its joint fiber has at most $d+1$ members, rather than $B(d)$. If there is no joint closure its count is zero. In all cases, at most $2B(d)+d+1\le(\gamma^2+o(1))n$ containers of a cross pair are outside $R$.

Fix $\eta>0$ with $\gamma^2+2\eta<1$. There are $\Omega(n k_2)$ cross pairs whose endpoints have $d_x,d_y\le\eta n$. If $k_2\le\eta n/2$, every coordinate satisfies that bound for large $n$, since all labels in $H_1$ have singleton closures and hence $d_x\le n-k_1+1\le k_2+d+1$. Otherwise discard at most $2/\eta$ labels by the aggregate domination bound; the cross count remains $\Omega(n k_2)$. Each eligible pair has at least $(1-2\eta)n$ containers, so at least $\Omega_\gamma(n)$ of those must lie in $R$. But every member of $R$ meets each line in at most one point and therefore contributes to at most one cross pair. Thus $|R|=\Omega_\gamma(n^2 k_2)$, contrary to the upper bound, since $(k_2+d+1)^3\le4(k_2^3+(d+1)^3)$, $k_2\le n$ and $d=O(\sqrt n)$.

## A single rank-two line cannot nearly cover

Fix $\beta<\sqrt2$. In the same setting, no rank-two line $H$ of size at least three can miss $d\le\beta\sqrt n$ points for sufficiently large $n$. There must be at least one outside point because $U\notin G$; fix one $y$. Every point of $H$ has singleton closure, so each coordinate's dominator number is at most $d+1$. Thus for every $x\in H$ there are at least $n-2d-1$ members containing $x,y$. Those containing all $H$ lie in a rank-at-least-three fiber with fixed $H\cup\{y\}$, of size at most $B(d-1)\le(\beta^2/2+o(1))n$. For each $x$ this leaves $\Omega_\beta(n)$ members that contain $x,y$ but not $H$. They are disjoint as $x$ varies, because a proper trace on $H$ contains at most one point. Hence there must be $\Omega_\beta(n^2)$ members in total. On the other hand the complement size of $H$ gives $g(H)\le\sum_{j=0}^3\binom dj$ and $g(H)\ge t/2$, so there are only $O(d^3+1)=O_\beta(n^{3/2})$ members. Contradiction.

This rules out a near-cover regime in the long-line branch. It is a written proof with supporting Lean checks, not a complete formalization or a priority claim.

## Checks

Independent proof audit checked the minimum-family and all-co-singleton versions, the sharpened joint-fiber distinction and both numerical thresholds. `node frankl-height-six-rank-two-near-cover-replay.js` checks 689 families, 12,461 cross pairs, 24,922 partial-class caps, and 8,389 single-line exterior budgets. The Lean companion proves the exact trace step excluding partial fibers when the joint closure has rank three, with no `sorryAx`.
