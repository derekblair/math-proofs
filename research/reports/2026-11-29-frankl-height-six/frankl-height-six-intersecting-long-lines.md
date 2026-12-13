# Intersecting long lines lie in a common plane at height six

In the closed complement family of a smallest counterexample to the empty-set-free, strict-majority Frankl conjecture of height at most six, let two different rank-two lines of size at least three meet. Put $a=|H_1|-1\ge b=|H_2|-1$. If $n\ge200$ and $ab\ge2n$, their union is contained in a unique rank-three closed set. The result also holds without minimality if all singleton deletions are present.

In particular, fix one line $H_1$. Every intersecting line $H_2$ of size at least $1+\lceil 2n/(|H_1|-1)\rceil$ (and at least three) lies in one of the rank-three planes through $H_1$. The portions of these planes outside $H_1$ are pairwise disjoint. This forces spatial organization among the long lines even when their exterior is large.

## Residual count for two intersecting lines

Write $|G|=2t$; every point occurs in at least $t$ members. Use the normalization established in [the near-cover argument](frankl-height-six-rank-two-near-cover.md): distinct singleton closures of size at most two, and every rank-one member a singleton. Distinct rank-two lines meet in exactly one point $z$ here. Any proper closed trace on either line has size at most one.

For contradiction, suppose the two lines have no common container, or their joint closure has rank at least four. Let $J$ count their joint containers. The upper fiber has height at most two and at most $n-a-b-1$ free points, so in either case $J\le n-a-b$. For a cross pair $x\in H_1-\{z\},y\in H_2-\{z\}$, a container containing all of either line contains both: its trace on the other line then contains $z$ and the selected point. Therefore exactly $J$ cross-pair containers are outside the residual family $R$ of members containing neither line.

Set $e_x=d_x-1$ where $d_x$ counts singleton closures containing $x$. The normalization gives $e_x\ge0$ and $\sum_x e_x\le n$. The cross pair has at least $n-1-e_x-e_y$ containers, by counting avoiding members among the empty set and all singleton closures and transferring the resulting count to the pair containers using the half-frequency inequalities. Each member of $R$ contributes to at most one cross pair. Sum over all pairs and use $a\ge b$ to obtain
$$
|R|\ge ab(a+b-1)-an.
$$
On the other hand, the marginal count gives at least $(1-1/a)t$ and $(1-1/b)t$ containers of the two lines respectively, since each proper trace contains at most one point. Thus
$$
|R|\le t(1/a+1/b)+J\le t(1/a+1/b)+n.
$$

## Comparing the bounds

Put $d=n-a-1\ge1$ and $B(m)=1+m+\binom m2$. Since $a\ge b$ and $ab\ge2n\ge400$, we have $a\ge20$. The [uniform-cap argument](frankl-height-six-block-frequency.md) gives a slightly more useful explicit form:
$$
t\le\max\left\{\frac{4B(d-1)+n}{1-3/a},\frac{B(d+1)}{1-1/a}\right\}.
$$
To see this directly, if $t$ exceeds both quantities then all subsets of at most four exterior points have more than $n$ common containers not containing $H_1$: each point is in at least $t-B(d-1)$ such members, and there are at most $(1+1/a)t$ of those members in all. Their closures have rank at most three. Greedily increasing rank makes a single rank-at-most-three set $Q$ covering the exterior and meeting $H_1$ in at most one point. Each $H_1$-container is determined by its proper closed trace on $Q$, of which there are at most $B(d+1)$. This contradicts the lower bound $(1-1/a)t$.

In the displayed cap, the second term is at most $2n^2$, using $B(d+1)\le n^2$ and $a\ge20$. For the first, $4B(d-1)+n\le2(n-a)^2+n+4$. The inequality $2(n-a)^2+n+4\le2n^2(1-3/a)$ follows as follows. If $a\le n/4$, then $4na-2a^2\ge (7/2)na$ and $6n^2/a\le3na$ because $a^2\ge2n$. The difference is at least $na/2-n-4>0$. If $a>n/4$, use $4na-2a^2\ge2na$ and $6n^2/a<24n$, so the difference is at least $(2a-25)n-4>0$. Therefore $t\le2n^2$. When $a\ge2n/3$, the earlier bound $t\le5(B(d-1)+n)$ gives $t\le n^2$, since $d\le n/3$ and $n\ge200$.

Multiply the residual lower and upper bounds by $b/n^2$, and abbreviate $p=ab/n\ge2$, $u=b/a$, and $v=b/n\le u$. The lower bound is
$$
p((1+u)p-1-v)\ge2+4u-2v.
$$
If $a<2n/3$, the upper bound is at most $2(1+u)+v$, strictly below the lower bound because $3v<2u$. If $a\ge2n/3$, it is at most $1+u+v$, strictly below since $v\le u$. Both give a contradiction. The joint closure exists, cannot have rank below three because the lines are distinct, and is therefore a rank-three set. Any rank-three set containing their union equals that closure.

## Verification and limits

The Lean companion checks the decisive arithmetic, not the full family argument. The integer replay checks both caps and strict separation on 2,100,056 exact parameter triples. The theorem does not cover disjoint lines and is not a proof of the full height-six statement. No priority claim.

The closed-family and numerical argument was independently audited. Background: [Tian's height-preserving minimal-counterexample setup](https://arxiv.org/html/2608.25147v1#S2) and [the height-five manuscript's upper-fiber size lemma](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/#manuscript).
