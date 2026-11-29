# Every rank-two line must leave order $n^{2/3}$ points outside

The [linear refinement](frankl-height-six-linear-exterior.md) gives stronger conclusions past explicit larger thresholds.

For $n\ge1000$, every rank-two closed complement set of size at least three in a smallest height-six counterexample to the empty-set-free strict-majority Frankl statement leaves **more than $n^{2/3}/100$** ground points outside it. This strengthens the single-line square-root bound in [the near-cover note](frankl-height-six-rank-two-near-cover.md); the separate two-line bound there is unchanged. It also holds without minimality if all co-singletons are present. It does not settle height six.

Use the previous notation: $G$ is an intersection-closed complement family with $|G|=2t$, all label frequencies at least $t$, empty member present and full ground set absent. Let $H$ be a rank-two line of size $k=n-d\ge3$, with $d$ exterior labels. Assume for contradiction $1\le d\le n^{2/3}/100$. A point on a line of size at least three has singleton closure, because in the minimum setting [all singleton closures have size at most two](frankl-height-six-rank-two-near-cover.md); in the co-singleton setting this holds by assumption. Thus every label has at most $d+1$ dominators, since no other point of $H$ can dominate it. The staircase count gives $g(\{x,y\})\ge n-2d-1$ for every $x\in H$ and every exterior $y$. Here $g(W)$ means the number of closed members containing $W$.

## The exterior labels form blocks above $H$

Let $\mathcal A$ be the members containing $H$ and $R=G\setminus\mathcal A$. The trace bound on $H$ gives $g(H)\ge(1-1/(k-1))t$ and $|R|\le(1+1/(k-1))t$. The height-four capacity for $\mathcal A$ gives $t\le2(d+1)^3$. For each fixed exterior $y$, only one point $x$ of $H$ can be present in a member of $R$. Therefore
$$
 k(n-2d-1)\le \sum_{x\in H}g(\{x,y\})
 \le k\,g(H\cup\{y\})+|R|.
$$
Here $k\ge n/2$, $2d+1\le n/4$, and $d+1\le n^{2/3}/50$ since $d\ge1$. Consequently $|R|/k\le8(d+1)^3/n<n/4$, so $g(H\cup\{y\})\ge n/2$ uniformly over the exterior.

The closure of $H\cup\{y\}$ is rank three: it strictly contains a rank-two set, and rank four or higher would have at most $d+1<n/2$ containers. Distinct such planes intersect exactly in $H$. Their nonempty differences from $H$ are disjoint sets that partition the exterior into $b$ blocks. Every closed member containing $H$ consists of $H$ and whole blocks, because containing one label of a block entails containing its entire plane. Thus $\mathcal A$ is isomorphic, by block restriction, to an intersection-closed family $\mathcal B$ on $b\le d$ block labels, of height at most four (rank at most three), containing the empty set and every singleton. Each block frequency in $\mathcal B$ is at least $n/2$ and at most $B(b-1)=1+(b-1)+\binom{b-1}{2}\le b^2$ by the height-three upper-fiber bound. In particular $b^2\ge n/2$.

## The family cannot have size much larger than $b^2$

Suppose $t\ge16b^2$. Every exterior point occurs in at least $t-B(b-1)$ members of $R$. Since $|R|\le (1+1/(k-1))t$, any collection of at most four exterior points has at least
$$
 t-4B(b-1)-3t/(k-1)\ge t/2\ge4n
$$
common containers in $R$, using $k-1\ge12$. No closure of rank at least four can have more than $n$ containers, so those collections have closure of rank at most three.

Select exterior points one at a time only when outside the current closure, starting at the empty member. Each addition strictly increases rank, so the process cannot reach four selections. The final closure $Q$ contains the entire exterior and has rank at most three. Its at most three selected generators have a common container in $R$, so $Q$ itself does not contain $H$. Its trace on $H$ therefore has size at most one, and $|Q|\le d+1$. As $H\cup Q=U$ and $U\notin G$, every member of $\mathcal A$ has a proper trace on $Q$; this trace uniquely determines the member. Those traces have rank at most two, so for a fixed exterior $y$ the traces containing $y$ are its singleton and some rank-two lines through it. Different lines through $y$ have disjoint other points. There are thus at most $|Q|\le d+1$ traces containing $y$, contradicting $g(H\cup\{y\})\ge n/2$. Thus $t<16b^2$.

## The block second moment contradicts $d\le n^{2/3}/100$

Write $h=|\mathcal B|=g(H)\le32b^2$. By exact double counting, the ordered intersection-size sum
$$
 J=\sum_{A,B\in\mathcal B}|A\cap B|
$$
equals the sum of squared block frequencies and is at least $b n^2/4$. On the other hand, the diagonal contributes at most $hb$; pairs with intersection size at most one contribute at most $h^2$. The intersection of two different members has rank at most two, and if it has size at least two it is a rank-two line because the singleton blocks are present. Each line $L$ lies in at most $b+1$ members by its height-two upper fiber, and thus contributes at most $|L|(b+1)^2$ to $J$. Distinct lines pack disjoint pairs, so $\sum_L |L|\le2\binom b2$. It follows that $J\le32b^3+1024b^4+4b^4\le1060b^4$, hence $b^3\ge n^2/4240$. But $b\le d\le n^{2/3}/100$ gives $b^3\le n^2/10^6$, a contradiction.

The independent audit checked both contradictions and the uniform quantifiers. This is a paper proof with local supporting Lean checks, not a complete formalization or a priority claim.

## Checks

An independent audit checked both the geometry and the explicit constants. The `node frankl-height-six-line-exterior-two-thirds-replay.js` run verified 900 height-at-most-four block families, 6,861 blocks, 1,322,259 ordered intersections, and 13,722 rank-two fiber caps. The accompanying Lean file verifies the exact finite cross-incidence budget; the [finite plane-incidence file](frankl-height-six-plane-incidences.lean) and [upper-fiber file](frankl-height-six-upper-fiber-excess.lean) certify the other reusable counts. No `sorryAx`; asymptotic/finite theorem above is a written combinatorial proof, not a complete Lean formalization.
