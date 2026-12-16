# Short lines: a strict gap below four at height six

The [next refinement](frankl-height-six-short-lines-no-cosingletons.md) removes the co-singleton assumption.

Under the [same co-singleton and height assumptions](frankl-height-six-linear-size.md), for every fixed $\varepsilon>0$, sufficiently large counterexamples with bounded rank-two line length have fewer than $(4+2\varepsilon)n$ family members. The result also holds along sequences with maximum line size $K=o(n^{1/9})$. No minimality or exact-pair density is assumed. General height six remains open.

This improves the coefficient ten by replacing the four-point outside test with a rank-by-rank bound on traces outside the union of all large planes.

## Cutoff and number of large planes

Suppose $t=|G|/2\ge(2+\varepsilon)n$. Fix a sufficiently large constant $C_\varepsilon$ and set $A=C_\varepsilon K^{3/2}$, $T=A\sqrt{t/n}$. A large plane is a rank-three closed set of size at least $T$. Let $m$ be their number. Every large plane has proper traces of size at most $K$, so it has at least $(1-\delta)t$ containers, where $\delta=K/(T-K)$. Choose $C_\varepsilon$ large enough that $T\ge 2(K+17)$, $A^2>32K^3$, and

$$
(1-\delta)^2/4>1/[2(2+\varepsilon)],\qquad
(1-4\delta)(2+\varepsilon)>2,\qquad \delta<1/10
$$

all hold with uniform positive margins. This is possible for every $K\ge2$ because $T\ge C_\varepsilon K^{3/2}\sqrt{2+\varepsilon}$. As $K=o(n^{1/9})$ (including fixed $K$), we have $A^2=o(n)$. If $m\ge1$, a large plane's container cap gives $t=O(n^2)$ and hence $T=O(A\sqrt n)=o(n)$.

In a uniform random member of $G$, the number $Z$ of large planes contained has mean at least $mp$ for $p=(1-\delta)/2$. Every pair of distinct planes has joint probability at most $r=n/(2t)$. Thus

$$
 m^2p^2\le(\mathbb E Z)^2\le\mathbb E Z^2\le m+m(m-1)r.
$$

By the uniform gap $p^2>r$, $m=O_\varepsilon(1)$.

## Their union covers almost all labels

Let $W$ be the set of labels outside the union of *all* large planes and let $d=|W|$. Closed members of rank at most three meet $W$ in at most $T$ labels: a large plane meets it in zero and any other such member has size at most $T$. Suppose $H$ is a closed member of rank four or five and every proper closed trace on it meets $W$ in at most $b$ labels. Put $h=|H\cap W|$ and let $g$ be its container count. The $h$ coordinate marginals give

$$
 ht\le hg+b(2t-g).
$$

Since $g\le n\le t/2$, this yields $h\le3b$. Inducting on the last two ranks, every member of $G$ meets $W$ in at most $9T$ labels. Summing the marginals on $W$ now gives $d\le18T$. This statement uses all large planes, not an arbitrary subcollection.

## Eliminate every nonzero number of large planes

**Three or more.** For the large planes $P_i$ put $s=\sum_i |P_i|\ge n-d$. If $P_i,P_j$ have a common container, their joint closure has rank at least four, size at least $|P_i|+|P_j|-K$, and therefore at most $n-|P_i|-|P_j|+K+1$ containers. The same inequality holds if there is no common container. Thus their total unordered joint count is at most

$$
\binom m2(n+K+1)-(m-1)s
\le (m-1)(m-2)n/2+o_\varepsilon(n).
$$

For the reverse estimate write $S=\sum_i g(P_i)\ge m(1-\delta)t$. On the $2t$ members, Cauchy gives $\sum Z^2\ge S^2/(2t)$ and therefore an unordered joint count at least $(S^2/(2t)-S)/2$. This function increases for $S\ge t$. For $m\ge3$ we get the lower bound

$$
 \frac{t}{4}m(1-\delta)\bigl(m(1-\delta)-2\bigr)
 \ \ge\ \frac{t}{4}m(m-2)(1-4\delta)
 \ >\ m(m-2)n/2
$$

with a uniform margin, since $m/(m-2)\le3$. This exceeds the upper bound for large $n$.

**One.** Its complement has $d\le18T$ points, so its container cap is $B(d)=O(T^2)=O(A^2t/n)=o(t)$, contradicting its frequency.

**Two.** Let the planes be $P,Q$. Any point $x$ outside their union occurs in at most $n-|P|$ containers of $P$ and at most $n-|Q|$ containers of $Q$. The number of members containing neither is at most $2\delta t+d+1$: the joint container count is at most $d+1$, by the rank-four bound on the closure of $P\cup Q$. It follows that the frequency of $x$ is at most $n+2d+1+2\delta t<t$, because $d=o(n)$, $\delta<1/10$, and $t\ge(2+\varepsilon)n$. This contradicts the half-frequency assumption unless $P\cup Q=U$. The [clean cross-pair argument](frankl-height-six-linear-size.md#a-cutoff-depending-on-t) applies once there is a cover; it uses the same estimates $T\ge2(K+17)$ and $T^2>32K^3t/n$, and $n$ large relative to $K$. It needs no separate lower bound of $5n$ or $10n$ on $t$ after establishing the cover. Its two clean pairs again give a contradiction.

## Zero large planes

The unchanged [active fourth-moment estimate](frankl-height-six-linear-size.md#the-fourth-moment-forces-tokn-and-finishes-the-argument) gives $t/n=O_\varepsilon(A^2)$ and $T=O_\varepsilon(A^2)$. For completeness, with no large planes its lower bound is $tn^4/384$ and its upper bound is $n^5/24+n^5T/36$. The fixed-size cutoff or $K=o(n^{1/9})$ ensures that the inactive quadruple budget $O(n^2K^2)$ is negligible in the lower bound. Because all $\binom n2$ pairs have closures of rank at most three, they would be generated by $2t$ closed members each accounting for $O(T^2)$ pairs. That is $O_\varepsilon(nA^6)=O_\varepsilon(nK^9)=o(n^2)$, a contradiction.

Thus $t<(2+\varepsilon)n$ for all sufficiently large $n$ under the stated assumptions. The strict-gap argument below improves the boundary case further.

## A strict gap below four, and the short-line branch

In fact there are absolute constants $c,\eta>0$ and $n_0$ such that under the same hypotheses, if $n\ge n_0$ and $K\le c n^{1/9}$, then

$$
 t\le (2-\eta)n .
$$

The constants are not made effective here. To see that the gap can be absolute, it suffices, by a diagonal contradiction, to rule out a sequence with $n\to\infty$, $K=o(n^{1/9})$, and $t/n\to2$. Indeed if no $c,\eta,n_0$ worked, taking $c=\eta=1/j$ and $n_0=j$ would give a sequence with $\liminf t/n\ge2$, while the preceding coefficient-four proof gives $\limsup t/n\le2$.

Along such a proposed sequence, change the large-plane cutoff to $T=\sqrt n/100$. Then $\delta=K/(T-K)=o(1)$, and any large plane still has at least $(1-\delta)t$ containers. The exterior rank induction above still applies with factor four rather than three, since $g\le n\le 2t/3$ eventually; thus $d\le32T$. There cannot be zero large planes, since $2t\binom T2<\binom n2$ eventually, contradicting pair-closure counting (one can use the falling-factorial expression for real $T$). There cannot be one, since $B(32T)=(0.0512+o(1))n\ll t$. If there are two, the exterior-frequency inequality again gives a full cover, and the clean cross-pair obstruction still applies: $T\ge2(K+17)$ and $T^2>32K^3t/n$ eventually. For any fixed $m\ge3$, the displayed lower and upper joint counts above tend to $m(m-2)n/2$ and $(m-1)(m-2)n/2$, before terms of order $o(n)$; this excludes that case. Applying these exclusions on subsequences shows that $m\to\infty$.

Let $Z$ count the large planes contained in a uniform random closed member $X$. Then

$$
 \mathbb E(Z/m)\ge 1/2-o(1),\qquad
 \mathbb E[(Z/m)^2]\le 1/4+o(1)
$$

by the one-plane mass and the pair bound $n/(2t)=1/4+o(1)$. Hence the variance about $1/2$ tends to zero, so $Z\ge m/3$ with probability $1-o(1)$, and both first and second moments tend to $1/2$ and $1/4$ respectively. Also $\mathbb E |X|\ge n/2$ and $|X|\le n$, so at least a third of the members have $|X|\ge n/4$. Combining the two statements, those big members give $\Omega(nm^2)$ incidences of contained unordered plane pairs.

On the other hand the average number of common containers of a plane pair is

$$
  2t\,\frac{\mathbb E[Z^2]-\mathbb E[Z]}{m(m-1)}
  =(1+o(1))n .
$$

Every pair has at most $n$ containers, so all but $o(m^2)$ pairs have at least $0.9n$ containers. For any such pair its common closure $H$ has rank exactly four (rank five has only one container). The rank-four cap gives $|H|\le0.1n+1$. Distinct proper closed supersets of $H$ intersect exactly in $H$, since a larger intersection would make a strict chain of at least seven members. Thus their extra points outside $H$ are pairwise disjoint. Any big container has at least $n/4-(0.1n+1)\ge n/8$ extra points for large $n$, and $H$ itself is not big. At most eight common containers are big for each of these high pairs. The total big-member pair count is therefore $O(m^2)+o(m^2)n=o(nm^2)$, a contradiction.

**Consequence.** A smallest counterexample among all height-at-most-six families satisfies $t\ge2n-1$ by [Tian, Proposition 2.5](https://arxiv.org/html/2608.25147v1#S2). Therefore for sufficiently large $n$, a smallest counterexample with all co-singletons must have a rank-two line of size at least $c n^{1/9}$ (decrease $c$ if needed). This excludes the short-line branch of large minimum counterexamples, not the general conjecture. The size hypothesis on $t$ is the only use of minimality here. It would also follow for any such family from the prior [height-five manuscript, Theorem 1](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/#manuscript): avoid one label in the original family to get at least $t$ members and height at most five, contributing more than $t/2$ occurrences of some other label. The full set and the other co-singletons containing both labels contribute another $n-1$ occurrences, and the total cannot exceed $t$. The minimum-counterexample conclusion above does not rely on that manuscript.

## Verification

The independent paper audit covers the exterior trace induction, the cases by the number of large planes, and the near-boundary concentration and height-two packing contradiction. The deterministic replay `node frankl-height-six-short-line-gap-replay.js` checked 1,000 families, 5,000 thresholds, 89,820 exterior trace counts, 351,075 plane-pair budgets, and 12,970 rank-four disjoint-excess packings. Lean 4.34.1 checks the trace-growth bound, the second-moment coefficient, and the eight-large-container arithmetic; no `sorryAx`. This is not an end-to-end Lean verification or a claim of priority.

The [upper-fiber Lean proof](frankl-height-six-upper-fiber-excess.lean) additionally proves the structural step used in the strict gap: all proper supersets of a rank-four bottom in a height-two principal fiber have pairwise disjoint differences. It then counts the exact finite budget `C.card * r ≤ U.card - H.card` for any subcollection whose members each add at least `r` points. Lean 4.34.1 kernel-checked both results with no `sorryAx`. The global strict gap is still a paper argument.

The [finite plane-incidence Lean proof](frankl-height-six-plane-incidences.lean) additionally kernel-checks the exact expansion of the sum of squared plane counts into ordered joint-container counts, and its finite Cauchy lower bound. This checks the double-counting input to the near-boundary argument without asymptotic hypotheses.
