# Square-root lines are necessary at Frankl height six

For some absolute $c>0$ and all sufficiently large $n$, a smallest counterexample to the height-at-most-six, empty-set-free strict-majority form of Frankl has a rank-two closed complement containing at least $c\sqrt n$ labels. No co-singleton assumption is needed. This improves the [cube-root line bound](frankl-height-six-cuberoot-lines.md). More precisely there are absolute $c,\eta>0$ such that a separating counterexample with maximum rank-two line size $K\le c\sqrt n$ has fewer than $(4-2\eta)n$ members, up to replacing $\eta$ by a smaller constant. The full height-six statement remains open.

The new step came from an adversarial Neon XHigh review of the public cube-root proof and was checked independently. It replaces the clean-cross-pair enumeration with an injection and lets the cutoff be fixed rather than depend on $t$.

## A full cover by two near-half planes is impossible

Let $G$ be the intersection-closed complement family on $U$, of size $2t$, with $U\notin G$. Let $g(P)$ count members containing $P$. Suppose distinct rank-three closed sets $P,Q$ satisfy $P\cup Q=U$. Let $R$ be the members containing neither. For each member $X$ containing $P$, the trace $X\cap Q$ belongs to $G$ and determines $X=P\cup(X\cap Q)$. It cannot contain $Q$, since that would give $X=U$. It cannot contain $P$, since distinct equal-rank planes are incomparable. Hence $g(P)\le |R|$. If $g(P),g(Q)\ge(1-\delta)t$, their container families are disjoint and $|R|\le2\delta t$. This contradicts $\delta<1/3$.

There is also a general exact product statement, independent of ranks or whether $U$ belongs to $G$. If $P\cup Q=U$, intersecting an ordered pair $(X,Y)$ with $P\subseteq X$ and $Q\subseteq Y$ is injective: on $P$ the intersection recovers $Y$, and on $Q$ it recovers $X$, while their other portions are fixed. Thus $g(P)g(Q)\le |G|$.

## Supercritical size with a fixed cutoff

Assume $K=o(\sqrt n)$ along a sequence of separating counterexamples, and suppose $t\ge(2+\varepsilon)n$ for fixed $\varepsilon>0$. Take $T=C_\varepsilon K$ with $C_\varepsilon$ a sufficiently large fixed constant, in particular at least $8$. A large plane is a rank-three closed set of size at least $T$. The same proper-trace bound gives $g(P)\ge(1-\delta)t$ for every large plane, with $\delta=1/(C_\varepsilon-1)$. Choose $C_\varepsilon$ so $\delta<1/10$, $(1-4\delta)(2+\varepsilon)>2$, and $(1-\delta)^2/4>1/(2(2+\varepsilon))$, all with positive margin.

The [finite plane-incidence and exterior-trace argument](frankl-height-six-short-line-gap.md) now applies directly:
- By the second moment and the $n$ joint cap, the number $m$ of large planes is $O_\varepsilon(1)$; rank-by-rank trace propagation shows their union misses at most $18T=o(n)$ labels.
- For $m\ge3$, the unordered joint sum is at most $(m-1)(m-2)n/2+o(n)$ by the summed plane sizes, but at least $(1-4\delta)t\,m(m-2)/4$, a contradiction.
- For $m=1$, the container cap on the at most $18T$ exterior labels is $O(T^2)=o(n)=o(t)$.
- For $m=2$, each point outside their union would occur at most $n+2d+1+2\delta t<t$, where $d\le18T=o(n)$; hence they cover. Apply the trace injection above.
- For $m=0$, the [fifth-moment bound](frankl-height-six-cuberoot-lines.md) gives $t=O(n+T^2)=O(n)$. The [light-pair argument](frankl-height-six-short-lines-no-cosingletons.md) gives $\Omega(n^2)$ pairs whose closures have size at most $\max(T,8K)=T$. The $2t$ members can then cover at most $O(nK^2)=o(n^2)$ such pairs, impossible.

Consequently $\limsup t/n\le2$ on every such sequence.

## Near-critical size and the minimum-counterexample implication

Suppose now $t/n\to2$ on such a sequence. Set $T=\sqrt n/100$ as in the [strict-gap argument](frankl-height-six-short-line-gap.md#a-strict-gap-below-four-and-the-short-line-branch). Now $\delta=o(1)$, $T\ge8K$ eventually, and the exterior bound is $32T$. The zero-plane case still fails because $2t\binom T2$ is insufficient to cover the pairs among at least $3n/4$ light labels. The one-plane capacity bound is at most $(0.0512+o(1))n<t(1-\delta)$. For two planes the exterior inequality forces a cover, so the new trace injection applies. Every fixed $m\ge3$ is excluded by the same lower/upper joint-sum comparison. Thus $m\to\infty$, and the prior plane concentration plus rank-four excess packing contradiction is unchanged: almost every pair of planes has near-$n$ joint containers, but at most eight large members per such pair can be containers, which is incompatible with the total of $\Omega(nm^2)$ large-member joint incidences.

There is therefore no sequence of these counterexamples with $K=o(\sqrt n)$ and $t/n\to2$. Together with the supercritical exclusion, the diagonal argument gives absolute constants $c,\eta>0$: otherwise choose $n\ge j$, $K\le\sqrt n/j$, and $t/n>2-1/j$ for each $j$ and use the two contradictions. A smallest height-bounded counterexample is separating and satisfies $t\ge2n-1$ by [Tian's general minimality bound, Proposition 2.5](https://arxiv.org/html/2608.25147v1#S2), which proves the stated square-root obstruction. No complete Lean formalization or priority claim is made.

## Checks

The Lean companion kernel-checks both exact finite injections (trace into the residual class, and the product bound), with no `sorryAx`. `node frankl-height-six-square-root-lines-replay.js` checked 5,896 intersection-closed families, 149,842 ordered covers, 804,836 encoded product intersections, and 89,696 proper-trace injections. The supercritical and near-critical inheritance of the earlier argument was then checked independently; the paper proof of the full square-root bound is not all formalized in Lean.
