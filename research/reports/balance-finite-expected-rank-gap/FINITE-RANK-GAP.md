# A sharp finite-size bound on expected-rank gaps

For a nonempty finite poset \(P\) of order \(n\) and width \(w\), let \(h(v)\) be the expected position of \(v\) in a uniform linear extension. Include \(0,n+1\) when taking the maximum gap between consecutive ordered values. Then
\[
 \mathrm{gap}(P)\ \le\ 1+\frac{2n(w-1)}{n+2w}.
\]
For \(w>1\) equality holds exactly when \(n=2mw\) for a positive integer \(m\) and \(P\) is the ordinal sum of two blocks, each a disjoint union of \(w\) chains of length \(m\). In particular this is the exact finite extremal value for every such \((n,w)\). For \(w=1\) the gap is one. The earlier \(2w-1\) theorem and the weighted ideal method are due to [Haqi, Theorem 4.1 and Corollary 4.2](https://arxiv.org/html/2608.12678v2#S4); the point here is the finite correction, the exact equality structure, and the cross-cut stability term. The asymptotic leading coefficient is not improved.

## Quantitative ideal inequality

Let \(D\ne\varnothing\) be an ideal, \(U=P\setminus D\), \(d=|D|\), \(A=\max D\), and \(a=|A|\). Let \(e(J)\) denote the number of extensions of the induced poset on a set \(J\), with \(e(\varnothing)=1\). Put \(w_v=e(D-v)/e(D)\) for \(v\in A\); these are positive and sum to one. Write
\(\kappa=E[\#\{(u,v)\in U\times D:f(u)<f(v)\}]\).
The strengthened weighted relation is
\[
 \sum_{v\in A}(1+d\,w_v)h(v)
 \ \ge\ 2\sum_{v\in D}h(v)
 \ =\ d(d+1)+2\kappa. \tag{1}
\]

For each nonempty ideal \(I\), color \((A\cap I)\cup(U\cap I)\) good. If a maximal vertex \(c\) is deleted from a nonempty ideal \(Q\), each retained vertex \(v\) has its last-place probability in \(Q\) at most \((|Q|-1)/|Q|\) times its last-place probability in \(Q-c\). For the nonzero cases \(v,c\) are maximal and distinct; [Fishburn's ideal inequality, as stated by Haqi](https://arxiv.org/html/2608.12678v2#S4.SS1) applied to \(Q-v,Q-c\) gives this factor. For a zero last-place probability the comparison is automatic.

Delete bad vertices from \(D\) down to \(D\cap I\), keeping ideals; then add good vertices up to \(I\). If the intersection is nonempty, summing the last-place probabilities over good vertices along the deletion path gives
\[
 |D\cap I|\Pr_{D\cap I}(\mathrm{good\ last})\ge d\sum_{v\in A\cap I}w_v.
\]
Along the additions use the same factor for the bad vertices, taking complements after telescoping. The result is the pointwise inequality
\[
 |I|\Pr_I(\mathrm{good\ last}) \ge |I\setminus D|+
 d\sum_{v\in A\cap I} w_v. \tag{2}
\]
For empty intersection the left probability is 1 and equality holds; the empty ideal contributes zero. This retains the size factor discarded in the unweighted monotonicity step.

In a uniform extension of \(P\), conditional on its first \(k\) elements forming \(I\), the prefix order is uniform on extensions of \(I\). Apply (2) to each prefix, then sum over \(k=1,\ldots,n\). The left side is \(\sum_{v\in A\cup U}h(v)\). The right side is \(\sum_{u\in U}(n+1-h(u))+d\sum_{v\in A}w_v(n+1-h(v))\). Using \(\sum_{P}h=n(n+1)/2\) gives the first inequality in (1). In any extension, the sum of the ranks of \(D\)-vertices is \(1+\cdots+d\) plus one per cross inversion, giving the equality in (1). Consequently
\[
 \max_{v\in A}h(v)\ge\frac{d(d+1)+2\kappa}{d+a}.
\]
The complementary filter satisfies the dual inequality with the very same \(\kappa\).

## The gap with the cross-inversion penalty

For an internal gap with endpoints \(s<t\), take \(D=\{v:h(v)\le s\}\), an ideal because expected ranks strictly increase along poset comparisons. Put \(u=|U|\) and \(b=|\min U|\). The two boundary inequalities give
\[
 t-s\le a+b-1-\frac{a(a-1)}{d+a}-\frac{b(b-1)}{u+b}
             -2\kappa\Big(\frac{1}{d+a}+\frac{1}{u+b}\Big). \tag{3}
\]
For example, a gap close to the extremal upper bound forces \(\kappa\) small in exactly the units quantified by (3); there is no assertion that every near-extremizer is literally an ordinal sum.

Drop the nonnegative inversion penalty. The equivalent two deficiency terms \(d(a-1)/(d+a)\) and \(u(b-1)/(u+b)\) are increasing in \(a,b\). Replace them by \(w\), then use
\[
 \frac{1}{d+w}+\frac{1}{u+w}\ge\frac{4}{n+2w}.
\]
This gives the claimed bound. An endpoint gap uses just the single dual/nondual bound with \(d=0,u=n\) or \(d=n,u=0\) in the width-substituted expression; no empty-ideal denominators occur there. For \(w>1\) its harmonic step is strict because \(d\ne u\).

## Classification of equality

Suppose \(w>1\) and the stated bound is attained. It is an internal gap. Equality in the harmonic step makes \(d=u\), equality in monotonicity makes \(a=b=w\), and (3) forces \(\kappa=0\). Thus \(P=D\oplus U\): an incomparable cross pair would admit an extension with that pair inverted, by adjoining just that relation and taking an extension. Also all maximal expected ranks in \(D\) are equal, and all minimal expected ranks in \(U\) are equal, because all weights in (1) are positive.

Consider \(D\) by itself, using the equality in (1) inherited from \(P\) (in an ordinal sum the restriction to \(D\) is uniform and its absolute ranks are unchanged). Every summand slack in (2) must vanish: every ideal of \(D\) occurs as a prefix with positive probability in some extension. For \(v\in A\) take \(I=\{x:x\le v\}\); its only maximal and last vertex is \(v\), and (2) reduces to \(|I|=d\,w_v\). Since the principal ideals of \(A\) cover \(D\) and their cardinalities sum to \(d\), they partition \(D\). No comparisons connect distinct parts, or a smaller vertex would belong to both. The width of \(D\) is the sum of their widths and is \(w=a\), so every part is a chain. In a disjoint shuffle, the expected last rank of a component of size \(m_v\) is \(m_v(d+1)/(m_v+1)\). Equal expected last ranks therefore make the \(w\) chain sizes equal. The same proof applies dually to \(U\); since \(d=u\), both blocks have the same common chain size \(m\).

Conversely, in the stated two-block construction the ordered expected ranks in each block are spaced by \(w-(w-1)/(m+1)\), with each rank value repeated \(w\) times. The boundary gap is twice that spacing minus one, equal to \(1+2n(w-1)/(n+2w)\).

## Checks and scope

The portable verifier checks all 5,231 naturally labeled finite posets of orders 1 through 6. Exact integer comparisons check the pointwise inequality over 2,073,204 \((D,I)\) pairs, the weighted moment inequality, the finite bound and the structural equality certificate whenever equality occurs for \(w>1\). The Lean file checks the scalar optimization, including its equality condition, rather than formalizing Fishburn's inequality or the full poset argument. This does not solve the 1/3–2/3 conjecture; the stronger rank inequality may be useful in attempts to exploit extremal expected-rank cuts. No priority claim is made.
