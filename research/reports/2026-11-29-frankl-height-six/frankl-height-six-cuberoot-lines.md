# Every large smallest height-six counterexample needs a cube-root line

The [cover-trace refinement](frankl-height-six-square-root-lines.md) improves the exponent below from $1/3$ to $1/2$.

There is an absolute $c>0$ such that, for sufficiently large $n$, any smallest counterexample to the empty-set-free strict-majority Frankl statement at height at most six has a rank-two closed complement with at least $c n^{1/3}$ coordinates. Smallest means fewest members, then fewest ground coordinates at the stated height bound. This includes counterexamples without all co-singletons. In fact there are absolute $c,\eta>0$ such that any separating counterexample with maximum rank-two line size $K\le c n^{1/3}$ has $t=|F|/2\le(2-\eta)n$. Here separating means distinct coordinates have distinct occurrence columns. This explicitly rules out sub-cube-root line sizes on any sequence of smallest counterexamples with growing ground size. The remaining height-six conjecture stays open.

The preceding proof [with no co-singleton assumption](frankl-height-six-short-lines-no-cosingletons.md) obtained the exponent $1/9$. The exponent improves to $1/3$ by replacing only the no-large-plane fourth-moment calculation with a fifth moment.

## Fifth moment

The complement family $G$ is intersection-closed, has $2t$ members, and each point occurs in at least $t$ members. All members of rank one are singletons. Distinct rank-two lines meet in at most one point, so their pair budgets are disjoint. A triple is active if it is not inside a line. Call a five-set active if it contains an active triple. If every triple in a five-set is on a line, choose one pair and vary the third element. Each of those lines contains the same pair, so there is just one line and the whole five-set lies on it. Thus inactive five-sets have count at most

$$
 \sum_H\binom{|H|}{5}
 \le \binom n2\,\binom{K-2}{3}/10
 =O(n^2K^3),
$$

where $H$ ranges over the rank-two lines, and the binomial convention is zero below its lower argument.

For a uniform closed member $X$ we have $\mathbb E|X|\ge n/2$. The continuous extension of $\binom{x}{5}$, zero up to $4$ and the falling-factorial polynomial above $4$, is convex and nondecreasing: the polynomial has nonnegative coefficients in $x-4$ and a nonnegative right derivative at $4$. Jensen gives $\mathbb E\binom{|X|}{5}\ge\binom{n/2}{5}=\Omega(n^5)$. Subtract at most $O(n^2K^3)=o(n^5)$ inactive five-sets per member. If $K=o(n^{1/3})$, the total active five-set incidence count $M_5$ is therefore $\Omega(t n^5)$.

Suppose there are no rank-three planes of size at least the cutoff $T$. If an active five-set lies in a rank-three plane, every active triple inside that five-set generates the same plane: active triples cannot close at rank two, and a smaller closed subset of the plane has rank at most two. The collections of active triples from distinct planes are disjoint. Charge an active five-set in a plane to one of its active triples; each triple extends to at most $O(T^2)$ such five-sets. There are at most $\binom n3$ active triples in all planes combined. A plane has at most $O(n^2)$ containers, and any closure of rank at least four has at most $n$ containers. (A noncontained five-set contributes nothing.) Consequently

$$
 M_5=O(n^5 T^2+n^6), \qquad
 t=O(T^2+n).
$$

## Insert the stronger estimate in the short-line proof

To prove $\limsup t/n\le2$ along sequences with $K=o(n^{1/3})$, assume $t\ge(2+\varepsilon)n$ for fixed $\varepsilon>0$ and use $A=C_\varepsilon K^{3/2}$, $T=A\sqrt{t/n}$ as before. In the no-large-plane case the estimate becomes $t\le Cn+C A^2t/n$ with an absolute $C$. Since $A^2=o(n)$ the last term can be absorbed, giving $t=O(n)$ and $T^2=O_\varepsilon(K^3)$. The preceding [light-pair lemma](frankl-height-six-short-lines-no-cosingletons.md#only-two-changes-to-the-short-line-proof) gives $\Omega(n^2)$ light pairs, and in this case their closures all have size at most $\max(T,8K)=T$. But $2t$ members each generating at most $O(T^2)$ pairs cover only $O_\varepsilon(nK^3)=o(n^2)$ pairs. Contradiction.

The nonzero-plane cases of [the strict-gap proof](frankl-height-six-short-line-gap.md#eliminate-every-nonzero-number-of-large-planes) require only $A^2=o(n)$ and $K=o(n)$, and if any plane is large its container cap gives $t=O(n^2)$ and $T=o(n)$. The size deficit $\delta=K/(T-K)$ can still be made uniformly small by choosing $C_\varepsilon$ large. The two-plane clean-pair bound is still $T^2>32K^3t/n$, and the light/clean argument only discards $16K+25$ vertices, still covered by the same cutoff. Thus the proof of $\limsup t/n\le2$ is unchanged outside the no-plane case.

The [near-critical concentration and rank-four packing contradiction](frankl-height-six-short-line-gap.md#a-strict-gap-below-four-and-the-short-line-branch) takes $T=\sqrt n/100$ when $t/n\to2$. Its no-plane case now counts the $\Omega(n^2)$ light pairs, with at least $3n/4$ eligible labels. This still exceeds $2t\binom T2$. Its two-plane case requires $T\ge2(17K+25)$ and $T^2>32K^3 t/n$, both true when $K=o(n^{1/3})$. No other step changes. Hence there is no sequence with $K=o(n^{1/3})$ and $t/n\to2$. The same diagonal argument (now with $1/3$) gives absolute $c,\eta>0$ with the stated strict gap. Combine it with [Tian's general height-minimal lower bound, Proposition 2.5](https://arxiv.org/html/2608.25147v1#S2) to conclude that for sufficiently large smallest counterexamples $K\ge c n^{1/3}$, with $c$ decreased if needed.

This is a paper argument with independent proof audit and local Lean checks, not a full Lean formalization or a novelty claim.

## Verification

Independent paper audit checked the inactive-set bound, the disjoint triple charge and the exponent substitutions. `node frankl-height-six-cuberoot-lines-replay.js` checks 500 families, 166,300 active and 600 inactive five-sets, 7,941 plane charges, and 11,855 higher-rank fibers. The Lean companion checks the single-line argument for inactive sets and the adaptive-cutoff absorption inequality with no `sorryAx`.
