# Counting feasible bump sets versus counting optimal extensions

Under the [Hasse-treewidth setup](jump-hasse-treewidth-minimum.md), the same boundary-state size suffices to count the distinct maximum-size feasible bump sets. The number of arithmetic operations is $2^{O(t\log(t+2))}N$, with $N$ the number of nodes of the supplied nice decomposition. The full polynomial by set size takes polynomial overhead in $n$. In contrast, counting full optimal linear extensions is #P-hard and is not fixed-parameter tractable in Hasse treewidth unless `FPT = W[1]`, even at height two, even when the optimum is supplied, and even when there is exactly one optimal bump set.

A bump is a comparable consecutive pair in a linear extension, so it must be a Hasse arc. A set of chosen arcs is *feasible* if it is a subset of the bumps in some extension. The coefficient of degree $j$ below counts feasible chosen sets of size $j$, **not** extensions with $j$ actual bumps or sets that are the entire bump set of some extension. At the maximum degree the latter distinction disappears: any extension realizing the chosen set cannot have another bump.

## A signed count of chosen sets

Write $S$ for the chosen arcs, with at most one per in-slot and per out-slot. They form disjoint directed paths, counting isolated vertices as paths. A feasible $S$ contracts to a DAG on $n-|S|$ components, as in the minimum algorithm. The valid total preorders assign equal levels to chosen arcs, and strictly increase on every other arc. For each fixed $S$, these orders are exactly ordered partitions of the contracted vertices into nonempty layers with every DAG edge going strictly forward.

For any DAG $D$ on $c$ vertices, the sum of $(-1)^{c-\ell}$ over these orders with $\ell$ layers is one. Induct on $c$: the first layer is any nonempty subset $B$ of the current source set $A$, since strictness forbids any edge within a layer. It contributes $(-1)^{|B|-1}$ times the remaining signed sum. The sum over nonempty $B\subseteq A$ is one by the binomial identity and $A\ne\varnothing$. Empty $D$ has one empty order. Consequently
$$
 (-1)^n\sum_{(S,W)} (-1)^{|S|+\ell(W)}z^{|S|}
 = \sum_{S\text{ feasible}} z^{|S|}.
$$
This is also the standard evaluation of the strict order polynomial of the contraction at $-1$.

## Boundary implementation

Keep the bag preorder and two degree bits per vertex of the optimization DP. In a subtree, let an *anchor* be a whole order level containing at least one bag vertex. Sum a contribution of $(-1)^{\#\text{non-anchor levels}}(-z)^{|S|}$ for each local pair $(S,W)$.

- **Introduce vertex.** Inserting into an existing anchor does not change the sign. For insertion in a gap with $a$ internal levels, there are $a$ choices of internal level to reuse (losing that level's negative sign) and $a+1$ genuinely new places (the new level is an anchor). Their total factor relative to the child contribution is $-a+(a+1)=1$. No introduced incident arc can already constrain the new vertex.
- **Forget vertex.** If it was the last representative of an anchor, multiply by $-1$; otherwise leave the sign.
- **Introduce arc.** Strictly increasing ranks require rejection; equal ranks require selection if both corresponding slots are free, contributing $-z$. Reverse ranks are impossible.
- **Join.** Fix a pair of child orders with equal anchor preorder and compatible degree bits. The only glue choices are interleavings of the internal levels of the two children in their corresponding gaps, with optional cross-sheet ties. For a gap of lengths $a,b$, a glue is a Delannoy path with a weight $-1$ per step. Its signed sum $D(a,b)$ satisfies the negative sum of the three predecessor values; $D(a,0)=(-1)^a$, $D(0,b)=(-1)^b$, hence $D(a,b)=(-1)^{a+b}$. Thus multiplication gives the exact sum over glued orders; the anchors and their tied interiors are already uniquely identified. Running intersection and unique arc introduction rule out any cross-sheet shared vertices or extra arc constraints.
- **Root.** The empty bag has no anchors. Multiply the resulting polynomial by $(-1)^n$.

For only the maximum and its count, keep each state's independent feasible maximum and its signed coefficient at that maximum, *even at coefficient zero*. All completions admissible for a state depend only on the bag preorder and degree slots: at introductions any gap is realizable and at joins any pair of compatible child orders glues. The degree shift is constant for each arc transition, so no contribution from below a child's maximum can be part of the parent's maximum through that transition. Thus the max-and-sum variant uses one integer per state and does not trim feasible states on cancellation. A separate feasibility computation is not needed if both quantities are stored. Integer size is polynomial: for a fixed selected set and bag order, contract the selected arcs and the imposed bag ties, then add strict comparisons between consecutive anchor classes. If a strict loop or cycle appears there are no orders; otherwise the same DAG identity gives magnitude one, after shifting by the fixed number of anchors. Hence each signed coefficient has magnitude at most $2^m$ for $m$ introduced cover edges before incorporating the finite number of transition summands. These are arithmetic-operation bounds, not unit-cost bit-time claims.

## Hardness for counting the full optimal extensions

Take an arbitrary $n$-element poset $Q$ given by its cover arcs, and make the height-two poset $P$ with lower copies $a_x$ and upper copies $b_x$ for each $x\in Q$. Its only arcs are the diagonal $a_x<b_x$ and $a_x<b_y$ for each cover $x\prec_Q y$. There are at most $n$ bumps: each uses a distinct lower and a distinct upper copy. Every linear extension of $Q$ becomes an extension of $P$ by replacing $x$ by the consecutive pair $(a_x,b_x)$, with exactly $n$ bumps.

Conversely $n$ bumps make a perfect matching of lower and upper copies. Number $Q$ in any topological order. A matching is then a permutation $p$ with $p(i)\ge i$ for all $i$. Since the sums of the two sides are equal, every inequality is equality. Thus in any optimum all and only the diagonal pairs are bumps. Contracting them gives exactly a linear extension of $Q$, since an off-diagonal arc forces block $x$ before block $y$. These operations are a bijection. Duplicating each vertex of each bag in a width-$t$ decomposition of $Q$'s Hasse graph gives one of width at most $2t+1$ for $P$.

The bijection transfers #P-hardness from [Brightwell and Winkler](https://math.dartmouth.edu/~pw/papers/pubs.html) and, by [Eiben, Ganian, Kangas and Ordyniak, Theorem 1](https://link.springer.com/article/10.1007/s00453-018-0496-4), rules out FPT in Hasse treewidth unless `FPT = W[1]`. The fixed-threshold count of extensions with $n$ bumps in a $2n$-vertex height-two poset with balanced sides is in #P; the reduction makes this threshold optimal. No claim of #P membership for the unconstrained optimum-counting function is needed. The construction has exactly one optimal bump set, so a bump-set oracle is not a substitute for an optimum-extension oracle.

## Checks and prior work

- `node jump-hasse-treewidth-counting-replay.js`: 1,063 comparisons with direct permutation-and-subset enumeration, 655 with a join; 76 independent exhaustive comparisons for the parsimonious reduction. The actual signed nice-tree DP computes both its polynomial and its maximum/count pair in the replay.
- `jump-hasse-treewidth-counting-audit.lean` checks introduction/forget algebra and the uniqueness of a diagonal monotone perfect matching, not the graph reduction or the whole algorithm. The [matching counting audit](https://github.com/derekblair/math-proofs/pull/145) separately checks the shared first-layer and signed Delannoy recurrences.
- [Jung's work](https://doi.org/10.1090/conm/224/03187) counts optimal extensions in some posets. [Kozma's exponential algorithms](https://doi.org/10.4230/LIPIcs.SWAT.2020.30) and [Kozma and Tan's polynomial-space algorithms](https://arxiv.org/abs/2611.23653) address jump optimization and counting all linear extensions, different questions. [Philip and Vågset](https://doi.org/10.4230/LIPIcs.SoCG.2026.85) use boundary orders for optimal Morse matching. The signed identities are standard; no claim of priority for the results in this note.
