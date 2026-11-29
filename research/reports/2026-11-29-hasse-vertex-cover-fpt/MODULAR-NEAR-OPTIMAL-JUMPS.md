# Count, rank, and sample near-optimal linear extensions by modular width

This supplement builds on the [modular-decomposition and weighted-word report](MODULAR-WIDTH.md) and [its exact gap-coefficient oracle](README.md). No priority claim is made.

## Theorem

Let $P$ be a finite labelled poset on $n$ vertices given by a modular decomposition of width $w$, meaning every nonseries, nonparallel quotient has at most $w$ children. A **bump** is an adjacent comparable pair in a linear extension. Write $b^*(P)$ for the maximum bump score; for $n>0$ the jump score is $n-1$ minus the bump score. For $D\ge0$, the number of extensions at every score $b^*(P)-d$, $0\le d\le D$, is computable in $F(w,D)n^{O(1)}$ bit time, also when the first labelled vertex is prescribed. A conditioned score is measured against the unconditional optimum. The decomposition itself can be computed by the methods cited in the companion report if it is not supplied.

Lexicographic ranking and unranking, and exact uniform sampling by drawing a uniform integer rank, have the same parameterized time bound for any one target score or the union of the advertised scores. In particular, $D=0$ gives FPT optimal-order counting, ranking, and sampling parameterized by modular width alone. Series-parallel posets, with no bounded-arity nodes, have polynomial algorithms for their full histograms and the corresponding ranks (take $D=n$). The empty poset has one extension with zero bumps.

## 1. Localize the deficit

At a substitution node with nonempty children $P_i$, take any parent extension. Let $b_i$ be the intrinsic bump score of its restriction to child $i$, $b_i^*$ the intrinsic optimum, and $\ell_i$ the number of the $b_i$ intrinsic bump seams broken by interleaving. The parent has $\sum_i(b_i-\ell_i)+c$ bumps, where $c$ counts intertype bumps.

If type $i$ has at least three runs, move its second run directly after its first. Every type appearing between any two $i$-runs is incomparable to $i$: a comparable type would be wholly before or wholly after $i$. The move is feasible and preserves each child's restricted word. Every intertype seam it deletes is a jump. The boundaries of the gap before the second run involve types incomparable to $i$; so does the seam just after that run, since a third run follows. Thus the intertype bump count never decreases. Type $i$ loses a run and no other type gains a run. Repeat until every child has at most two runs.

Replace each child word by an intrinsically optimal one while preserving the new run-type pattern. If a nonchain child uses two runs, split its optimum at a nonbump seam. Such a seam always exists in a nonchain: if every adjacent pair were comparable, transitivity would make the poset a chain. Its entire intrinsic optimum survives. A chain with two runs loses one bump, and a chain with one run loses none. No initially single-run child is split; for a chain, using two original runs necessarily broke a bump. Hence each chain's new loss is at most $\min(1,\ell_i)$. The intertype contribution is unchanged in this replacement because the seam types are unchanged.

The repair gains at least
$$
 \sum_i(b_i^*-b_i)
 +\sum_{i:\,P_i\text{ nonchain}}\ell_i
 +\sum_{i:\,P_i\text{ chain}}\max(0,\ell_i-1).
$$
A repaired extension cannot beat the parent optimum. In any parent extension of deficit at most $D$, this entire nonnegative sum is therefore at most $D$. In particular, the child's intrinsic deficits sum to at most $D$, and $\ell_i\le D+\mathbf{1}[P_i\text{ chain}]$. The cap does not grow down the module tree. These bounds remain true for orders with a prescribed first label; the repair need not preserve that label.

The optimum baseline can be taken from the companion optimization result. Alternatively, the repair shows that an optimum occurs among patterns with one or two runs per child, optimal child restrictions, no break for nonchains and one break for each twice-occurring chain. A singleton cannot have two runs. On a bounded-arity quotient enumerate these run-type strings; at series and parallel nodes use §4.

## 2. Bounded-arity seam inversion

Write $H_i[b_i]$ for the number of child orders at intrinsic score $b_i$ within cap $D$, measured from $b_i^*$. If the parent is required to start at label $x$ in child $j$, use the first-$x$ histogram for $j$, and unconditional ones for the rest. Enumerate intrinsic score vectors $b$ whose deficits sum to at most $D$, and vectors $a$ where
$$
 0\le a_i\le \min(b_i,D+\mathbf{1}[P_i\text{ chain}]).
$$
For each child order, designate $a_i$ of its $b_i$ bump seams relaxed and contract every other bump seam. This leaves $r_i=|P_i|-b_i+a_i$ ordered blocks of type $i$. Their valid interleavings are the weighted quotient words with populations $r_i$: each occurrence of $i$ draws the next block, with no extra label factorial. Under first-label conditioning require the first type to be $j$; its first block starts at $x$.

Evaluate the cross-bump histogram for these weighted words by §3 and multiply by $\prod_i H_i[b_i]\binom{b_i}{a_i}$. Call the result $M_{a,c}$, for cross count $c$. Let $E_{\ell,c}$ count original parent orders with the fixed intrinsic score vector, actual break vector $\ell$, and cross count $c$. Every original labelled order is encoded once for each choice of relaxed seams containing all of its genuinely broken seams. In child $i$, the $\ell_i$ broken seams are mandatory, and the other $a_i-\ell_i$ may be any still-present seams. Consequently
$$
 M_{a,c}=\sum_{\ell\le a}E_{\ell,c}\prod_i\binom{b_i-\ell_i}{a_i-\ell_i}.
$$
Invert in coordinatewise order, separately for each $c$; the diagonal is one. No omitted break vector contributes to any computed row, and §1 puts all target orders in the box. Add $E_{\ell,c}$ at score $\sum_i(b_i-\ell_i)+c$. The vector grids and inversion cost $(D+2)^{O(w)}$ up to factors of $w$.

## 3. Scalable cross-bump oracle

In a quotient word, a comparable adjacency $i,j$ must join its last $i$ and first $j$. Furthermore $i<j$ must be a quotient cover, since every intermediate type has a positive population forced between them. Each cover is an event of multiplicity at most one. Let $K$ be the set of covers.

For each type mark its first and last copy $F_i,L_i$, identifying them for $r_i=1$, and otherwise impose $F_i<L_i$. Impose $L_i<F_j$ for all $i<j$ in the quotient. For each $S\subseteq K$, force the consecutive marker steps $L_iF_j$ of its events. Reject branching or cyclic forced steps; otherwise contract their directed paths to blocks and check all within-block marker order requirements. Project the other requirements to these blocks and enumerate their topological orders. If the first type is prescribed, its first marker must begin its block, which must be placed first. No middle letter can precede the first marker.

Expand the marker blocks, deleting gaps inside forced paths so that the requested markers are consecutive in the whole word. Type $i$ has $u_i=\max(r_i-2,0)$ middle copies allowed exactly in the remaining gaps strictly between $F_i$ and $L_i$. Conversely these middle gap words and the marker-block order uniquely specify a valid original word with the forced events; its actual extremal occurrences recover this representation. For a marker-block order let $D_{gi}$ be its 0/1 gap permission matrix. Its gap-word tuple count is
$$
 [z^u]\prod_g(1-\textstyle\sum_i D_{gi}z_i)^{-1},
$$
exactly the companion gap-coefficient oracle. This construction uses at most $2w-1$ gap rows and $w$ columns; there is no second weighted-word expansion needed.

Sum over marker-block orders to get $A(S)$. The binomial moments $\mu_j=\sum_{|S|=j}A(S)$ satisfy $\mu_j=\sum_{c\ge j}\binom{c}{j}h_c$, where $h_c$ is the cross-bump histogram, because a word with $c$ events contains exactly $\binom{c}{j}$ of their $j$-subsets. Descending inversion gives all $h_c$, also with the optional first type. This requires at most $2^{\binom w2}(2w)!$ exact coefficient calls, each with bounded parameters. See the [oracle supplement](PRIME-CROSS-MOMENT-ORACLE.md) for pseudocode and the replay using actual CoMoM interpolation.

## 4. Series and parallel nodes of unbounded arity

At a series node, concatenate the child orders in quotient order. The $q-1$ boundaries are fixed bumps; the optimum is the sum of child optima plus $q-1$, and counts follow by univariate convolution of the deficits, truncated at $D$. A prescribed first label must be in the first child; use its conditioned histogram.

A parallel node contributes no intertype bumps. Its optimum is the sum of child optima, attained by keeping every child contiguous. Write $m_i=|P_i|$, $d_i=b_i^*-b_i$, and $a_i$ for the number of relaxed seams. Use aggregated indices $d=\sum_i d_i$, $a=\sum_i a_i$, and $B=\sum_i b_i^*-d$. Put $\epsilon_i=1$ for the child required to supply the first label, if there is one, and put it to zero otherwise. For child $i$ form a bivariate polynomial over all $0\le d_i\le b_i^*$, $0\le a_i\le b_i$, with term
$$
 H_i[b_i]\binom{b_i}{a_i}\,
 \frac{x^{d_i}y^{a_i}}{(m_i-b_i+a_i-\epsilon_i)!}.
$$
Use the conditioned count in that indicated child. Multiply the polynomials, truncating outside $d+a\le D$. Multiply the coefficient at $(d,a)$ by $(n-B+a-\sum_i\epsilon_i)!$ to recover the exact aggregate moment. This is the multinomial for the remaining blocks after reserving the specified child's first block at the start, or for all blocks when unconditioned. All factorial arguments are nonnegative. Scaling each child polynomial by $m_i!$ makes the intermediate computation integral; divide out their product at the moment stage.

An original order at intrinsic total $B$ and total actual breaks $l$ is encoded exactly $\binom{B-l}{a-l}$ times: all broken seams must be relaxed, and any retained seams may fill the remaining choices. Invert triangularly in $a$ for each $d$. For $d+l\le D$ the score is $B-l$, and no omitted $l$ contributes to those rows. The aggregate indices avoid enumerating unbounded-dimensional vectors. Truncated polynomial convolution, factorials, and inversion use a fixed-exponent polynomial in $q,n,D$ with polynomial bit sizes. Thus for series-parallel constructions the cap $D=n$ yields the full score histogram in polynomial time.

A bottom-up histogram evaluation computes one unconditional table per node. For a prescribed first label, conditional calls follow only that label’s path, with all off-path child tables unconditional. Thus the parameter work is multiplied by only polynomially many tree nodes and tables; it does not multiply along a root-to-leaf path.

## 5. Ranking and exact sampling

At a lexicographic branch fix an ideal prefix including the candidate next label. Let $p$ be its fixed internal bump score, and $R$ its residual suffix poset. Restrict the modular decomposition to $R$: remove empty children and suppress unary nodes. Relating all vertices between children still follows the restricted quotient; a prime quotient that becomes decomposable can simply be processed as a surviving bounded-arity node. Series/parallel nodes remain of the same kind.

If $R$ is nonempty, condition its histogram on each of its possible first labels; this gives the prefix-to-suffix bump $\delta\in\{0,1\}$. Appending an optimal unrestricted suffix is valid and gives at least $p+b^*(R)$ bumps. Thus whenever a completion of suffix score $b(R)$ attains an original total deficit at most $D$,
$$
 b^*(R)-b(R)\le D+\delta\le D+1 .
$$
Query only this suffix cap. It is measured against the original target at every branching step, with no accumulation. If $R$ is empty, test the prefix score directly. Counts summed over all qualifying suffix scores and first labels give the branch sizes. Sum sizes of preceding choices to rank or subtract them to unrank; only polynomially many calls are needed. A uniform integer rank gives an exactly uniform member of the target set.

## 6. Verification

- The [original histogram replay](modular-width-near-optimal-jumps-replay.js) compared 4,608 exact profiles on 288 substitution trees, including 60 prime roots and 3,456 first-label profiles, against literal labelled orders. It checked caps zero, one, two, and the full range. This original JS replay uses literal quotient words.
- The [scalable prime replay](prime-cross-moment-oracle.py) checked 182 weighted quotients, 929 histograms including first conditioning, 8,032 forced-subset counts, and six scale cases. Its numerator uses marker blocks and exact coefficients, including 9,480 calls to nontrivial CoMoM interpolation factors across 144 distinct inputs. Literal generation only supplies tiny independent references.
- The two replays were also stitched: prime calls in the JS histogram test were served exclusively by the scalable Python oracle using an exact precomputed table of 168 distinct requests (3,937 marker skeletons, 219 nontrivial CoMoM factor uses). All 4,608 profiles passed again, including first conditioning. This stitched test is not a single production evaluator.
- This manuscript proves ranking and sampling via the reduction above. The histogram replays do not certify an implemented end-to-end ranker or sampler.

To reproduce the stitched test (the first run only records the queries; the last run requires every prime query to be served by the exact table):

~~~sh
node modular-width-near-optimal-with-oracle.js --record requests.json
python prime-cross-bridge.py requests.json results.json
node modular-width-near-optimal-with-oracle.js --oracle results.json
~~~
