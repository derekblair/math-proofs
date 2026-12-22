# Uniquely restricted matching is fixed-parameter tractable by clique-width

[Verification and formal scope](../../../VERIFY-198.md) · [Recovery paper](../../../preprints/urm-clique-width/paper.pdf)

**Draft.** Maximum uniquely restricted matching is fixed-parameter tractable in the clique-width or rank-width of a general graph, and exact counting is FPT as well. A supplied clique expression defines a canonical order for exact ranking, unranking and uniform sampling, including of maximum-cardinality matchings. The proof uses one exposed matching endpoint per current label and a fixed MSO$_1$ bridge verifier. This treats the clique-width direction raised in [Chaudhary, Sau and Zehavi, §1.3](https://arxiv.org/html/2508.12004v1#S1.SS3). The finite automaton result is a written argument, not an end-to-end Lean theorem or verified firstness claim.

## 1. Only one exposed endpoint per label

A matching $M$ is uniquely restricted if it is the only perfect matching of $G[U]$, where $U$ is the set of vertices incident to $M$. Fix a $k$-expression for $G$: distinct vertex creation leaves, binary disjoint union, relabeling, and bulk addition of edges between two labels. At a subterm $x$, let $V_x$ be its vertices and let each vertex have its current label at $x$.

**Outside-twins lemma.** If $u,u'\in V_x$ have the same current label, they have the same neighbors in $V(G)\setminus V_x$ in the final graph. A vertex outside $V_x$ is introduced in a disjoint part of the term. Its edges to $V_x$ are created only by later bulk joins. Every ancestor relabeling acts identically on $u,u'$, so each such join connects both to that outside vertex or neither.

**Port lemma.** In a uniquely restricted matching, at most one vertex of each label in $V_x$ is matched to a vertex outside $V_x$. Otherwise two same-label vertices $u,u'$ match distinct outside vertices $v,v'$. The outside-twins lemma gives both swapped edges $uv',u'v$. Replacing the old two edges by these preserves all covered vertices and produces a different perfect matching of $G[U]$. Contradiction. The argument does not assume that $G$ is bipartite.

## 2. Annotate the fixed expression

Maintain a second symmetric binary relation $M$ alongside the ordinary adjacency $E$. A vertex can be inactive, open (an active endpoint still waiting for a mate), or closed (its mate is already assigned). The open vertex of a given current base label, if any, is a singleton **port**. The original labels continue to determine every ordinary graph operation.

- At a vertex leaf choose inactive or open. Its base label is given by the input term.
- At a binary disjoint union, first distinguish the two child palettes. Choose a partial one-to-one pairing of the left ports with the right ports. Add $M$ between each chosen pair of singleton ports, close those endpoints, and merge the palettes. Reject if two remaining open vertices have the same base label.
- An ordinary relabel updates base labels, rejecting any open collision. An ordinary edge join adds only $E$ edges, including for all decorated status variants of the specified base labels; it never adds an $M$ edge.
- At the root require that no port remains, and check $M\subseteq E$.

It is intentional that an $M$ edge may first be recorded before its actual $E$ edge is created: choose it at the unique lowest common binary union ancestor of its endpoint leaves, and verify its eventual existence at the root. Repeated base joins do not duplicate decisions. Temporary palettes and their status variants need at most $6k$ labels; each $M$ pairing is compiled into singleton relations in a fixed deterministic order. Remaining ports are tracked by their current labels, not vertex identities.

Every accepted annotation constructs a matching, because an active vertex is closed only by a single pairing and no port remains. Conversely, fix any uniquely restricted $M$. Its active leaves are determined, each chosen pair is added at its unique lowest common binary union, and the open vertices at each node are exactly the endpoints whose mates lie outside that node. The port lemma proves every constraint. Hence this graph language has **one annotation per actual URM**, not merely one or more certificates. This exact uniqueness is needed for counting.

## 3. A fixed MSO$_1$ verifier for uniquely restricted matching

For a nonempty vertex subset $X$ closed under $M$ and contained in the active vertices, say that a matched edge $uv$ is a bridge in $E[X]$ if there is a cut $Y\subseteq X$ with $u\in Y$, $v\notin Y$, and $uv$ the only edge of $E[X]$ between $Y$ and $X\setminus Y$. This uses quantification over vertices and vertex sets, and the given named relations $E$ and $M$, not over new edge sets.

Test that **every** such $X$ contains a bridge belonging to $M$. If $M$ is unique, the restriction to any $M$-closed $X$ is still unique (an alternative could be substituted into the full matching). Then Kotzig's theorem supplies a matching bridge in $E[X]$. Conversely, any nontrivial alternative perfect matching would give a simple alternating cycle in the symmetric difference. The vertices of that cycle form a nonempty $M$-closed set and every matching edge on them lies on the cycle, so none is a bridge of the induced graph. This contradicts the test. Bridge existence on every nonempty closed subset is thus an exact **MSO$_1$** characterization once $M$ is part of the structure. For Kotzig's theorem see [Nguyễn, FSCD 2018, Theorems 2.3–2.4](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2018.25).

## 4. Finite-state algorithm and counting

Use the standard effective MSO$_1$ type composition on colored expressions (the same finite-state mechanism as [Courcelle, Makowsky and Rotics](https://doi.org/10.1007/s002249910009)). In detail, fix the quantifier rank of the preceding sentence (including $M\subseteq E$). Keep the truncated type for structures with the two named binary relations and the $O(k)$ unary label/status predicates, together with the port occupancy bits. There are finitely many such types as a computable function of $k$. Disjoint union composes the types by componentwise MSO game or syntactic composition; relabeling and a bulk or singleton join rewrite unary/binary atomic formulas quantifier-free. They therefore act effectively on these types. The use of a second edge relation does not require MSO$_2$: the relation is a fixed symbol at each candidate and every write is a quantifier-free definable label operation. Equivalently use a deterministic MSO tree automaton on the finite annotated expression alphabet.

At a union enumerate the partial bijections between the at most $k$ ports on the two sides. This adds another computable factor in $k$ to local state combinations. At each state keep maximum score, or add exact integer counts (use convolution if retaining a cardinality polynomial). Each chosen pair contributes one at its union. The one-to-one annotation lemma means that the sum over terminal accepted states counts actual matchings. Optimizing or counting signed **vertex** weights on the active endpoints is equally valid: charge such a weight at its active leaf. No general binary edge-weight bound is asserted, since this algebra deliberately forgets endpoint identities. Counting and selection remain $F(k)\operatorname{poly}(N)$ in bit time; the number of annotation choices is at most a $k$-dependent constant per term node, bounding intermediate integer bit lengths.

Fix a traversal of the supplied expression and an order of allowed local annotations. Restricting allowed annotation choices at any collection of nodes leaves the type DP unchanged. Successive conditional counts rank and unrank accepted annotations in this **term-defined** lexicographic order (not lexicographic order of input edge indicators). Unique annotations transfer this ordering to the matchings, and a uniform integer index gives exact uniform sampling. If sampling at the maximum, restrict the counted degree or objective to the maximum, or keep maximum and its count together. No signed witness cancellation is needed here.

If no clique expression is supplied, [Korhonen and Sokołowski's exact rank-width algorithm](https://arxiv.org/abs/2402.12364) finds a rank decomposition or rejects a proposed width and produces a clique expression with at most $2^{r+1}-1$ labels for rank-width $r$. Try increasing proposed rank widths, starting at zero. Since rank-width is at most clique-width, this gives the desired computable dependence on either parameter; see also the primary [Oum–Seymour clique-width approximation](https://web.math.princeton.edu/~pds/papers/rankwidth/paper.pdf). The result is qualitative FPT, not a small elementary exponent claim. At this stage no fully configured finite-type compiler is implemented.

## 5. Arbitrary edge weights change the answer

The [weighted lower bound](WEIGHTED-URM-CLIQUE-WIDTH.md) shows why the distinction in §4 is necessary. With independently specified edge weights, the decision problem is W[1]-hard already for 0/1 weights on bipartite graphs supplied with a linear clique expression. Counting optima is #W[1]-hard by a single count query even when the optimum value is known. The same conclusions hold for the fixed strictly positive weights 1 and 4. The width is measured on the unweighted edge support. Lean verifies the typed selector-and-constraint core, not the entire reduction.

## 6. A sharp explicit exponent on supplied expressions

The [rank-hub algorithm](FAST-CLIQUE-WIDTH.md) gives a direct $2^{O(k\log(k+2))}\operatorname{poly}(N)$ dependence for a supplied $k$-expression, including exact counting and sampling, and counts optima for signed binary **vertex** weights. It preserves the selected-edge Kruskal test at every threshold while keeping only $O(k)$ port, hub and forest tokens. The exponent is tight under ETH even for unweighted bipartite graphs supplied with a linear expression. The rank-width-to-expression route above still gives qualitative FPT from the graph alone.

## 7. A finer boundary for edge weights

[The expression-weight refinement](URM-EXPRESSION-WEIGHT-BOUNDARY.md) shows that the weighted lower bound survives even when the high-weight edges themselves form a matching. It also identifies a tractable subclass: per-endpoint potentials with supplied finite roles plus one offset for each LCA rectangle. Exact Gaussian elimination recognizes a valid decomposition for those roles. The ranked port algorithm then computes and exactly samples weighted optima with dependence 2^O(k log k) times (s+1)^O(k) for s roles. Lean checks the finite objective split and uniqueness of edge-defined role annotations, not the full algorithms.

## 8. Evidence and prior status

The two independent literal replays exercise the real port annotations, including delayed and repeated edge addition, label collisions, and tests of the hereditary bridge formula rather than a greedy fixed-order witness. The first matches 183 expressions, 16,976 root candidates and 864 unique URMs; the second matches 450 expressions, 11,703 literal matchings and 2,583 URMs. These replays test the combinatorial reduction, not the asymptotic MSO type machine. Lean checks the finite port bound by an explicit partner swap, and the bridge condition's soundness via the disagreement set and parity on cuts. The finite-type automaton and the resulting time bound are not formalized.

For the sharper explicit treewidth bound and arbitrary binary edge weights see [companion draft #197](https://github.com/derekblair/math-proofs/pull/197). The parameters and strengths are different. We repeated live indexed literature searches for clique-width and rank-width URM and found the cited parameterization direction, not a resolution with this proof. Direct Google results were unavailable to inspect; no literature-priority assertion.
