# Exact directed TSP with a one-sided typed core

Let U be a supplied core of p=n−m vertices in a complete directed graph with arbitrary signed binary-integer weights. Suppose there is a supplied map r:U→[a] and a table K whose columns are indexed by individual physical labels:
```
w(u,v) = f(u)+g(v)+K[r(u),v]       (distinct u,v in U).
```
The column of one target may differ arbitrarily from that of another: **there is no bound on the number of column types**. Outside arcs are unrestricted. Transposing the graph gives the identical result if just the column type count is bounded, rather than just the row count.

For a fixed a and a strict majority core the deterministic exact optimum has a polynomial-space algorithm in time
```
(2t+a)^(2m)(1+4/t²)^p · 2^O(log²(n+1)) · (n+1)^O(a²) · poly(bit length)
```
for any t≥1. In particular at p≥.90n and a≤8, this is O*(1.995^n) with polynomial space, even with arbitrarily many distinct column profiles. A separate algorithm below is deterministic 2^O(m) times polynomial input size and uses polynomial space for fixed a, even when m is small compared with n.

## 1. The one-layer token representation

Normalize by subtracting the indicated potentials and adding their fixed sum back. Guess the named singleton set C and the outside source/sink sets S,T at the d nonsingleton core runs, just as in the [rectangular algorithm](block-additive-core-tsp.md). One residual outside path may be a single isolated outside vertex if it is in S∩T. All paths run between outside vertices through possibly named singletons. No such path has two consecutive named singleton vertices.

Make a directed multigraph on **only row types**, with one edge carrying each physical token:
- A middle core label v, immediately preceded in the eventual tour by a core label of row type i, is a token i→r(v), whose incoming core arc costs K[i,v].
- A residual outside path has a core exit e immediately before its source and a core entrance z immediately after its sink. Its token runs from i, the row of the physical core vertex immediately before e, to j=r(z). The token includes the incoming core arc to e costing K[i,e], the two arbitrary crossing arcs e→source and sink→z, the residual path, and the distinct physical labels e,z. The own row type r(e) is irrelevant: the successor of e is outside, not another core vertex.

Thus a token's tail type specifies the row of the previous token's final physical label, and its head type is the row of its own final physical label. A balanced, weakly connected type graph on active vertices has an Euler circuit. Expand its physical tokens in that order, inserting every incoming core arc with the already charged cost. The tokens partition the actual labels; choosing one circuit avoids subtours. A token self-loop in the type graph is allowed. The only case where a single middle token might require a forbidden physical self-loop is n=1, handled separately. A single outside token still contains distinct e,z and may close with the actual arc z→e. Conversely, a literal tour gives exactly such a token graph.

## 2. Couple assignment and unused labels exactly

Guess the predecessor type i for the exit at each source, and the own type j of the entrance at each sink, at most a^(2d) choices. The ordered-source cover recurrence from the [main proof](block-additive-core-tsp.md) returns minimum cost per table D[i,j] counting its paths between these token types. Guess a table H[i,j] for the remaining p−s−2d middle tokens. Require H+D to pass the Euler condition.

Over the universe U that excludes C, use one square minimum-cost assignment. The roles and their entries for assigning a physical label u are:
- exit at x∈S: K[i,u]+w'(u,x), with no own-type restriction;
- entrance after y∈T: w'(y,u) if r(u)=j, otherwise forbidden;
- each of the H[i,j] middle slots: K[i,u] if r(u)=j, otherwise forbidden.

There are exactly p−s assignment roles and physical labels. Their optimum and the optimum residual path cover for D are independent once the types/counts are fixed, so every finite output expands at the charged cost. Any signed integer Hungarian solver can forbid entries by one finite penalty greater than twice the dimension times the largest absolute allowed entry. With m=0 use only the middle slots and Euler criterion. For p≤m use the ordinary polynomial-space anchored path recursion and close the path.

For fixed a, the profile and assignment work is polynomial per recursion node, times the original common 2^O(log² n) factor. The same binomial tilt as the rectangular proof gives (2t+a)^(2m)(1+4/t²)^p from the a^(2d) type guesses. For a≤8, p≥.90n choose t=29/4. The exact comparison (2025/4)(905/841)^9<(1.992)^10 leaves sufficient slack for the announced 1.995 base.

## 3. Singly exponential in m with arbitrary recipient profiles

Work with the same one-layer tokens, but use the streamed perfect coloring and packed exit→outside→entrance words from the [parameterized rectangular proof](parameter-outside-spill.md). For d runs and s singletons set k=2d+s≤2m and require one special label per color. Each of the exact k colors is assigned a role: singleton (no attached type), exit with prescribed preceding type i, or entrance with prescribed own type j. At most (2a+1)^k choices suffice. The unused labels of each bucket have arbitrary K entries and must no longer be represented by just a zero-cost inventory.

For each color bucket, make a cost vector indexed by its a×a table of contributions from middle tokens. The vector depends on the local outside neighbor or pair of neighbors of that color's special role:
1. Enumerate the single chosen physical label u in the bucket. For an exit pay K[i,u]+w'(u,x); for an entrance of type j require r(u)=j and pay w'(y,u); for a singleton pay w'(x,u)+w'(u,y).
2. Independently assign all other labels from this bucket to exactly the demanded middle slots, at costs K[i,v] and restricted own types r(v)=j, by integer assignment as in §2.
3. Take the minimum over u for each prescribed table and local context.

At most polynomially many local contexts, labels and tables are considered for fixed a. The vector is charged only once for its role: at the initial/reset exit pair, the entrance pair, or the triple centered on the singleton. Outside-to-outside edges just charge their known cost in the zero-profile slot. Each entrance also adds its outside token's unit i→j at the correct rank. Combine the local vectors by min-plus convolution using the same nonmemoized two-boundary midpoint recursion, now tracking the total token matrix. Its entries can be at most n and the table support still has at most (n+1)^(a²) possibilities. The final condition is exactly that the total table passes the one-layer Euler criterion.

For each branch all chosen physical labels are distinct by the coloring, and each local assignment covers every other label of its own bucket once. One Euler circuit therefore realizes all local optimum terms simultaneously. Conversely a perfect hash for any optimum's special labels, together with its physical token matrices, gives a branch of cost no greater than that optimum. This proves exactness with no column-type bound. The work is e^(k+o(k))(2a+1)^k·4^(m+s+d) times polynomial input size and 2^O(log²(m+1)), using the cited exact k-color splitter. Thus a bound is (16 e² (2a+1)²)^m 2^o(m) times a polynomial for fixed a. The simpler self-contained streamed coloring retains the same 2^O(m) theorem. The live maps and stored buckets are polynomial in the input size for fixed a.

The purely structured case is related to [Many Visits TSP](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2020.66), but individual column costs do not collapse to identical joint types. The extension here is the coupled arbitrary-recipient assignment and connectivity representation with arbitrary outside arcs. No unrestricted TSP or priority claim.

## Verification and limitations

- `python3 one-sided-core-tsp.py --self-test` tests production-shape uncolored assignment/cover recursion against 594 signed literal optima with weights up to 136 bits, a deliberately disconnected low-cost transport, and the rational base. The solver returns cost only.
- `python3 one-sided-color-independent-replay.py` checks 252 exact tiny one-sided colored cases. It intentionally uses a literal perfect family and a cached small replay; do not use it as a performance or memory test. The asymptotically efficient colored **rectangular** solver is separate.
- The Lean companions verify local seams, degree margins, and base bounds; they are not an end-to-end formalization of either one-sided algorithm.
