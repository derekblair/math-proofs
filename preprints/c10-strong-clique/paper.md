# Strong cliques in C₁₀-free graphs

Let F(d) be the largest size of a strong clique of edges in a finite simple graph of maximum degree at most d containing no ordinary cycle of length ten. We prove the sharp formula F(d) = 9d − 36 for d ≥ 11 and the exact values through d = 4. We construct examples at every cap and give a matching reduction for the remaining upper bounds.

### The proposed exact profile

| Degree cap d | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | d ≥ 9 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Target T(d) | 0 | 1 | 5 | 10 | 18 | 22 | 28 | 34 | 39 | 9d − 36 |

Every entry is attained. The upper bounds at d = 5 through 10 are claims of the accompanying research dossier, with their status discussed in §8. In particular, extending the formula down to d = 8 would give 36, three short of an explicit example.

Write G for the host and H for the spanning graph of selected edges. We require H ⊆ G. Two edges of H must share a vertex or have an edge of G joining their endpoints. We allow chords in the forbidden cycle. Both the degree restriction and the cycle restriction apply to G.

### 1. Constructions

At caps 0, 1 and 2 take an edgeless graph, a single edge and a pentagon. At cap 3 subdivide one edge of the complete bipartite graph with parts of size three. At cap 4 take the graph on residues modulo nine with differences ±1 and ±3. In each graph select all edges. Direct checks give the indicated degrees, sizes and strength, and each graph has fewer than ten vertices.

For 5 ≤ d ≤ 8 start with a complete bipartite graph on parts of sizes d and four. Pick two hubs on the d-side. Attach d − 4 new vertices to the first hub and min(d − 4, 3) to the second. Join every new vertex in one group to every new vertex in the other. Select all edges except these last bridges. Two opposite spokes use one such bridge, and every old edge is strong to every spoke via the old bipartite graph. The count is

> 4d + (d − 4) + min(d − 4, 3).

Each piece is bipartite with a color class of size at most four, so neither contains a ten-cycle. A simple cycle using both pieces must pass from hub to hub in each. The hubs have equal colors in one piece and opposite colors in the other. This makes every mixed cycle odd.

For d ≥ 9 attach d − 8 private leaves to each vertex of a nine-clique. All edges are mutually strong. Cycles stay in the clique, and the number of edges is 36 + 9(d − 8).

---

## 2. A local proof for subcubic graphs

For a selected edge xy, the other neighbors of x and y cover every selected edge except possibly xy. Indeed, this follows from strength for disjoint edges, and an edge incident with x or y has its other endpoint in the cover. For positive d the size bound 1 + 2(d − 1)d proves the cases d = 1 and d = 2. At d = 0 no edge is available.

Suppose now that d = 3 and choose exactly eleven selected edges from a putative larger clique. Each selected edge has four distinct other neighbors, since three would cover at most nine more edges. In particular, no selected edge lies in a triangle of G. The sum of selected degrees is 22, so some nonisolated vertex x has selected degree at most two. Fix a selected edge xy. Denote the two other neighbors of x by a,b and those of y by c,e.

### Counting the edges that leave the neighborhood

Let s be the sum of the selected degrees at x and y, so s ≤ 5. For each of the four neighbors v let R(v) consist of the selected neighbors of v outside the union of the two open neighborhoods of x and y. Each row has size at most two.

The edges at x or y contribute s − 1. Each of c,e can account for at most two further edges. Every edge remaining must touch a or b. Except for ab itself, all such edges end in the corresponding row. Moreover, ab is impossible when x has a second selected edge, by the triangle observation. Thus, writing ε = 1 when x has selected degree one and ε = 0 otherwise,

> 11 ≤ (s − 1) + 4 + |R(a)| + |R(b)| + ε.

Consequently the two rows have total size at least three, since ε = 1 implies s ≤ 4. The same holds on the y-side. This inequality also implies that y has selected degree at least two. If y has selected degree two, x must also have degree two in H, and both a,b have full rows.

### Three rows cannot share two exterior neighbors

Choose a with R(a) = {p,q} and c with yc selected. Strength of ap and aq with yc forces both cp and cq in G. Indeed, a already has neighbors x,p,q, and y sees neither p nor q. If ye is selected, the same reasoning gives ep and eq. Otherwise b has a full row, and its two entries must also be neighbors of c. Since c has just three neighbors including y, those entries are p,q.

In either case three of the four rows see both p and q in G. The fourth has at least one selected edge to an outside vertex w. Both p and q have exhausted their three slots, so w differs from them. That fourth edge cannot meet or have a bridge to ap. The only neighbors of a are x,p,q and those of p are the three rows. This contradicts strength.

---

## 3. A maximum matching and its support

Take a maximum matching of H of size k. Call the endpoints the support and all other vertices exterior. Each selected edge touches the support. Two selected edges from opposite endpoints of the same pair to distinct exterior vertices would augment the matching, by replacing the pair with those two edges.

### When k is small

Write n for the order of H. There is a set R of r vertices and a partition of the rest into pieces of orders nᵢ such that each edge avoiding R stays in one piece and

> r + j ≤ k,     where j = ∑ ⌊nᵢ / 2⌋.

For n ≤ 2k + 1 take a single piece and R empty. Otherwise adjoin b = n − 2k − 2 universal vertices. The enlarged graph has even order. A perfect matching would leave at least k + 1 old edges after deleting the new vertices. By Tutte’s theorem some set U leaves more odd components than |U|. Writing nᵢ for the component orders, counting the vertices and using parity gives

> |U| + ∑ ⌊nᵢ / 2⌋ ≤ k + b.

All b new vertices belong to U. Otherwise the remainder is connected and the left side is at least (n + b)/2 = k + b + 1. Take R to be the original vertices in U. Edges touching R contribute at most rd, so it suffices to bound the edges in each piece.

### A density estimate

Any ten-cycle-free graph on n ≥ 10 vertices has two distinct vertices of degree sum at most 9 + 2(n − 10). Extend the graph to one maximal subject to having no ten-cycle. It is incomplete. Adding any missing edge creates a ten-cycle, so deleting that edge gives a path v₀,…,v₉ in the maximal graph. For each i from 0 through 8 we cannot have both edges from v₉ to vᵢ and from v₀ to the next vertex. Otherwise go forward along the path to vᵢ, jump to v₉, then go backward to the vertex after vᵢ and close the cycle. At most nine path contacts remain between the two ends together, and each has at most n − 10 neighbors off the path.

Deleting the two ends gives at most 28 + 9 = 37 edges at order ten. At order eleven one end has degree at most five, giving at most 42 edges. Deleting both ends at orders twelve and thirteen gives bounds of 37 + 13 = 50 and 42 + 15 = 57 respectively.

### Caps of at least eleven

Let k ≤ 6 and d ≥ 11. For each piece with h = ⌊nᵢ / 2⌋ positive the edge count is at most 11h − 3. This follows by counting all pairs when h ≤ 4 and by the density bounds for h = 5,6. If j is positive, we obtain at most rd + 11j − 3 ≤ 6d − 3 ≤ 9d − 36 edges. If j vanishes then R covers every edge. The bound rd suffices unless d = 11 and r = 6.

---

## 4. A six-vertex cover at degree eleven

Let R be a cover of six vertices. Suppose there are at least 64 selected edges. Write m for the number of ambient edges inside R, and let N(x) and A(x) be the selected and ambient neighborhoods of x outside R. For each x in R let b(x) be the number of ambient neighbors in R. Write u(x) = 11 − b(x) − |N(x)|. Summing these nonnegative remainders gives

> 64 ≤ |E(H)| ≤ m + ∑ |N(x)| = 66 − m − ∑ u(x).

Thus m ≤ 2. Also b(x) + u(x) ≤ m + ∑ u(x) ≤ 2 for each x, so every N(x) has at least nine elements.

### Nonadjacent vertices share many neighbors

Consider two nonadjacent cover vertices x,y. Put P = N(x) ∖ A(y) and Q = N(y) ∖ A(x). The sets are disjoint. For any a in P and b in Q, the selected edges xa and yb are disjoint, and their only possible bridge is ab. All edges between P and Q must therefore be present.

If both sets had at least four vertices, take distinct a₁,…,a₄ in P and b₁,…,b₄ in Q. The following cyclic order gives ten distinct vertices joined by ambient edges.

> x, a₁, b₁, y, b₂, a₂, b₃, a₃, b₄, a₄.

One of P and Q has size at most three. Since each selected neighborhood has size at least nine, this gives at least six vertices in A(x) ∩ A(y).

### Closing the cycle

Choose any five vertices of R. They can be ordered cyclically so each consecutive pair is a nonedge. Indeed, when two forbidden consecutive pairs share a vertex, put the two other vertices next to that common vertex. For two disjoint forbidden pairs ab and ce, use the order a,c,b,e,f with f the fifth vertex. Fewer forbidden pairs are easier. In the formal proof, all twelve cyclic orders up to reversal are available to a finite check.

Assign to each of the five consecutive pairs a distinct common neighbor outside R. At each step at most four previous choices are unavailable, so the assignment exists. Alternating the five cover vertices with these five new vertices gives an ordinary ten-cycle. This proves the desired bound of 63 for a six-vertex cover.

Together with §3 this settles all matching numbers at most six when the degree cap is at least eleven. We now turn to larger matchings, where the bridges forced by strength impose considerably more structure.

---

## 5. Small caps and the degree-four bound

For 4 ≤ d ≤ 10 consider a violation with T(d) + 1 edges. Apply §3. The table bounds the number of edges in a piece of order 2h or 2h + 1. Use each row up to its stated limit.

| Cap d | h = 0 | h = 1 | h = 2 | h = 3 | h = 4 | Limit on h |
|---|---|---|---|---|---|---|
| 4 | 0 | 4 | 9 | 14 | 18 | 4 |
| 5 | 0 | 5 | 10 | 17 | 22 | 4 |
| 6 to 8 | 0 | d + 1 | 2(d + 1) | 3(d + 1) | 4(d + 1) | 4 |
| 9 or 10 | 0 | d | 2d | 3d | 4d | 5 |

At h = 5 use 5d by §3. Else use the complete graph and degree bounds. At d = 4 a five-clique saturates its vertices, so strength forbids any other edge. This gives the entry nine.

Rows are superadditive. For k within the limit, the sum plus rd is at most T(d) since r + j ≤ k. Thus k ≥ 5, and k ≥ 6 for d = 9,10.

### Testing a matching support

Start with a matching and one bridge between each two pairs (§6). Branch on optional edges of G. Let L contain the required edges. Form an upper graph U by omitting forbidden edges and those that would exceed the cap or close a nine-edge path in L.

A root is a support vertex with a selected exterior neighbor. Eliminate saturated vertices. If x misses an entire matched pair in U, an exterior neighbor selected at x must see one end of that pair. Rule out either end if saturated or joined to x by an eight-edge path of L. If both ends are ruled out, x cannot be a root. Call the remaining candidates A.

By strength, a selected support edge must see every matched pair in U. Count such edges of L and such edges in U outside L avoiding A. Each other edge uses a free slot at a root, adding at most

> ∑ over x in A of (d − degree in L at x).

At d = 4 six pairs exceed the cap. For k = 5 the 57 starting graphs need one split and all 58 bounds are at most 18. The test also settles d = 5, k = 6 and d = k = 7 in six and 53 terminal bounds respectively.

At d = k = 6 the test handles 235 representatives and the last one whenever two leaves are adjacent. Otherwise we have six clique centers with independent matched leaves. Centers are saturated. A selected edge avoiding them must join a leaf to an exterior vertex seeing every leaf. Two such vertices z,w yield a ten-cycle in the order z, leaf 1, centers 1 through 5, leaf 5, w, leaf 6. Thus at most six edges avoid the centers, giving at most 21 + 6 = 27 in this last case.

---

## 6. The seven-pair case

For each two matched edges choose one ambient bridge. Grow this graph by adjoining one matched pair at a time and choosing one of four bridges to each earlier pair. Discard a branch only on exhibiting a ten-cycle. A permutation preserving pairs identifies each surviving extension with a listed representative. This preserves every realized configuration, even when the host has additional edges.

| Pairs | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| Representatives | 1 | 1 | 4 | 19 | 238 | 236 | 41 | 4 | 1 |

### Excluding forty representatives in order

Suppose k = 7, d ≥ 11 and |E(H)| > 9d − 36. For each representative L in turn, use an upper graph U on the fourteen vertices. Each missing edge of U would close a nine-edge path of L or realize an earlier representative on the same selected pairs. Hence U contains all possible ambient edges there.

A root is a support vertex with a selected exterior neighbor. If a vertex misses both ends of another pair in U, a selected exterior neighbor must touch at least one of those ends by strength. Eight-edge paths in L from the vertex to both ends rule this out. This gives a set A of possible roots. An eight-edge path between mates also rules out a shared exterior neighbor.

Choose a primary vertex in every pair meeting A, preferring a root if present. Write P for these primaries. A secondary exterior edge can occur only at a second possible root of the pair and only through a common exterior vertex, by maximality of the matching. Let b count those possible secondaries for which an eight-edge path between mates has not been exhibited. With Q the remaining support vertices,

> |E(H)| ≤ d |P| − |E(L[P])| + |E(U[Q])| + b.

The subtraction counts a primary-primary edge at most once, even when it is unselected. The forty certificates check every allowed choice at d = 11, giving at most 63. Its slope is at most seven.

### The last representative

The exclusions leave only a seven-clique with seven matched leaves. Each selected edge missing the centers goes from a leaf to an exterior vertex z. That vertex cannot touch two leaves, since the resulting four-edge detour between their centers closes through the clique. Thus z must meet the six other centers by strength.

If such an edge exists, choose two of those centers. Every such exterior vertex meets one of them. Each has at most d − 7 slots beyond the support and z lies in both rows. These edges therefore number at most 2d − 15. Adding at most 7d − 21 edges incident to the clique gives the desired bound.

---

## 7. Eight or more matched edges

For any eight matched edges, each representative has seven clique centers with matched leaves and an eighth selected edge xy. Each center meets x or y. The diagrams omit leaves and show the prescribed contact counts.

<!-- fans -->

Each center has at least eight neighbors. The edges meeting h clique centers number at most hd − h(h − 1)/2 by subtracting the double count.

With h ≥ 7, no path of length four between distinct centers can have its three internal vertices outside. Six clique edges would close a ten-cycle. Hence no outside vertex touches two matched leaves. Call a vertex wide if it sees at least two centers. Every selected edge missing the centers has a wide end. Otherwise each end could meet at most two matched pairs, contradicting strength. In particular, a two-edge path on three distinct outside vertices cannot start at a wide vertex and end at one touching a center.

### If one end meets all seven centers

Add that end to the clique, keeping the other end as its matched leaf. With eight centers even a three-edge detour is impossible. Thus a wide end a of an outside selected edge ab has no neighbor outside the clique touching a center. In particular a sees no leaf and b sees no center. If a misses a center, b must see its matched leaf, violating the two-edge path restriction. So a sees all eight centers.

Two distinct such vertices would make a ten-cycle through the eight centers. Hence all remaining edges pass through a single vertex, adding at most d − 8 edges to 8d − 28.

### If neither end meets all seven centers

Both x and y touch the clique. Suppose y is wide. A selected outside edge disjoint from xy cannot have a bridge to xy. From its wide end, the bridge and one of the two selected edges would give the prohibited two-edge path. Nor can there be an outside selected edge xz with z distinct from y. The path y,x,z forces z to touch no center. Also x sees no leaf by the same restriction, so x is wide and must see every center as above.

Thus each wide end of xy meets every selected outside edge. If both are wide this adds only one edge. Otherwise the wide end has at least six center contacts and adds at most d − 6. The total is at most 8d − 27, within the target at every d ≥ 8.

---

## 8. What the verification establishes

The formal statements use a set of attainable sizes and its greatest element. The construction proves membership at every cap. Sections 2–7 give the upper bound for d ≤ 4 and d ≥ 11. The eight-pair proof applies at every degree. In particular, the latter rules out any obstruction with a matching of size eight, even in the middle range.

### A finite obstruction problem

If an upper bound fails, keep exactly T(d) + 1 selected edges. Delete all vertices unused by those edges, retaining the induced ambient graph on the remainder. This preserves every bridge that could be needed and cannot create a cycle. For a maximum matching of the remaining selected edges, each of the k pairs uses two vertices and every other edge adds at most one. Thus at most T(d) + 1 + k vertices remain.

The table gives necessary ranges for k, without asserting that any obstruction exists. The lower ends follow from the inequalities of §§3 and 5. Every seven-pair representative requires degree at least seven. Section 5 excludes six pairs at caps five and six, and seven pairs at cap seven.

| Cap | Target | Edges to exclude | Matching size | Vertex limit |
|---|---|---|---|---|
| 5 | 22 | 23 | 5 | 28 |
| 6 | 28 | 29 | 5 | 34 |
| 7 | 34 | 35 | 5–6 | 41 |
| 8 | 39 | 40 | 5–7 | 47 |
| 9 | 45 | 46 | 6–7 | 53 |
| 10 | 54 | 55 | 6–7 | 62 |

### Relation to the research dossier

The accompanying dossier reports exact upper bounds throughout this table. Its low-degree calculations extend paired representatives by additional ambient edges, then examine possible exterior neighbors and the edges needed between them. Its higher-degree notes combine matching decompositions with separate enumerations. The computations reported there are outside the verified proof. The table records precisely which degrees still require an upper bound in Lean.

For the formal definitions and theorem statements see C10Profile in the Lean library, especially attained, exact_verified and profile_iff. The last theorem makes the exclusion of these bounded obstructions equivalent to the proposed complete profile. The proof map in lean/docs/c10-strong-clique.md links the mathematical steps to their modules. The dossier and its calculation records are in research/dossiers/c10-strong-clique.
