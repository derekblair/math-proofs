# Strong cliques in C₁₀-free graphs

Let F(d) be the largest size of a strong clique of edges in a finite simple graph of maximum degree at most d containing no ordinary cycle of length ten. We determine F(d) at every cap. The sharp linear formula F(d) = 9d − 36 holds for d ≥ 9. At d = 8 the answer is 39.

### The exact profile

| Degree cap d | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | d ≥ 9 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| F(d) = T(d) | 0 | 1 | 5 | 10 | 18 | 22 | 28 | 34 | 39 | 9d − 36 |

Every entry is attained. Extending the linear formula to d = 8 gives 36, three short of an explicit example. The key upper-bound step at caps seven through nine is to minimize the number of ambient edges spanned by a maximum matching.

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

## 5.1. Contacts of exterior vertices

The preceding count loses information when a root has many free slots but its exterior neighbors must also use slots at other support vertices. We retain the lower and upper graphs L and U. For each support vertex x write X(x) for its selected exterior neighbors.

Take z in X(x). If x misses a pair in U, then z must meet one of its ends. If saturation or an eight-edge path from x rules out one end, the other is forced. Also x itself is always a forced contact of z. This gives three further tests.

### Bounding a row

A contact y forced for every member of X(x) gives |X(x)| ≤ d − deg in L at y. Two forced contacts joined by an eight-edge path in L make X(x) empty. If instead two distinct members of X(x), with their forced contacts, complete a ten-cycle, then |X(x)| ≤ 1.

There is also a way to charge a pair before knowing which end is used. Suppose that for each pair either x has a neighbor in it in L, or both ends have eight-edge paths from x. In the latter case z cannot meet either end, so x itself must meet the pair in G. If X(x) is nonempty, this uses at least k distinct support neighbors of x. Hence

> |X(x)| ≤ max(0, d − k).

### Incompatibilities between rows

For two roots x and y, a common exterior neighbor is impossible if the forced contacts together contain the ends of an eight-edge path. Distinct exterior neighbors are impossible if their forced contacts complete a ten-cycle, or if x and y are mates. When both tests succeed, branch on which of the two rows is empty. The ten-cycle test checks all ten labels for distinctness, including the exterior vertices.

Reserve degree slots at a subset A of support vertices as on the preceding page. Count eligible edges in L, eligible edges in U outside L avoiding A, the slots at A and the row bounds outside A. This pays for all selected edges. On an optional ambient edge we may also stop if its presence realizes an earlier excluded representative by a permutation preserving the selected pairs.

| Cap | Pairs | Representatives | Transfers | Terminal counts | Bound |
|---|---|---|---|---|---|
| 5 | 5 | 238 | 947 | 373 | 22 |
| 8 | 7 | 41 | 106 | 45 | 39 |
| 9 | 7 | 41 | 134 | 48 | 45 |
| 10 | 7 | 41 | 101 | 46 | 54 |

Each terminal count may include row incompatibilities. The first line completes the upper bound at cap five. The other three remove seven pairs from the middle range.

---

## 5.2. Five pairs at cap eight

Suppose that d = 8, k ≤ 5 and H has at least forty edges. We first sharpen the density bounds of §3. For a graph of order n we may extend it to an edge-maximal ten-cycle-free graph K. The path argument there applies to any missing edge xy of K and gives

> degree of x in K + degree of y in K ≤ 9 + 2(n − 10).

### Eleven vertices

On ten vertices there is a pair with degree sum at most nine. With the cap, all degrees sum to at most 9 + 8 · 8 = 73, giving at most 36 edges. On eleven vertices choose an endpoint x of a missing edge in K of degree r ≤ 5. If r ≤ 3, deleting x leaves at most 36 edges of the original graph, so its total is at most 39.

If r is four or five, each of the 10 − r vertices other than x missing x has degree at most 11 − r in K. The sum of degrees in the original graph is then at most

> r + 8r + (10 − r)(11 − r) ≤ 78.

### The only possible large piece

Use the deletion set R and pieces from §3. If all pieces are singletons or empty, a cover of five vertices is necessary. All five must have eight selected neighbors outside the cover, with no ambient edges inside. The exclusive-neighbor argument of §4 gives at least five common neighbors for each consecutive pair in any cyclic order. Five distinct choices close a ten-cycle.

Otherwise some piece of order m with h = ⌊m / 2⌋ positive contributes at least 8h selected edges. For m ≤ 8 the complete graph bound falls short, and orders ten and eleven have just been ruled out. Thus there is a nine-vertex set S with at least 32 selected edges.

An exterior vertex x has at most one neighbor in S. Indeed, extend the graph on S and x to a maximal K as above. Any two vertices of S have degree sum at least 32 − 21 = 11 since removing them leaves at most 21 edges in S. Thus S is a clique in K. Two contacts at x would leave no pair with degree sum at most nine.

No selected edge can avoid S, since at most two contacts could cover at most sixteen of its selected edges. If R is empty, the remaining pieces contribute at most three edges and the total is at most 36 + 3. Otherwise R is a singleton and the other pieces have order at most one. Every selected edge then lies on S together with R, again impossible on ten vertices.

---

## 5.3. Six pairs at cap ten

Suppose k ≤ 6, d = 10 and at least 55 edges are selected. On ten vertices with minimum degree at least three, take a maximal extension K as in §5.2 and choose an endpoint of a missing edge of degree r ≤ 4. The sum of degrees in K is at most

> r + 9r + (9 − r)² ≤ 66,      since r is three or four.

On eleven vertices, delete a vertex of degree at most three if there is one. This gives at most 37 + 3 edges. Otherwise delete a vertex of degree at most five, leaving minimum degree at least three, for at most 33 + 5 edges. At orders twelve and thirteen successive deletions of vertices of degree at most six and seven respectively give bounds of 46 and 53.

If any piece has positive index h, one must have at least 10h − 5 selected edges. Otherwise summing the strict inequalities gives at most 54. The only possible order is nine, with at least 35 selected edges. If r = |R| ≤ 1, the remaining pieces contribute at most 5(2 − r) edges, giving at most 36 + 10r + 5(2 − r). If r = 2, every other piece is trivial. The contact argument of §5.2 again puts every selected edge on at most eleven vertices. Both bounds fall short.

### A six-vertex cover

Thus R covers the edges and has six vertices. Define m, b and u as in §4 using cap ten. Put t(x) = b(x) + u(x). Then m + ∑ u(x) ≤ 5 and ∑ t(x) ≤ 10.

If some t(x) ≥ 3, removing x leaves at most two ambient edges within R. Choose a pentagon of nonedges there as in §4. Each remaining t(y) is at most three since t(x) + t(y) ≤ 6, counting xy at most twice. Some consecutive pair has both deficits at most two. Otherwise the five consecutive sums are at least three each, contradicting a remaining total of at most seven.

If all deficits are at most two, the graph on R has maximum degree at most two. A deletion leaving at most two edges suffices. Otherwise some x has two neighbors y,z. Write A for the other three vertices. If y meets a vertex a of A, choose b in A missing a, and let c be the third. Then x,a,b,y,c is a pentagon of nonedges. The same order works if y misses A and ab is any nonedge there. If A is a triangle, its vertices miss y,z and yz is absent since m ≤ 5. Use x,a,y,z,b instead.

In both cases each consecutive pair has at least four common exterior neighbors by §4, and one pair has at least five. Choose distinct neighbors for the other four first and then for this pair. The resulting ten-cycle excludes 55 edges.

---

## 5.4. Five pairs at caps six and seven

Let d = 6 or 7. Suppose H has matching number five and exactly 6d − 7 selected edges, one more than the target. For a set S of n vertices write e and g for the selected and ambient edge counts inside S. For v outside S let t(v) count its ambient contacts in S. The degree budget gives

> ∑ t(v) ≤ dn − 2g.

A selected edge xy outside S requires a cover of its e edges by the contacts of x and y, by strength. Let a be the number of distinct contacts. Each contact has at most d − 1 slots inside, and the other vertices can see only contacts by selected edges. Thus

> 2e ≤ a(d − 1) + (n − a)a,      a ≤ t(x) + t(y).

Substitution shows that a ≥ d − 1 in each row below. Consequently an outside vertex x with b selected neighbors outside S needs a total of at least t(x) + b max(0, d − 1 − t(x)) contacts, counting x and those neighbors.

| Order at most | Cap | Selected edges at least | Available contacts at most |
|---|---|---|---|
| 7 | 6 | 17 | 8 |
| 7 | 7 | 21 | 7 |
| 9 | 6 | 21 | 12 |
| 9 | 7 | 28 | 7 |

### Seven vertices

In either of the first two rows there are at least four selected edges wholly outside S, since at most dn − e selected edges meet S. Two disjoint ones exceed the contact budget. Also b ≥ 3 implies t(x) ≤ d − 3, so x and three neighbors need at least d + 3 contacts, again impossible. With all outside degrees at most two, a fixed outside edge meets at most three outside edges counting itself. This rules out both rows.

### A ten-vertex test

For any ten-vertex graph J under consideration extend it to a maximal K as in §5.2. Among missing edges in K take one of maximum degree sum, with degrees r ≤ s. Thus r ≤ 4, and the 9 − s ≥ r nonneighbors of the second endpoint other than itself have degree at most r. In J at least max(1,r) vertices have degree at most r. Their total deficit from d is at least max(1,r)(d − r).

---

## 5.5. Excluding the large pieces

On ten vertices with at least 5d − 7 selected edges we claim g ≤ 6d − 10. At cap seven, 33 ambient edges would leave total deficit at most four, impossible by the test. At cap six, 27 ambient edges leave at most six, so r ≤ 1. Delete a vertex of degree at most one. Nine vertices with at least 26 ambient and 22 selected edges remain. Only two contacts are available, so no selected edge avoids the nine by §5.4. The total is at most 54 − 26 = 28.

### Eleven vertices containing all selected edges

Delete any vertex of minimum selected degree m. The ten remaining vertices induce a selected graph J of minimum degree at least m − 1. At cap seven the deficit is 2m. For 0 ≤ r ≤ 4 and m ≤ r + 1 this is less than max(1,r)(7 − r), a contradiction.

At cap six we have 3 ≤ m ≤ 5 by the ten-vertex bound and the degree sum. The deficit in J is 2 + 2m. If r = 2 then m = 3 and the two low vertices together with the deleted one cost nine units of deficit in the original eleven, which have just eight. If r = 3 then m = 4 by the test.

Suppose r = 4 and m ≤ 4. Let a,b,c count the vertices in K of degree at most four, exactly five and at least six. Then 2a + b ≤ 10, so c ≥ a ≥ 4. The endpoint of degree four sees all c vertices. Thus a = c = 4 and b = 2. Equality forces the six vertices in the first two groups to retain their K-degrees in J. They all see the last four. Those four are saturated. Two neighbors of the deleted vertex on the six-side can be joined by a path of length eight in this complete bipartite graph, closing a ten-cycle.

In all surviving cases m is four or five and r = m − 1. At least m − 1 neighbors of each minimum vertex also have degree m, by the test applied after deleting it. For m = 4 there are exactly four minimum vertices and the others have degree six. For m = 5 there are eight minimum vertices and three of degree six. At most one edge per minimum vertex crosses between the classes. The sixes therefore span at least 19 edges on seven vertices or five on three, both impossible.

---

## 5.6. Reduction to a five-vertex cover

Use the pieces of §3. If some piece has positive index h, at least one such piece contributes at least dh − (7 − d) selected edges. Otherwise the total falls short of 6d − 7. For h = 1,2 the complete graph bound falls short. Sections 5.4–5.5 exclude h = 3,5.

For h = 4 the piece S has order at most nine and e ≥ 5d − 7. In fact e ≤ 3d + 7. Otherwise fewer than d − 1 contacts remain. Every selected edge must then meet S, giving at most 9d − e in total. If the deletion set is empty the other pieces contribute at most three and we are done.

Thus the deletion set is a singleton x and all other pieces are trivial. We have e + t(x) ≤ 6d − 10 by the ten-vertex bound if S has order nine, or by 2e + t(x) ≤ 8d otherwise. In particular t(x) ≤ d − 3. At least three selected neighbors of x must be outside S. Together they require at least d + 3 contacts by §5.4, yet only 9d − 2e ≤ 14 − d are available. Thus all pieces are trivial and a cover of size five is necessary.

### Three full vertices

Write X for the ambient neighborhood of a cover vertex x outside the cover. Call x full when all d neighbors are outside and selected. With m ambient edges within the cover, the sum of selected exterior degrees lies between 6d − 7 − m and 5d − 2m. All five vertices are full at cap seven. At cap six at least three are full and the others have at least five selected exterior neighbors.

For a full p and another cover vertex q, let A and B be their respective exclusive selected neighbors, those outside the other’s ambient neighborhood. Every edge between A and B is present. Suppose both have size at least three and R = P ∩ Q is nonempty. A third cover vertex v cannot see both a in A and u in R, or both a in A and b in B. Indeed, for distinct a,a′,a″ in A and b,b′,b″ in B the respective ten-cycles are

> p, a′, b, q, b′, a″, b″, a, v, u, p

> p, a, v, b, a′, b′, a″, b″, q, u, p.

---

## 5.7. Closing the cover

Choose three full vertices x,y,z and call the others w,t. At cap seven every pair shares at least four exterior neighbors by §4. At cap six a full pair shares at least three, and a full vertex p shares at least two with any other q. If the latter intersection has size two, each exclusive set of §5.6 has at least three elements. Another full vertex sees at least three points of P and two of Q. It sees a point of A and a point of either R or B, since at most one member of Q is unselected. This contradicts §5.6.

### Two three-edge paths

If two full vertices x,y share just three points R, then z and w each see at least three points of X and three of Y. By §5.6 both see all of R and miss both exclusive sets. Thus X ∩ Y = Y ∩ Z = R. Form paths of length three from x to y and y to z via exclusive selected neighbors outside R. Choose distinct interiors at y and distinct interiors at x,z. The two groups are disjoint by adjacency to y. Close from z through w to x using two different points of R. This is a ten-cycle.

### Five intersections

We may now take |X ∩ Y| ≥ 4. Go around the order x,y,w,z,t,x. Distinct representatives of the five consecutive intersections give an alternating ten-cycle. If none exist, Hall’s theorem gives a deficient subfamily. All intersections have size at least three. A deficient four must therefore omit X ∩ Y and consist of four copies of a triple R. In this case all five see R. Use the two three-edge paths on w,z,t outside R and close through x via R. Both w and t have at least two choices outside R and z has at least three.

A deficient five requires all intersections to lie in R = X ∩ Y of size four. Use the two paths on x,y,w outside R. Both x and y have at least two choices there and w has at least one. The choices at y miss both x and w, and the choices at x,w miss y. Close through t using two different points of R, since w and t each see at least three of the four and x sees all four.

This excludes five matched pairs at both caps and completes the upper bound at cap six.

---

## 5.8. Six pairs at caps seven through nine

Among all maximum matchings choose one whose twelve endpoints span as few edges of G as possible. This choice gives an extra test for a root. For an endpoint x write y for its mate, S for the support and z for a selected exterior neighbor of x. Replacing xy by xz gives another matching of size six. Only the edges incident to the vertex being exchanged can change inside the support. Therefore

> |N(z) ∩ (S − {y})| ≥ |N(y) ∩ S| ≥ degree in L at y.

All neighborhoods here are ambient. An eight-edge path in L from x to v forbids z from seeing v. Thus if the vertices of S other than y that remain possible contacts are fewer than the degree of y in L, x has no selected exterior neighbor. This argument needs only the paths used for the exclusions. Relabelling the pairs preserves minimality because it leaves S unchanged.

### Counting the two ends together

Apply §5.1 and the new test to bound each row. Choose the vertices at which to reserve slots, possibly making this choice separately in different branches. Each matched pair has three possibilities. Its first row is empty, its second row is empty, or both rows have size at most one. Indeed, two distinct exterior ends would augment the matching. These cases can overlap.

At a terminal count, set the charge for each reserved row to zero. If the two remaining bounds are a,b then their combined charge is at most

> min(a + b, max(a, b, 2)).

Sum these charges over the pairs. Add the charge for reserved slots and the internal count from §5.1. This pays even for optional selected edges incident to two reserved vertices.

### Two nonadjacent roots

Suppose x and y are nonadjacent and each misses the mate of the other. Suppose also that L has an eight-edge path between x and y. Every exterior neighbor of one misses the other. The selected exterior neighbors at each end together with its matched partner are therefore exclusive. By §4 one of these sets has size at most three. In the corresponding branch its exterior row has size at most two.

---

## 5.9. The six-pair certificates

Of the 236 representatives, 235 are eliminated in one order at all three caps. An omitted edge would either close a nine-edge path or realize a previously excluded representative. A transfer gives a permutation of the twelve labels that respects the matching and carries each required edge into the enlarged support. The 235 checks use 582 such transfers and four applications of the two-root test. At cap seven two representatives use further splits on optional edges.

| Cap | Terminal counts | Upper bound |
|---|---|---|
| 7 | 262 | 34 |
| 8 | 257 | 39 |
| 9 | 257 | 45 |

### The last representative

Six centers form a clique and each has a matched private leaf. Any extra edge on the twelve labels gives an earlier case. Replace the center edge between the affected pairs by the extra edge. Up to permutations the result depends only on whether the new edge joins two leaves or a center and a leaf. Both occur among the 235.

Every selected edge missing the centers must now join a leaf to an exterior vertex. Call such an exterior vertex a carrier. Write Cᵢ and Lᵢ for a center and its matched leaf. If Lᵢx is selected, strength with each other matched pair implies that x sees either the center or the leaf in every pair.

Suppose distinct carriers x and z see leaves Lᵢ and Lⱼ with i ≠ j. Choose distinct a and b outside i and j. Form a path from Cᵢ through Lᵢ and x to Cₐ, inserting Lₐ if x misses Cₐ. Similarly go from Cⱼ through Lⱼ and z to Cᵦ. These disjoint paths have length three or four. Connect Cᵢ to Cⱼ and Cₐ to Cᵦ by clique edges. For each path of length three, lengthen one connector by inserting a spare center, using different connectors and centers if necessary. This gives a ten-cycle.

One carrier contributes at most six selected edges missing the centers. With several carriers, all see just the same leaf among the six. Each sees all five other centers. Any one of these centers already sees the other five centers, so there are at most d − 5 carriers. Thus at most six edges miss the centers. The total is at most 6d − 15 + 6 = 6d − 9, within the stated bounds.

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

## 8. Assembling the sharp bound

Suppose there are more than T(d) selected edges. Keep exactly T(d) + 1 and restrict the ambient graph to their endpoints. This preserves all bridges needed for strength and cannot create a cycle. If a maximum selected matching now has size k, its edges use 2k vertices and each additional edge introduces at most one. Thus at most T(d) + 1 + k vertices remain.

Sections 1 and 2 handle caps at most three. At every larger cap the following table gives the possible matching sizes after the initial bounds and identifies the arguments that exclude them. For caps four through ten the lower ends follow from §5. Seven matched pairs require degree at least seven. Section 7 handles every matching of size at least eight.

| Cap | Matching sizes below eight | Sections giving the upper bound |
|---|---|---|
| 4 | 5 | 5 |
| 5 | 5, 6 | 5.1, 5 |
| 6 | 5, 6 | 5.4–5.7, 5 |
| 7 | 5, 6, 7 | 5.4–5.7, 5.8–5.9, 5 |
| 8 | 5, 6, 7 | 5.2, 5.8–5.9, 5.1 |
| 9 | 6, 7 | 5.8–5.9, 5.1 |
| 10 | 6, 7 | 5.3, 5.1 |
| At least 11 | 0 through 7 | 3–4, 6 |

This exhausts the possibilities. Together with the constructions it proves F(d) = T(d) for every nonnegative integer d.

### Formal statement and verification

The Lean theorem C10Profile.exact_verified states that T(d) is the greatest element of the set of attainable sizes at cap d. Theorem exact_linear specializes it to 9d − 36 for d ≥ 9. The reduction to small graphs occurs inside the proof. The theorem itself has no order or matching restriction.

The proof map in lean/docs/c10-strong-clique.md links each step to its module. The Lean kernel checks the paths, permutations, counts and coverage of the finite certificates. The separate computations in research/dossiers/c10-strong-clique record how the cases were first studied. No correctness claim about an external search routine is needed.
