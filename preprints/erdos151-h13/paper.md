# Erdős #151 at H = 13

## K₄-free graphs and a local condition on four-cliques

For a finite simple graph G, a clique transversal meets every inclusion-maximal clique with at least two vertices. Write τ(G) for its minimum size. Let H(n) be the minimum independence number among triangle-free graphs on n vertices.

> Theorem    If G is K₄-free and H(n) = 13, then τ(G) ≤ n − 13.

The proof in §179 has no order restriction. Sections 184–187 and 196–213 extend it to hosts with four-cliques. In particular it suffices that each undetermined four-clique has two vertices each incident to at most six edges in triangles.

Lean checked both conclusions using the price certificates of §§828–831. Sections 842–843 give the scope. Sections 844–992 study the copy, contact and endpoint tests, including a counterexample to the unrestricted budget 56 in §925 and a correction to §967. Sections 993–1042 give a conditional proof of the four tests of §169. Sections 1043–1054 prove three floors and the price inequalities. Sections 1055–1066 reduce the four tests to three local coverage hypotheses. Those tests and general Erdős #151 remain open.

### 1   From a free set to a transversal

Call an edge lone if it lies in no triangle of G. A free set contains neither a triangle nor a lone edge. Its complement meets every nonsingleton maximal clique. Indeed, if such a clique lay inside the set, it would have exactly two vertices. Their edge is not lone, so a common neighbor extends the clique, a contradiction. In a K₄-free graph the converse holds too, since every triangle and every lone edge is maximal.

An open neighborhood in G is free. A triangle there would give a K₄ with the center, and every edge there belongs to a triangle with the center. A vertex of degree at least 13 therefore proves the desired bound.

### 2   The coloring case

A good coloring partitions the edges into red and blue with no triangle of either color. Add every lone edge to the red graph. A new triangle would contain an edge that was lone in G, which is impossible. Since H(n) ≥ 13, the augmented red graph admits an independent set of at least 13 vertices. It contains no lone edge, and any triangle inside it would be entirely blue. This gives a free set.

It remains to treat maximum degree at most 12 and no good coloring. By finiteness, select a subgraph F minimal under edge deletion among those with no good coloring. Keep the same vertex set. A vertex incident to an edge of F is called active.

---
# Anchors and minimal cores

## Every active vertex has at least eight neighbors in the core

### 3   The gluing rule

Let A be a set of anchors and R a disjoint residual set. Require that no lone edge joins an anchor to any vertex of A ∪ R. Also require that the neighbors of each anchor in A ∪ R are independent in G. Call this pair legal.

If S ⊆ R is free, then A ∪ S is free and has size |A| + |S|. A forbidden edge or triangle cannot lie entirely inside S. A lone edge touching an anchor violates the first rule. A triangle touching one joins two of its retained neighbors, violating the second.

### 4   Extending a coloring across one vertex

Deleting all edges at an active vertex b gives a good coloring by minimality. The link L at b is F on the neighbors of b. Assign red to the spokes from b to a set I and blue to the others. This works if I contains no red edge and its complement in L contains no blue edge. In particular a partition with at most one internal edge always works. Give the part containing that edge the opposite color.

Suppose L has at most seven vertices. Choose v of maximum link degree. Enlarge its independent neighborhood to a maximal independent set I avoiding v. Let T consist of the other vertices besides v and I. Each vertex of T sees I. If T had at least four vertices then |I| ≤ 2 and the maximum degree is at most two. No vertex of I can have two neighbors in T. Such a vertex would have degree two, forcing I to equal the neighborhood of v and giving it v as a third neighbor. Hence |T| ≤ 3.

If T spans at most one edge, use I and its complement. Otherwise its edges form a path of length two by triangle freedom. Move the middle vertex to I. It has at most one neighbor in I since the maximum degree is at most |I| ≤ 3. Now the other part is independent. This proves the extension in all cases, a contradiction.

Thus the minimum active degree is eight. Deleting a single core edge and trying each color also shows that it has two distinct common neighbors, one closing a triangle of each color. In particular, if the host has maximum degree D, each active vertex has at most D − 8 incident lone edges.

---
# Choosing two anchors

## A pair outside the opposite neighborhood

### 5   Why two retained neighbors always exist

Choose an edge xy of F. At x consider the F-neighbors other than y that are not G-neighbors of y. Call this set P. We claim P contains a G-independent pair. Otherwise P is a clique in a triangle-free neighborhood and has size at most two. In the link at x, P together with y then spans at most one edge. All other link vertices are common G-neighbors of x and y, an independent set since G is K₄-free. The extension argument on page 2 gives a contradiction.

Keep such a pair at each end. Delete the G-neighbors of each endpoint except for its pair. This deletes both anchors. Both pairs survive because each misses the opposite neighborhood. All d common G-neighbors of x and y are deleted twice in this count. With degrees measured in the host, the residual size is at least

> n − deg(x) − deg(y) + 4 + d.

The neighbors of each anchor in the union of anchors and residual are its retained pair and the other anchor. They are independent, and all retained anchor edges belong to F. Thus the gluing rule applies. At any retained vertex z of the pair at x, the deletion removes x and at least two common F-neighbors of x and z. With maximum degree 12, z has residual degree at most nine and at most four incident original lone edges.

### 6   Finding the edge by the triangle count

Assign a rational variable to each core edge and impose a zero sum on each triangle. If a nonzero solution existed, the zero edges would form a proper subgraph admitting a good coloring. Color the positive edges red and the negative edges blue. A monochromatic triangle must have three zero variables by the equations, contradicting the coloring of the zero edges.

The linear map of triangle sums is therefore injective. This is Seymour’s sign argument [3]. There are at least as many triangles as edges. Summing the number of common core neighbors over edges counts each triangle three times, so some edge has at least three common neighbors. Its ambient count d is at least three too. At n ≥ 65 this leaves at least 48 vertices. Retain exactly 48 including z.

---
# Residual transfers

## The earlier two-bound argument and the protected-vertex test

### 7   The protected-vertex test

Suppose G on R admits a good coloring. Add all edges in R that are lone in G to both colors. An independent set of either augmented color is free in G, as on page 1. For v in R write q for its degree on R and l for the number of incident original lone edges in R. Its two augmented degrees add to q + l.

Suppose every m vertices of either augmented color contain an independent k-set. If no free (k + 1)-set exists, each augmented degree is at least |R| − m. Otherwise a vertex has m other nonneighbors and extends an independent k-set among them. For comparison, the original transfers use R(3,8) ≤ 28 and R(3,10) ≤ 41 [1, 2]. Pages 10–11 remove the first input.

> If q + l < 2(|R| − m) at one vertex, a free (k + 1)-set exists.

| Residual | m | k | Cutoff | Cap on q + l | Free size |
| 34 | 28 | 8 | 12 | 11 | 9 |
| 35 | 28 | 8 | 14 | 8 + 4 | 9 |
| 48 | 41 | 10 | 14 | 9 + 4 | 11 |
| 49 | 41 | 10 | 16 | 10 + 4 | 11 |

At 35 and 49 an active vertex suffices. Its lone degree is at most four. A larger q than indicated already gives the desired free set by taking a neighborhood.

### 8   Residuals without a good coloring

When working inside R choose its own minimal core. If a free h-set is missing, every degree in R is at most h − 1. At size 28 a good coloring gives eight directly. Without one, the core has a vertex of degree at least eight. At 34 or more, to get nine in the uncolorable case, keep three independent core neighbors of one anchor. Such a triple exists in any triangle-free set of six vertices. This costs at most 1 + 8 − 3 = 6, leaving 28 for eight more.

At 41, a good coloring gives ten directly. Otherwise the same deletion costs at most seven. A retained neighbor in the remaining 34 has q + l ≤ 9 + 1. At 47 or more, to get eleven, use page 3 at degree cap ten. This leaves at least 34 including a retained vertex with q ≤ 9 because it loses an anchor, and l ≤ 2 by the core degree bound. The nine-set argument and gluing finish the transfer.

---
# Ruling out cubic cores

## A wheel with four or six spokes

### 9   A cycle in the link

Suppose every edge of F has exactly three common F-neighbors. Each active vertex then has a cubic, triangle-free link of size at most twelve. Fix such a vertex p. We will find a wheel with center p and alternate two colors on its spokes. All edges and triangles on this page and the next are in F.

If the link has a square, its diagonals are absent by triangle freedom. Otherwise fix a vertex a of the link and follow all nonreturning paths of length three starting at a. There are 3 × 2 × 2 = 12 paths. Each ends outside a and its three neighbors. Two paths through the same first neighbor cannot meet again, since this would give a square.

The twelve endpoints occupy at most eight places. A repeated endpoint therefore gives two paths through different first neighbors. The intermediate vertices at distance two differ, since a repetition there would also give a square. The paths form a hexagon. Every chord would give a triangle or a square. This produces the desired induced even cycle in either case.

### 10   Crossing the link of a rim vertex

Fix a rim vertex a. In its own link L, the center p has three neighbors. We claim that no partition of L minus p with neighbors of p on both sides can separate the sides without a crossing edge.

Suppose such a partition exists. On either side take z adjacent to p. It has a neighbor x other than p on that side, and x misses p by triangle freedom. All three neighbors of x lie on this side. At most two can see p, since the other side contains a neighbor of p. Hence x has a neighbor y missing p. All three neighbors of y are on the same side too. The neighborhoods of x and y are disjoint since x and y are adjacent.

> Each side has at least six vertices. With p this would require at least thirteen.

This cut argument will supply a different unused incidence for every spoke that needs one. The order bound used here is the maximum host degree twelve. The argument does not depend on a classification of cubic graphs.

---
# Matching triangles to edges

## Extending the alternating spoke colors

### 11   The count for Hall’s theorem

Call a triangle open if it uses at most one spoke. Every other triangle already has opposite spoke colors since the rim is induced. Each spoke occurs in at most one open triangle. Its other two triangles use the preceding and following rim edges.

Take any family U of open triangles. Let E be their nonspoke edges and k the number of spokes used. There are 3|U| − k incidences of U with E. Each edge of E belongs to three triangles in all. We claim that at least k of the available incidences lie outside U.

Orient the rim cyclically. For each used spoke pa, let b be the successor of a. If ab belongs to E, charge the incidence of ab with the triangle pab. This triangle is outside U.

Otherwise the open triangle paz using pa has az in E. Split the link at a, after removing p, according to whether ax belongs to E. The vertices z and b are neighbors of p on opposite sides. By page 5 some link edge xy crosses, with ax in E and ay outside E. Charge ax with triangle axy. It lies outside U and avoids p.

The two kinds of charges cannot coincide because only the first triangle contains p. First charges have different oriented rim edges. A collision of two second charges would use an edge between two rim vertices. This must be the forward edge of one of them, who would have used the first rule.

> Hence 3|U| − k + k ≤ 3|E|. Hall’s theorem gives distinct nonspoke edges.

### 12   Propagating the colors

Match each open triangle to its own edge as above. Whenever a triangle has a colored edge but its matched edge is uncolored, give the latter the opposite color. Only that triangle can initiate the coloring of its matched edge. Thus at termination every triangle touching a colored edge contains both colors. The remaining uncolored graph is a proper subgraph, so minimality supplies a good coloring there. This contradicts the choice of F.

By page 3, if every edge had at most three common neighbors the mean would force equality throughout. We just excluded equality. Thus some edge has at least four, and the two anchors leave at least 48 vertices for every n ≥ 64.

---
# The cost of a star deletion

## A budget of 22 leaves at least 41 vertices from order 63 on

### 13   The cost of a star

Suppose no legal pair retaining two core neighbors at one end costs at most 15 vertices and no legal star retaining a core neighbor at its center costs at most 22. The budget on page 3 implies that every F-edge has at most four common G-neighbors. A mark v in the link at b has degree equal to the number of common F-neighbors of bv. Call marks of degree 2, 3 and 4 low, middle and high. A high edge has exactly the same four common vertices in G and F.

Choose a G-independent subset J of the link at b and take distinct leaves a and c in J. Use b, a and c as anchors. Delete b and all its G-neighbors outside J, at cost at most 13 − |J|. The retained neighbors of b belong to J. For each leaf keep an independent pair of F-neighbors outside the closed G-neighborhood of b, as on page 3. Delete the leaf and its other neighbors outside that closed neighborhood. Its neighbors in the union of anchors and residual lie in its pair together with b. This gives a legal deletion.

Let d(a) be the number of common G-neighbors of ba. The leaf block costs at most 1 + 12 − 1 − d(a) − 2 = 10 − d(a). Write r for the overlap between the two leaf blocks. For |J| ≥ 3, a third member of J survives. A cost of at most 22 would give the required star. Thus for such J we have

> |J| + d(a) + d(c) + r ≤ 10.

### 14   The overlap test

For a high mark v at b take J to be the four common vertices X of bv. This is G-independent. Thus d(a) + d(c) ≤ 6. If one mark in X is high, the other three must be low.

If a and c are middle at b, then both ambient counts are exactly three. In the link at v they cannot have a common neighbor z other than b. Indeed, z misses b in G, since otherwise it adds a fourth common neighbor of ba. It cannot be one of the three in F because X is independent. Each leaf has at least 8 − 1 − 3 = 4 candidates for its pair. Avoid z and choose a pair among at least three others. Both blocks then delete z, contradicting the displayed inequality.

---
# Counting high and low marks

## A direct argument in each link

### 15   The vertices outside the common set

At b fix a high mark v. Besides v and the four vertices X, the link has a set Z of marks missing v, called the zone. Since the ambient count at bv is already full, Z is exactly the pool on page 3. It has at least three vertices. A G-independent triple in Z would save one deletion at b, bringing the pair cost down to 15. Thus the zone has size at most five.

Any z in Z with d(z) = 4 sees all other vertices of Z in G. Otherwise v, z and a common nonneighbor in Z give an independent triple with two leaves of score four, contrary to page 7. The others are then G-independent, so |Z| = 3.

### 16   If there are two high marks

If a high x lies in X, the other three in X are low. Interchange x and v. The other three common neighbors of bx are also low and lie in Z by triangle freedom. No further high can occur in Z, since that would give |Z| = 3 with all three low. Thus there are exactly two highs and at least six lows.

Suppose instead that a high z lies in Z. It sees both other members of Z in F because bz too has full ambient count. As above no third high can occur, since among any three highs two would be adjacent. At least two of the four link neighbors of z belong to X. Each of these sees only v and z in the link. It cannot see a further member of X by independence, or either other member of Z by triangle freedom. These are two low marks.

### 17   A unique high with at most one low

There must be at least seven F-edges from X to Z. Each element of X sees v and has all its other link neighbors in Z. With |Z| = 3, at most five such edges fit. In fact Z has at least two internal F-edges. Otherwise the partition into X and Z together with v extends the omitted star coloring by page 2. Hence at most 3 × 3 − 4 incidences remain.

With |Z| = 5, each zone vertex sees at least two others there in G. Otherwise it misses at least three, including an independent pair. Its ambient count at b is at most three, leaving room for at most one neighbor in X. Thus |Z| = 4. The link has order nine and cannot be balanced, since its degree sum would be 27.

---
# Charge conservation

## Excluding the mixed case

### 18   Why every receiver has spare capacity

Let D(b) be the number of low marks minus the number of high marks. By page 3 the sum of D is at most zero. By page 8 every negative site has one high mark v and no lows. Send one unit from b to v. The four common vertices X are all middle at b. By page 7 their neighbor sets in the zone at v opposite b are disjoint. Each is nonempty, so the zone has size at least four. It has at most five places. Thus at least three of the four sets are singletons, giving at least three low marks at v.

With only one high, D(v) is at least two. With two highs they must be adjacent since the zone has size at least four. Then D(v) is at least four. Each receiver therefore has D(v) strictly greater than its inflow, since every unit arrives along a distinct high edge.

Add the sent units to D and subtract the received units. The new values are nonnegative, strictly positive at receivers, and their sum is unchanged. Thus there are no receivers or senders, and D is identically zero.

### 19   Coupling across a high edge

Page 6 supplies a high edge bv. Each endpoint must have two nonadjacent high marks and exactly two low marks. Its lows lie in X and both see the second high. If the two low pairs were disjoint, the two lows at v would be middle at b and share a zone neighbor at v, violating page 7. At a shared low x, the adjacent marks b and v are low. Balance forces a high mark at x, but the two lows there must lie in its independent common set. This proves that one of the two deletion budgets on page 7 is attainable.

<!-- paired-link -->

An independent finite check also finds this eight-vertex link after the matching tests. The formal argument above needs no enumeration.

---
# A single remaining input

## The short plans need only ten or eleven residual vertices

### 20   Narrowing the list of transfers

A short plan consists of legal anchors and a residual R satisfying one of the following conditions. An active vertex is incident to an edge of the original core F. The degrees q and l are measured as on page 4.

| Anchors | Size of R | Required information | Free size |
| 2 | 49 | R contains an active vertex | 11 |
| 2 | 48 | Retained vertex with q ≤ 9 and l ≤ 4 | 11 |
| 3 | 41 | No further restriction | 10 |

Pages 7–9 give either the second or third row at every order from 63 on, after trimming. The first row is also sufficient. For a good coloring on R the three rows follow from R(3,10) ≤ 41 [1], by the protected-vertex test or directly at size 41. For the other cases use R(3,8) ≤ 30, proved on page 11.

At size 41, if ten free vertices are missing then the degree cap is nine. Apply the two-anchor construction inside R at an edge of its core with at least three common neighbors. At least 41 + 4 + 3 − 18 = 30 vertices remain. They contain eight free vertices by the argument on page 4.

At size at least 48, if eleven free vertices are missing then the degree cap is ten. Apply page 6 to the new core to get at least four common neighbors. This leaves at least 48 + 4 + 4 − 20 = 36 vertices. A retained core neighbor has q ≤ 9 and l ≤ 2. The protected test with m = 30 gives nine in the colorable case. Otherwise one anchor with three retained neighbors leaves at least 30 for eight. Gluing finishes both transfers. Thus bound_from_41 uses only the larger of the two numerical inputs.

### 21   From order 65 on

Keep the full residual. For a pair the budget gives at least 50 vertices. Both retained neighbors at the first anchor satisfy the protected bounds on page 3 and they are nonadjacent. For a star we have at least 43 vertices and one protected vertex. Indeed, a third member of J survives and loses the center and all its common core neighbors with the center. Pages 14–15 prove the two colorable transfers without the 41-vertex input. Gluing then proves bound_from_65.

---
# Counting certificates

## Lower bounds on edges give upper bounds on Ramsey numbers

### 22   The recurrence

Let a triangle-free graph on n vertices have independence number at most k. For a vertex v of degree d delete v and its neighbors. The remaining graph Q has n − d − 1 vertices and independence number at most k − 1. Write M for the sum of the degrees, M' for its counterpart in Q and B for the sum of the degrees of the neighbors of v. Since these neighbors form an independent set, M' + 2B = M. Summing B over v gives the sum of squared degrees. Hence

> Sum over v of (M' + 2d²) = nM.

RamseyEdges supplies a table of triples (e,a,b). For every possible degree d ≤ k it checks that the previous row excludes Q or gives M' + 2d² ≥ ad + b. Thus (n − a)M ≥ nb. The test (n − a)·2(e − 1) < nb certifies M ≥ 2e by parity whenever a ≤ n. Zero entries are automatic. At k = 5 we also use the two arguments below. Lean checks the arithmetic and proves R(3,t) ≤ 24, 30, 37, 44 for t = 7, 8, 9, 10 respectively.

### 23   Two exceptions at k = 5

At order 14 we need 20 edges. With at most 19 there is a vertex of degree at most two. Degree zero or one leaves 13 or 12 vertices in Q, requiring at least 26 or 20 edges. Degree two leaves 11 vertices requiring at least 15 edges. Hence B ≤ 4. At most B − 2 of the 11 meet either neighbor of v. Among the other nine we can take four independent vertices by R(3,4) ≤ 9. Adding both neighbors gives six.

We follow the disjoint rows argument of [4]. Complete the graph to a maximal triangle-free graph. For n = 18 and k = 5 the local count on page 12 forces degree five everywhere. Two distinct vertices have at most two common neighbors, since deleting their closed neighborhoods leaves at most eight vertices by R(3,4) ≤ 9. The latter bound follows from R(3,3) ≤ 6 and parity at order nine.

Each vertex of Q has a label consisting of its neighbors in N(v). Each of the five rows of vertices carrying a particular mark has size four. The twelve nonempty labels have total size twenty. Some label is a singleton. Its row meets at most three other rows, so there are two disjoint rows. Page 12 gives the contradiction.

---
# Root neighborhoods

## The extension tests left open by the counting argument

### 24   Private vertices

Call a singleton label private. If an independent set I in Q uses only marks from T, then |I| + d ≤ k + |T| by adding the unused neighbors of v. Each row therefore has at most k + 1 − d private vertices. All labels are nonempty by maximality. Counting them once for a private vertex and at least twice otherwise gives

> 2n + d² ≤ B + d(k + 2) + 2,     with B ≤ dk.

To finish page 11, take a vertex z outside both disjoint rows. In the first row keep vertices whose marks other than its own belong to the label of z. At most 3 − |L(z)| are discarded, since any two rows meet at most once. By the inequality for I, z must see a kept vertex. Its label must be private by triangle freedom. The row has at most one such vertex. Thus all four vertices outside the two rows see the same private vertex in each. This contradicts the bound of two common neighbors.

### 25   Selecting a root

If some degree is below k, choose such a vertex whose neighbors account for at most half of the total deficit from k. An edge between deficient vertices has disjoint endpoint neighborhoods, and if no such edge exists each deficient vertex works. Then M' ≤ nk − 2dk. Otherwise the graph is regular. At order 28 a degree-five root gives B ≥ 34. The vertices of Q have total original degree at most 22·7, so M' ≤ 22·7 − 34 + 5 = 125. Parity lowers this to 124. At order 41 regular degree nine is impossible by parity. The table includes the improved lower bounds of §§54 and 87.

| Order | Degree | Vertices of Q | Edges in Q |
| 28 | 5, 6, 7 | 22, 21, 20 | 57–62, 49–56, 49 |
| 41 | 6, 7, 8 | 34, 33, 32 | 119–130, 109–121, 98–112 |

Only the second line is needed for bound_of_cases. For each row, deleting a second closed neighborhood in Q leaves fewer than r vertices, where r = 18 in the first row and r = 30 in the second. Thus degrees in Q are at least |Q| − r. The label and degree tests are explicit. The universal exclusions remain unproved.

---
# Nonextension certificates

## What can be ruled out without a complete census

### 26   Naming the marks

If x and y are nonadjacent in Q with no common neighbor there, maximality forces a mark in both labels. We also allow x = y, which asks only for a nonempty label. Call either request a demand. Two demands conflict if some endpoint of one is adjacent in Q to an endpoint of the other. They must receive different marks. At a vertex of degree eight in Q there is room for just one mark, so demands sharing that vertex must agree.

Start with d pairwise conflicting demands. Their witnesses name the d marks in some order. For each further demand, try each mark and discard the branch if two adjacent vertices would carry that mark. There is also a second kind of step. By page 12, any independent eight vertices see at least d − 1 marks. Given two distinct marks, place one of them on one of those eight vertices, trying all possibilities. If every branch closes, there is no extension. Lean proves this by induction on the list of steps.

### 27   The finite data

The graph lists come from [5]. On 34 vertices take the listed 129-edge graph. With at most 130 edges there is room for at most one more edge. The checker finds 13 possible positions that preserve triangle freedom and rejects the base and every addition. This covers all numberings of every residual containing the base. For 33 and 32 vertices we also reject five inputs with 118 edges and 39 with 104 edges, respectively. These counts refer to inputs before identifying isomorphic graphs.

### 28   A narrower search

Try minimum degree d first. If every such root violates M' ≤ 369 − 18d, each has more than half the total deficit in its neighborhood. Adjacent vertices cannot both do this. Move to a deficient neighbor w of degree b > d. Its neighbor sum is at most 9b + d − 9.

For d = 6 a violation gives M' ≥ 262 and B ≥ 50. Also M ≤ 6 + B + 34·9. Thus B = 50 and M = 362. The new root w leaves exactly 121 edges if b = 7 and 112 if b = 8. For d = 7 every neighbor has degree at least eight. Then M' ≥ 244 and B ≥ 56, while M ≤ 7 + B + 33·9. Hence 356 ≤ M ≤ 364. Now b = 8 and w leaves 108 to 112 edges. In every switch the old root gives a row of size d − 1. With minimum degree eight, page 12 already selects a degree-eight root.

On 34 vertices it suffices to prove that every minimal residual with at most 130 edges contains the base. Each edge of such a graph is the only edge on some nine vertices. Otherwise deleting it preserves the independence bound, and the edge table still gives at least 118 edges. This census and the exclusions for unlisted graphs on 33 and 32 vertices remain open.

---
# Counting before saturation

## A degree bound that applies to the augmented colors

### 29   Empty labels

Let A be a triangle-free graph on 43 vertices with no independent ten. By page 11 its degree sum M is at least 374. Every degree is at most nine and at least six, since the nonneighbors other than the vertex itself number at most 36. We prove that degree six is impossible. Completing A to a maximal triangle-free graph could change the degree in question, so we count in A itself.

Take a vertex v of degree six. Its graph Q has 36 vertices and independence number at most eight. Write t for the number of vertices of Q with empty label. Each has degree at most eight even in A, since all its neighbors are in Q. The other vertices of Q have degree at most nine. Adding the six neighbors of v and v itself gives

> M + t ≤ 36·9 + 6 + B = 330 + B.

By page 11, Q has at least 140 edges. Thus M ≥ 280 + 2B. Comparing the two lower bounds on M with the upper bound gives

> 44 + t ≤ B ≤ 50 − t.

In particular t ≤ 3. The private vertex bound on page 12 still holds, since it uses only the independence bound. At most 6·4 = 24 labels are singletons. The total of the label sizes is B − 6. Counting every other nonempty label at least twice gives

> 72 ≤ B − 6 + 24 + 2t,     hence 54 ≤ B + 2t ≤ 50 + t.

This forces t ≥ 4, a contradiction. The minimum degree bound of seven persists on any larger set by restricting to 43 vertices containing the specified vertex.

### 30   A star leaves at least 43 vertices from order 65

In a good coloring of this residual, suppose there is no free ten. Each augmented color then has no independent ten. Both degrees at the protected vertex are at least seven by §29, while their sum is at most 9 + 4 = 13. This proves the star transfer.

---
# Recoloring a link

## Two protected vertices give eleven free vertices

### 31   Opposite degree bounds

Let v and w be nonadjacent protected vertices in a colorable residual R of size at least 50. Suppose there is no free eleven. In every good coloring each augmented color has independence number at most ten. Every augmented degree is at least six, since otherwise at least 44 other nonneighbors supply an independent ten by page 11.

Choose the names of the colors so v has augmented red degree at most six. This is possible since its two augmented degrees sum to at most 13. At least 43 other vertices miss v in augmented red, including w. On these vertices augmented red has independence number at most nine. By §29, w has augmented red degree at least seven. This holds after any recoloring at w alone, since v misses w in the host.

The augmented blue degree at w is at least six. Equality must hold in the protected sum bound there. Thus w has nine neighbors in R, four joined to it by original lone edges. These four spokes can take either color. The other five neighbors form a triangle-free link L. If L has no red edge, paint all spokes red. The augmented blue degree drops to four, a contradiction.

### 32   Splitting the five neighbors

Fix a red edge xy of L. We seek at most two vertices independent in L whose complement contains no blue edge. Complete L to a maximal triangle-free graph. If a vertex has at least three neighbors, take the complement of its neighborhood. This has at most two vertices including the chosen vertex, so is independent. The neighborhood itself is independent.

Otherwise every degree is two. Indeed, by maximality all other vertices are at distance at most two, so one neighbor would not suffice. Choose z outside the union of the two neighborhoods of x and y. Take the two neighbors of z. The three remaining vertices are x, y and z, with no blue edge among them.

Paint the spokes to the chosen set red and all others blue. The independence conditions prevent new monochromatic triangles. The augmented red degree at w is now at most 2 + 4 = 6, contradicting §31. This proves the pair transfer and completes the proof from order 65 on.

---
# A single order to check

## An alternative to the Ramsey bound at orders 63 and 64

### 33   Why a degree bound would suffice

Suppose every triangle-free graph on 41 vertices with no independent ten has minimum degree seven or more. This gives the star transfer as on page 14. In the same class on 42 vertices the minimum degree is at least eight, by deleting a neighbor of the vertex in question. At 43 it is at least nine. Regular degree nine is impossible by parity, giving R(3,10) ≤ 43.

For the pair we have at least 48 vertices. Repeat §31 with 41 in place of 43. Each augmented degree is now at least five. If w has blue degree five, its other blue nonneighbors include v and number at least 42. Thus v has blue degree at least eight and red degree at most five. Reversing the argument gives red degree at least eight at w. Hence in every case the two degrees at w sum to 13. The recoloring in §32 still works, since a blue degree of four is impossible.

### 34   Fixing the root

In a counterexample to the proposed degree bound choose v of degree at most six. A maximal triangle-free completion gives v at least six neighbors by §24. Add just enough spokes of that completion to reach six, then complete away from v while preserving those spokes. Every other vertex has at most one empty label in its own count, corresponding to v. By §24 with two units of slack each has degree at least six.

Now Q has 34 vertices. Let D consist of its t vertices with empty label. By adjoining all six marks to an independent subset of D we see that t ≤ 8. As on page 14, B + 2t ≥ 50 and M' + B + t ≤ 312. Hence M' ≤ 270. Equality forces t = 8 and 24 private vertices, four for each mark.

Every vertex of D then meets each private group. Otherwise it joins four private vertices and five unused marks to make ten. Its degree in Q is at most eight, leaving at most two neighbors in D. But eight triangle-free vertices of independence number at most three need ten edges by page 11. This excludes equality.

Thus far Q has 118 to 134 edges. Check page 13 with six marks, allowing empty labels and demanding coverage only away from v. The 14 checks on the base and its single additions use only distinct endpoints and remain valid. The test on the remaining graphs, called Frozen34, is open.

---
# Private vertices and a new root

## Eliminating 134 edges and rows of length five

### 35   The empty group has a degree budget

Write Pₐ for the vertices with singleton label {a}, and p for the sum of their sizes. Any independent set in Q has size at most three plus the number of marks in its labels, by adjoining all unused marks. Thus D together with Pₐ has independence number at most four. The group Pₐ itself is independent.

If Pₐ has size four, every member of D meets it. Moreover, no two members of D have the same unique neighbor there. They would be nonadjacent by triangle freedom and could replace that neighbor to make five independent vertices. Hence at least 2t − 4 edges join D to each such group.

Let f count groups of size four. Degrees in Q are at most eight and at most nine minus the label size. Therefore

> M' ≤ 238 + t + p ≤ 256 + t + f.

At 134 edges we have t + f ≥ 12. Since t ≤ 8 and f ≤ 6, only t = 6, 7, 8 remain. The degree sum inside D is at least 6, 12, 20 respectively by page 11. Adding f(2t − 4) gives at least 54, 62, 68, each greater than 8t. This excludes 134 edges without a census.

### 36   A mark of degree six

A row of length five gives a neighbor w of v of degree six. Every nonedge at w is covered, so its neighbor degree sum is at least 50 by §24. Complete the graph to a maximal triangle-free graph. The degree at w stays six.

If v gains an edge, the sum at w rises to at least 51. The residual at w then has twice its edge count at most 312 − 51, hence at most 130 edges. If v stays at degree six, one of the two residuals has at most 130 edges by the opposite-root inequality on page 13. Thus a row of length five reduces to a saturated test at 118–130 edges. Section 54 improves the lower endpoint to 120.

---
# Pairs of marks

## The 133-edge case reduces to the small saturated test

### 37   Forced sizes

Assume all rows have length at least six. The degree bounds give M' + t plus the sum of row lengths at most 306. At 133 edges this forces t ≤ 4. By §35, t = 4 and all six groups have size four. Each row has length six. The remaining six vertices form a set Z of double labels since exactly twelve mark incidences remain. Each mark occurs twice in Z.

At 132 edges we can also exclude these same sizes. Assume M' ≥ 264. Let x, y and m be the internal degree sums of D, Z and the union P of the private groups. Write q and h for the numbers of edges from D to P and Z respectively. Then x ≥ 2, y ≤ 18 by the triangle-free bound, q ≥ 24 and x + q + h ≤ 32. Twice the degree sum in Q at P minus M' equals m − x − y − 2h. This gives m ≤ 120 + x + y + 2h.

### 38   A charge for each double label

Any two groups have at least three edges between them, or six vertices could be kept independent. For z in Z with label {a,b}, remove its r neighbors in D. The two groups together with the rest of D have independence number at most four, since z could be added. No pair occurs twice in Z, since two copies and one whole group would be independent.

On 12 − r vertices the degree sum is at least 40 − 10r by page 11. Each removed vertex meets both groups. The removed vertices are independent, so if their degrees inside D sum to s, restoring them adds at least 4r + 2s. Let e count edges between these groups, u and v their edges to D. Thus 40 + 2s ≤ 2e + 2u + 2v + x + 6r.

Write L for the sum of the six values of s. Each group occurs twice, so the terms 2u + 2v sum to 4q. Reserve six units for each of the nine unused pairs. We obtain

> 294 + 2L ≤ m + 4q + 6x + 6h ≤ 266 + 3x + 4h.

Since h ≤ 8 − x, we have x + 2L ≤ 4. Every edge from a nonisolated vertex of D to Z counts at least once in L. Each isolate in D sends at most two edges to Z. If x = 2 we need h ≥ 6 but h ≤ 4 + L ≤ 5. If x = 4, at most one isolate remains and L = 0, giving h ≤ 2 instead of h ≥ 4.

---
# Residuals containing the base

## Every addition through 132 edges is excluded

### 39   Accounting for the extra edges

Fix a spanning copy of the 129-edge graph from §27. Any new edge must join nonadjacent vertices with no common neighbor in that copy. In its numbering there are 13 positions. List the new edges in this order. Counting both orientations proves that the degree sum is 258 plus twice the list length.

Lean checks every sublist of length two or three. A collision at an endpoint is rejected only after checking a degree above eight. For every surviving sublist a permutation preserving the base takes the new edges to a certified list. Six explicit permutations suffice. The first two numerical columns count sublists before and after the degree check. The last three count representatives.

| Edges | Subsets | Kept | Old | Added certificates | Total |
| 131 | 78 | 66 | 11 | 4 | 15 |
| 132 | 286 | 166 | 12 | 26 | 38 |

### 40   Branching on a single incidence

For each mark keep two sets of vertices, required and forbidden. Placing a mark forbids it at every neighbor. A vertex of degree seven or eight has room for at most two or one marks respectively. Only a new placement consumes a place. A demand tries every possible mark, with one name sufficient for all still unused names by a permutation fixing the other marks.

We may also split on whether a given vertex carries a specified mark, checking both outcomes. A branch fails if an independent eight-set misses two distinct marks, or if a vertex and all its neighbors miss one mark. The second condition uses coverage away from the root. These arguments allow empty labels and do not require long rows.

### 41   The short saturated rows

All tests now concern graphs without a spanning copy of the base. In the saturated test of §36, six long rows are already covered by the long-row obligation. Otherwise one row has length five. The total s of all lengths is at least 44 by §24 and at most 45. The other five lengths are seven or eight. With p singleton labels, s + p equals 68 plus the sum of the excesses of label sizes over two. Thus p is 23 or 24, every private group has size three or four, and the total excess is at most one.

Every label is nonempty. A pair {a,b} cannot occur twice. Those two vertices together with all of Pₐ form an independent set seeing just two marks, so Pₐ has size at most three. The same applies to b, contradicting p ≥ 23. Thus all nonsingleton labels are distinct.

---
# Four short-row patterns

## Counting from the other end of a degree-six edge

### 42   No triple on the short row

Write w for the short mark and B for its row. Every vertex outside B has a neighbor in B by saturation. For each z in B let U(z) consist of those with z as their only neighbor there. Replacing z by U(z) keeps B independent, since all members of U(z) share a neighbor. Hence |U(z)| ≤ 4.

Let d be the sum of the five degrees in Q at B and c the sum of their label sizes. Counting the 29 outside vertices twice gives

> 58 ≤ d + Σ |U(z)| ≤ d + 20,     d + c ≤ 45.

Thus d ≥ 38 and c ≤ 7. If z carried three marks, all other labels on B would be {w} and |U(z)| would be four. Replacing z would give eight independent vertices seeing at most four marks, since the labels on U(z) avoid all three marks of z. This contradicts §35.

### 43   Which pairs can be absent?

Start with all ten pairs of the other five marks. In the table, letters a and b denote distinct marks different from w. Each private group has four members except the group in the last column, which has three. A juxtaposition such as wa denotes a pair. In the last line T is a triple of long marks containing a.

| At w | Triple | Pairs removed from the ten | Small |
| wa | none | ab | none |
| wa, wb | none | ab | w |
| wa | none | none | a |
| wa | T | both pairs in T containing a | none |

Indeed the pairs at w number five minus its private count. Subtract their number, p and the number of triples from 34 to count retained pairs. Without a triple, a mark on a pair at w must lose a pair or a private vertex to stay within eight. This gives the first three lines.

With a triple all groups are full and two pairs are missing. Each mark in T must lose an internal pair. Otherwise its four private vertices, both pairs through it in T and the triple would form an independent seven seeing just three marks. One pair cannot cover three marks, so both missing pairs lie in T. The mark a must lose a pair, so belongs to T. It must now lose two, as claimed.

---
# Constraints on long rows

## More exclusions without a census

### 44   Five empty labels

Suppose t = 5 and p = 24. Each full group needs at least six edges to D by §35, while D has internal degree sum at least four. This spends all 40 available incidences. In particular every group meets D in exactly six edges and no double label has a neighbor in D.

If a double {a,b} existed, D together with its two groups would have independence number at most four by §38. On these thirteen vertices the minimum degree must be four, since nine nonneighbors would contain an independent four. The sum of the five degrees at D would be at least 20 but is only 4 + 6 + 6. Thus all five nonsingletons carry at least three marks. This gives s ≥ 39 and M' ≤ 262.

### 45   Six or more empty labels

We claim p + t ≤ 28. If not, p ≤ 18 + f gives f + t ≥ 11, and §35 excludes 12 or more. Therefore every group outside the f full ones has size three. Each such group together with D has independence number at most four. For t = 6, 7, 8 the edge bounds on page 11 require 7, 10, 15 edges respectively in this union.

Write k for the applicable bound and x for the degree sum inside D. Group vertices are independent. Counting edges to each group therefore gives

> 8t ≥ x + f(2t − 4) + (6 − f) max(0, k − x/2).

Substituting f = 11 − t and the lower bounds on x in §35 gives minima 50, 60 and 66 respectively, each too large.

### 46   Which tests can still occur?

For long rows we also have M' + 2s ≥ 312 by restoring the root and marks and applying the 162-edge bound. Up to this point the lower endpoint for both tests is 118 edges. We next sharpen it by proving an edge bound at order twenty. The argument uses only triangle freedom and independence numbers. It applies even when the residual has no labeling.

---
# Counting exact deletions

## Why 118 edges would force 42 edges on twenty vertices

### 47   A refinement of the degree sum

Use the notation of §22. We count vertices whose deletion together with their neighbors leaves exactly q vertices and e edges. Put c = 1 for such a vertex and c = 0 otherwise. For each line below the edge table gives

> M' + 2d² + 2c ≥ ad + b.

At order q, if equality with the tabulated minimum e fails, parity supplies the two units. Sum over all vertices. With E edges there are at least (nb − 2E(n − a))/2 choices. The column on the right gives this count.

| n | k | E | a, b | q vertices, e edges | Choices |
| 34 | 8 | 118 | 12, 154 | 26, 69 | 22 |
| 26 | 7 | 69 | 8, 96 | 20, 42 | 6 |
| 27 | 7 | 77 | 10, 98 | 20, 42 | 14 |
| 20 | 6 | 42 | 6, 60 | 15, 25 | 12 |
| 15 | 5 | 25 | 2, 44 | 11, 15 | 5 |

The independence cap decreases by one at each step. The first two lines reduce the 118-edge exclusion to ruling out the graph on twenty vertices. The third line will give another useful bound.

### 48   Degrees at order fifteen

On fifteen vertices with 25 edges and independence number at most five, every degree is three or four. Indeed degree zero leaves a forbidden fourteen vertices and degree one would leave at least 26 edges. A vertex x of degree two has neighbor degree sum at most five, since its deletion leaves twelve vertices needing twenty edges. Thus x has a neighbor y of degree two. The other neighbor z of y has degree at most three. Deleting x and its neighbors leaves z with degree at most two, impossible on twelve vertices with independence cap four by R(3,4) ≤ 9.

A vertex of degree three has neighbor degree sum at most ten by the bound of fifteen edges at order eleven. Hence it cannot meet a vertex of degree five. But a vertex of degree five has neighbor degree sum at most eighteen and would need at least twenty.

---
# The four high vertices

## A triangle-free graph on twenty vertices with independence cap six

### 49   What 42 edges would require

Suppose there are 42 edges. Degrees d lie between two and six by deletion. For those five degrees, §22 gives lower bounds 84, 80, 82, 90, 102 on M' + 2d². The sum of M' + 2d² − 8d − 50 is eight by §22. Each term is nonnegative, and a degree of at most three costs at least six. There is at most one such vertex. Its neighbors would have degree at least four, contradicting the bounds of four and eleven on the neighbor degree sum at degrees two and three respectively.

A degree-four vertex has neighbor degree sum at most seventeen. It cannot meet a degree-six vertex, which would itself need neighbor degree sum at least thirty against a bound of 27. Thus four vertices have degree five and the other sixteen degree four. Call them high and low. A high vertex has at most two high neighbors since its neighbor degree sum is at most 22.

### 50   The clusters

The low neighbors of each high vertex form its cluster. The four clusters are independent and disjoint by the bound of seventeen. At a cluster vertex x the bound is attained. Deleting x and its neighbors leaves the graph of §48. Consequently any other low vertex has at most one common neighbor with x, and each high nonneighbor has at least one.

In particular, two vertices of one cluster cannot share another neighbor. Between clusters of nonadjacent high vertices there is a perfect matching. Indeed each cluster vertex must share a neighbor with the opposite high vertex, and that neighbor must be low. Thus nonadjacent high vertices have equal degrees within the high set. These degrees are one or two. A zero would force four clusters of five. If these degrees differed, a vertex with two high neighbors would have to meet all three other high vertices.

### 51   Excluding two disjoint edges

If the high vertices form two disjoint edges, the clusters cover all low vertices, with a perfect matching between any two clusters. Pick three clusters A, B, C. For fixed x in A, at most two other members are reached by a path through B then C or C then B. Choose another member avoiding both. Take this pair, the two vertices of B avoiding it and the two vertices in C matched to the excluded vertices of B. Triangle freedom and the choice of pair make these six independent. The remaining high vertex gives seven.

---
# Two squares and a contradiction

## Completing the 43-edge bound

### 52   The four remaining vertices

The high vertices form a square. Each cluster has three vertices. Call the four low vertices in no cluster the middle. Take two opposite high vertices. Their clusters form a side with three matching edges. Together with the middle they have independence cap four, since we may add both high vertices of the other side.

For nonadjacent middle vertices x,y, at least one matching edge on each side has both ends meeting the pair. Otherwise choose an endpoint avoiding x,y from each edge and add x,y. Triangle freedom makes one end see x and the other y. No cluster vertex sees two middle vertices. Such vertices would be nonadjacent and the matching edge just found would have to use their shared neighbor, by uniqueness of each contact with its cluster. Its other end would then make a triangle.

Thus each nonneighbor of x in the middle requires a distinct edge from x to each side. For middle degree d this gives 2(3 − d) ≤ 4 − d. So the middle also forms a square. Each opposite pair meets exactly one vertex per cluster, in matched pairs on each side.

### 53   The last two slots

Call the eight cluster vertices meeting the middle marked. Each marked vertex i sees its high vertex, its partner, a middle vertex x and one more vertex. The last must be in another cluster, by §§50 and 52. It is unmarked. Indeed, if it saw a middle vertex y, then y differs from x and cannot meet x. Otherwise i and y would share two neighbors, contrary to §50. Thus y is opposite x and already sees the partner of i, giving the same contradiction.

The eight edges just counted end at four unmarked vertices. Some unmarked vertex u therefore sees two marked vertices. Its other two neighbors are its high vertex and its unmarked partner. Choose a marked vertex j in its cluster. Take the opposite middle pair avoiding j and the high vertex opposite the one for this cluster. Together with u,j these give five independent vertices.

On the other side two matching edges remain after avoiding the middle pair. To prevent an independent seven, one of those edges must have both ends meeting u,j. They must meet different vertices by triangle freedom. But u can only meet a marked endpoint there and j only an unmarked one. Partners have the same status, a contradiction.

---
# The next edge count

## Equality at 119 edges and a budget for long rows

### 54   A regular residual

By §47 we now need at least 70 edges on 26 vertices and 78 on 27 for independence cap seven. At order 34 with cap eight at least 119 edges are necessary. For degrees four through eight, the lower bounds on M' + 2d² are respectively 226, 222, 228, 238 and 250. Each is at least 11d + 161 with equality possible only at seven. At 119 edges, summing gives equality since

> (34 − 11) · 238 = 34 · 161.

Thus every degree is seven. A short row would have degree sum 35, below the required 38. With long rows every label has size at most two by the degree bound after restoring the marks.

### 55   Reserve an entire row

Return to the notation of §35. Write x for the degree sum in D, g(i) for the private count at i and C(i) for the number of edges between D and that group. Every vertex in D sees each row. Reserve one row a, disjoint from D and all other private groups. Then

> x + t + sum of C(i) over i different from a ≤ 8t.

A full group costs at least 2t − 4. A group of size three misses at most two members of D, since any three contain an independent pair. A group of size two similarly misses at most five. If a group of three misses z in D, add z to that group and apply the bound of §35 on the rest of D. If z has degree d in D, this gives C(i) ≥ 2t − 6 − d.

For t = 7 we have x ≥ 12 and C(i) ≥ 5g(i) − 10. Thus p ≤ 17 + g(a). For t = 8 we have x ≥ 20 and C(i) ≥ 4g(i) − 5 since internal degrees in D are at most three. Thus p ≤ 15 + g(a). Some group has size at most three by §45, giving p ≤ 20 and p ≤ 18 respectively.

---
# Reserving the cost of a row

## Contact counts at the upper endpoint

### 56   Three further restrictions

For t = 8 and p = 18 every group has size at least three. Each double must meet D. Otherwise its two groups with D would give at least fourteen vertices of independence cap four. The private groups already cost at least 42 by §55, leaving at most two incidences for doubles. Thus at most two of the eight nonsingletons are doubles. This gives s ≥ 40 and M' ≤ 258.

For t = 6 we claim p ≤ 18 + g(a). Otherwise the other five groups have at least nineteen members, so each has at least three. If x = 6 then D has maximum degree one by deleting a vertex and using the two-edge bound at order five. Thus C(i) ≥ 3g(i) − 4. If x ≥ 7 use C(i) ≥ 4g(i) − 8. Each contradicts §55. Hence p ≤ 21.

For t = 5 and p = 23 reserve the unique group of size three with its entire row. Each other group costs six or more and x ≥ 4. At most one incidence remains outside those sets. A double avoiding the reserved mark must meet D, by the thirteen-vertex argument of §44. Indeed x plus the costs of the two relevant groups is at most 40 − 5 − 18 = 17, below the required 20. If s = 36, all rows have size six, so at most three doubles contain the reserved mark. Yet at least five of the six nonsingletons must be doubles. Thus s ≥ 37.

### 57   The next refinements

At 132 edges these restrictions reduce the seventeen triples of counts (t,p,s) to fifteen. The next pages refine both endpoints. We count second deletions at 119 edges, choose between two roots of a short layer and charge a double that avoids D to the edges between its two private groups.

---
# Two deletions and two orientations

## Refinements at the lower endpoints

### 58   A second exact deletion

Let Q have 119 edges. Remove any vertex v and its neighbors. By §54 this deletes 49 edges and leaves a graph U of order 26, with 70 edges and independence cap seven. We show that at least fourteen vertices of U give one of two exact outcomes on deleting their closed neighborhoods.

For a vertex of degree d in U write e for the number of surviving edges. The surviving order is 25 − d with independence cap six. In particular d ≥ 2. Use §47 and the improvement in §53 to bound the slack e + d² − 4d − 48.

| d | Order | Lower bound on e | Slack ≥ |
| 2 | 23 | 66 | 14 |
| 3 | 22 | 57 | 6 |
| 4 | 21 | 49 | 1 |
| 5 | 20 | 43 | 0 |
| 6 | 19 | 36 | 0 |
| 7 | 18 | 30 | 3 |

By the deletion identity the sum of the slacks is 26 · 70 − 4 · 140 − 26 · 48 = 12. No degree can be two. At most twelve summands can be positive. Each zero gives either 20 vertices with 43 edges or 19 vertices with 36 edges. This holds for every v. Table 3 of [6] reports minima of 44 and 37, respectively. Proving both bounds in Lean would exclude 119 edges. The reduction uses neither increase.

### 59   A choice of short endpoint

For a saturated short row restore the graph on 41 vertices. The original root v and the short mark w are adjacent and both have degree six. Every missing edge at v has a common neighbor because no label is empty. All other missing edges retain the coverage required in §34.

The neighbor degree sum at v is 6 + s. At w it is 6 + b, where b sums the residual degrees plus label sizes on its five entries. Each entry contributes at most nine. At both endpoints §24 gives a neighbor degree sum of at least 50, so s and b are each 44 or 45.

If b > s, deleting at w instead of v leaves one fewer edge, with the old root now a short mark. The new incidence total is 45. The new residual still has at least 120 edges by §54. Hence we need only test b ≤ s. In particular at 120 edges this inequality is necessary in the original orientation.

---
# Doubles that miss every blank

## The two private groups of a double label

### 60   Two ways of charging a pair

Use the notation of §55. Write P(i) for the private group at i. A double is a vertex with exactly two marks. Call it silent if it has no neighbor in D, the set of blank vertices. Let H count all edges between doubles and D. Then

> x + H + sum of C(i) ≤ 8t.

For a silent double with marks i and j the graph on D, P(i) and P(j) has independence cap four by §38. Its order m = t + g(i) + g(j) is at most thirteen. Each blank has degree at least m − 9 in that graph, since deleting its closed neighborhood leaves independence cap three. Thus

> t(m − 9) ≤ x + C(i) + C(j).

When m = 12 the graph also needs twenty edges. Its only edges apart from those touching D go between the two private groups. Even without a double, at least g(i) + g(j) − 5 such edges are necessary. Otherwise removing one endpoint of each would leave six independent vertices seeing only two marks.

### 61   Five blanks and 23 private vertices

Let w have three private vertices. The five other groups have four each and cost at least six contacts apiece. Reserving row w gives x ≤ 5, so x = 4 by parity and the edge bound. Also C(w) ≥ 3. Thus H ≤ 3. Every silent double uses w by §56. No two such doubles have the same partner i. Together with P(i) they would give six independent vertices seeing just two marks.

For each such partner the second inequality gives C(w) + C(i) ≥ 11. The other four groups cost at least 24, giving C(w) + C(i) ≤ 12 − H and H ≤ 1. The twenty-edge bound now requires at least 6 + H edges between P(w) and P(i). Each other group needs at least two. With k silent partners we get

> 3 + 10 + k(4 + H) ≤ 24

by counting degrees in P(w). Hence k ≤ 2 if any silent double occurs. There are at most three doubles in all. At least three of the six nonsingletons have size at least three, giving s ≥ 38. The degree budget and parity give at most 131 edges.

---
# Six blank vertices

## Full groups and the cost of a third row

### 62   A double must miss the blanks

Suppose t = 6 and p = 21. By §56 every private group has at least three vertices. Thus three have size four and three have size three. Each group satisfies C(i) ≥ 4g(i) − 8. The three full groups cost at least 24 in all.

Here x ≥ 6. If x = 6, every internal degree in D is at most one by the lower bound of two edges on five vertices. A group of three then costs at least five by §55, leaving H ≤ 3. If x ≥ 7 the three smaller groups cost at least twelve in total, leaving H ≤ 5.

Assume s = 36. The seven nonsingletons carry 15 marks, so six are doubles and one is a triple. At least one double is silent.

### 63   Reserve the third smaller group

Take any silent double with marks i and j, and write u = g(i) + g(j). Choose a smaller group w distinct from i and j. Its whole row costs at least six. The three groups left after setting aside i, j and w have total size 18 − u. Thus their cost is at least 4(18 − u) − 24. Using §60 gives

> 6(u − 3) + 6 + 4(18 − u) − 24 ≤ 48.

As u ≥ 6 this forces equality and u = 6. Both marks are small. Equality also means that every double touching D must carry w, since otherwise that edge was uncounted. Using only private groups instead of the whole row leaves at most two edges for doubles, so H ≤ 2.

The same reasoning shows that every silent double avoids all three full marks. The other doubles each carry at most one full mark, since they carry w. In all, the doubles contribute at most two incidences to full rows, and the triple contributes at most three. But each full row needs two incidences beyond its four private vertices. Five cannot supply six. Thus s ≥ 37, again giving at most 131 edges.

---
# Seven blanks and six blanks

## Bounds at the larger blank counts

### 64   Two missed vertices

Let t = 7 and p = 20. By §55 there are four groups of three and two of four. A silent double would have to use two small marks, since its graph in §60 has at most thirteen vertices. At order thirteen the blanks require degree sum at least 28 there. The other groups cost at least 30, exceeding the total budget of 56. Every double therefore meets D.

We have x ≥ 12. If x ≥ 14 the private groups cost at least 40, leaving H ≤ 2. Otherwise x = 12. A group of three costing at most five misses at least two blanks. By §55 each missed blank has internal degree at least three. Removing both deletes at least five edges, even if they are adjacent. At least two more edges are needed on the five remaining blanks, contradicting x = 12. Thus each smaller group costs at least six, leaving no edges for doubles.

There are at most two doubles among seven nonsingletons. Thus s ≥ 39 and the residual has at most 130 edges.

### 65   Six blanks with twenty private vertices

Suppose t = 6, p = 20 and s = 36. All six rows have length six and all eight nonsingletons outside D are doubles. By §56 each group has size at least two. Suppose g(w) = 2. At least four doubles avoid w.

Reserve row w. The five other groups have total size eighteen. If x ≥ 8, use C(i) ≥ 4g(i) − 8. If x = 6, use C(i) ≥ 3g(i) − 4. This last estimate at size three follows as in §62. At size two at least two contacts are necessary. Otherwise five blanks miss the group and have independence cap two. They would need five edges, but every blank has internal degree at most one.

Either way at most two contacts remain for doubles avoiding w. One such double ij must be silent. Set u = g(i) + g(j) ≥ 6. The other three groups cost at least 4(18 − u) − 24. The blanks, the reserved row and §60 now give

> 6(u − 3) + 6 + 4(18 − u) − 24 ≤ 48.

Thus u = 6 with equality throughout. All doubles avoiding w are silent. For each of them the three unused groups are full. Some mark v outside w has fewer than four private vertices, so every such double uses v. They fill row v together with its private vertices, forcing g(v) = 2. Only these two private vertices can cover the blanks in that row. Counting x, the two rows and four full groups costs at least 6 + 12 + 32, exceeding 48.

---
# Partners of a smaller group

## Five blanks and at most 37 incidences

### 66   A double at a full group

Write E(i,j) for the edges between P(i) and P(j). Let a double wi have h neighbors in D and let g(i) = 4. Remove these h blanks. Together with P(w) and P(i) the rest have independence cap four. Apply the maximum independent set inequality of §35 to P(i). Each removed blank had at least one neighbor there. Consequently

> 2(t + g(w)) ≤ C(i) + E(w,i) + h + 4.

### 67   Only one smaller group

Suppose t = 5 and every group except P(w) is full. Reserve row w. At most one contact remains for doubles avoiding w, and each must meet D by the thirteen-vertex argument of §56. At most five doubles use w, since they need distinct partners. This excludes p = 21, s ≤ 37 with g(w) = 1, which would require at least eight doubles.

If g(w) = 2 and s ≤ 37 there must be at least six doubles. Thus all five partners occur and one double avoids w. Summing §66 over the partners gives

> 50 ≤ sum of C(i) + sum of E(w,i) + H − 1,

where the sums omit w. Here the cost at the blanks gives sum of C(i) + H ≤ 40 − x − C(w). The degree sum at P(w) gives sum of E(w,i) ≤ 16 − C(w). Thus x + 2C(w) ≤ 5. But D and P(w) have seven vertices with independence cap four, requiring at least three edges.

### 68   Two smaller groups

Assume t = 5, p = 22 and s = 36. By §67 there are two groups of three at w and v and four full groups. Each row has length six. All seven nonsingletons outside D are doubles, three through w and three through v. For either smaller group, reserving the opposite row in its degree sum gives

> C(w) + sum of E(w,i) over full groups ≤ 21.

Indeed, each of the three vertices of P(w) must see row v. These three edges are separate from the terms displayed.

---
# Where silence is possible

## Five blanks, 22 private vertices and seven doubles

### 69   Two full groups

Two copies of wv together must have at least three contacts with D. Otherwise at least three blanks miss both. Those blanks and P(w), P(v) give nine vertices with independence cap three, impossible. Indeed both copies can be added to any independent set there without using a third mark.

Write J for the contacts with D of doubles avoiding v. Reserving row v gives

> x + C(w) + sum of C(i) over full groups + J ≤ 35.

A silent double between full groups i and j would give x + C(i) + C(j) ≥ 20. The two other full groups cost at least twelve and C(w) ≥ 3. Thus J = 0, C(w) = 3 and H ≤ 2. At least two blanks miss P(w). To see row w both must see a double wv. There is at most one copy by the previous paragraph. The two blanks are therefore independent and together with P(w) violate the cap of four.

### 70   One full group

At least four doubles avoid v. At most three of these use w. Thus J ≥ 1. A silent double wi with i full requires x + C(w) + C(i) ≥ 15 by §60. The other three full groups cost at least eighteen, so J ≤ 2. There must then be at least two silent doubles avoiding v. By §69 both use w and they have distinct partners a,b by §61.

For each of these two partners i the twenty-edge bound gives

> x + 2C(w) + 2C(i) + 2E(w,i) ≥ 40.

Adding and dividing by two, use x + C(w) + C(a) + C(b) ≤ 35 − 12 − J ≤ 22. It follows that C(w) + E(w,a) + E(w,b) ≥ 18. The other two full groups each need at least two edges to P(w) by §60. This contradicts §68. Interchanging w and v gives the same conclusion. Only wv can be silent.

---
# The last possible silent pair

## An exclusion throughout the long-row tests

### 71   Both smaller groups

The blank budget leaves H ≤ 40 − 4 − 24 − 6 = 6. Thus at least one double is silent. By §§69–70 it is wv and there is exactly one copy, since a second would need three contacts and the other five doubles would also need one each. Every other double meets D exactly once. Thus x = 4, each full group costs six and each smaller group costs three.

The eleven vertices in D, P(w) and P(v) have independence cap four and require at least fifteen edges. Only eight of these touch D, so E(w,v) ≥ 7. The other two doubles through w have distinct full partners. Each of those groups requires at least five edges to P(w) by §66. Of the last two full groups charge two edges to the first by §60 and reserve the entire row of the second. It needs at least three edges from P(w).

> The degree sum at P(w) is at least 3 + 7 + 10 + 2 + 3 = 25, but at most 24.

Thus for five blanks and 22 private vertices we have s ≥ 37 at every edge count in the long-row tests.

### 72   Twelve triples at 132 edges

At 132 edges §§61–63 and 71 remove (5,23,37), (6,21,36) and (5,22,36) from the fifteen triples of §57. The twelve remaining possibilities precede any test of graph realization.

| Blanks t | Range of p | Possible (p,s) | Count |
| 2 | 24 | (24,40) | 1 |
| 3 | 23–24 | (23,39), (24,38), (24,39) | 3 |
| 4 | 22–24 | (22,38), (23,37), (23,38), (24,37), (24,38) | 5 |
| 5 | 21–22 | (21,37), (22,37) | 2 |
| 6 | 20 | (20,36) | 1 |

---

# Two edge floors

## A conditional start at 121 edges

### 73   Lifting the floors

Two edge floors that we do not prove would shorten both remaining ranges. Suppose that triangle-free graphs with independence number at most six need at least 37 edges on 19 vertices and 44 on 20, or at least 44 on 20 and 51 on 21. With these entries in the table, the recurrence of §22 at cap seven holds with the lines (a,b) = (8,98), (12,88) and (15,80) at orders 26, 27 and 28 in the first case and (6,108), (8,112) and (8,124) in the second. Either way there are at least 71, 80 and 87 edges. At order 34 with cap eight the line (8,184) then gives

> 26M ≥ 34 · 184, hence M ≥ 242 and at least 121 edges.

The short patterns and the long rows would then need to be rejected only from 121 edges. RamseyFloorLift proves this implication in Lean. Since §§49–53 give only 43 edges on twenty vertices, the two floors in either pair remain hypotheses. Section 87 reduces the requirement to one.

### 74   Conditional conclusion

Outside the certified base family we still need to reject the oriented short patterns at 120–130 edges and long rows at 119–132 edges. Given the floors of §73 both ranges would start at 121 edges. The alternative covering all inclusion-minimal residuals through 132 edges also remains open. This reduction is conditional at 63 and 64. See §109 for a different argument.

---

# The last count triple

## The doubles of a labeling as a multigraph

### 75   Which multigraphs occur

At 132 edges with six blanks, twenty private vertices and 36 incidences, §65 gives private groups of sizes 4, 4, 3, 3, 3 and 3. Every other label is a double: 34 − 6 − 20 = 8 vertices remain, and their labels carry 36 − 20 = 16 marks. By §62 each row has six entries. The row of a mark is its private group together with the doubles at that mark.

Count the doubles at a mark as edges of a multigraph on the six marks. The degree of a mark is six minus the size of its private group.

| Rows | Size | Doubles | Entries |
| two | 4 | 2 | 6 |
| four | 3 | 3 | 6 |

After the marks with four private vertices are renamed 0 and 1, there are 352 such multigraphs. Renaming inside {0, 1} and inside {2, 3, 4, 5} leaves 21. RamseyDoubleGraphs enumerates them by the fifteen pairs of marks in lexicographic order. The multiplicity of a pair runs from zero to the smaller remaining degree of its two marks. A state is dropped as soon as a mark has fewer pairs to come than a third of its remaining degree.

> The theorem `Multi.mem_enum` proves the enumeration complete.

Every multigraph with entries at most three and these degrees is in the list. The kernel checks that the 21 pieces of the list have 352 multigraphs, with the encodings of the independent check.

---

### 76   The trees of cases and their rows

For each of the 21 classes the independent check of §72 gives a tree of cases with Farkas certificates at its leaves. The generator gen_trees.py converts them into Lean, and RamseySilentTrees names the 21 configurations with their trees. An internal node takes the two cases of the alternative at one double class, or the two sides of an integer split. The trees have 127 leaves, 104 alternatives and two integer splits.

The unknowns are the numbers of edges between two label classes, counted in both directions, and the degree sum of the blanks. Every leaf names integer multipliers for a list of rows. RamseyFarkas proves the refutation rule. If the multipliers are nonnegative, the combined coefficient of every unknown is nonpositive and the combined bound is positive, then nonnegative values cannot satisfy the rows. RamseyClassRows splits the check of a leaf into the well-formedness of its entries, the combined coefficients on chunks of 32 unknowns, and the remaining conditions. The kernel evaluates every part.

> Each leaf is a contradiction for nonnegative unknowns.

### 77   Why every row holds

RamseyClassSound proves that every row of a leaf follows from the frozen layer conditions for a labeling whose classes have the sizes of its configuration. The rows are the edge total of 264 ordered edges; the degree caps, eight for a blank and 9 − |A| for a label A; the numbers of edges between two classes and inside the blanks, at most the products of the sizes; the cutoffs and edge floors of §22 and §49 for the vertices with labels inside each set of marks, together with those marks; the blank contacts of private groups from §§60–63, the edges between two private groups, and a blank neighbor for every double whose graph has fourteen vertices; and a neighbor in every other row at each vertex.

The alternative at a double class gives two rows (§72): at least one blank neighbor for every member, or the floor for the vertices with labels inside the double label other than a silent member, with the marks restored. The floor is impossible when the order reaches the cutoff. An integer split into x ≤ k and x ≥ k + 1 gives two rows as well.

> `Tree.sound`: a tree with checked leaves refutes its configuration.

Every path through the tree ends at a leaf whose rows all hold, and the certificate of that leaf contradicts them.

---

### 78   From a labeling to a checked tree

RamseyDoubleCover checks in the kernel that each of the 352 multigraphs is carried to the multigraph of double labels of one of the 21 configurations by a permutation of the marks that maps {0, 1} onto itself. The list is split at the five pairs of the mark 0 into 21 pieces of at most 29 multigraphs, one module per three pieces. For every piece the kernel checks its length, its encodings against the independent check, and one permutation and one representative for each of its multigraphs.

RamseySilentClasses joins the parts. Six blanks, twenty private vertices and 36 incidences leave eight doubles and no larger label. Exactly two rows have four private vertices. RamseyRename proves that a renaming of the marks preserves every condition of the frozen test. Rename the two marks with four private vertices to 0 and 1. The doubles form a multigraph with degrees 2, 2, 3, 3, 3 and 3, so it is in the list, and a permutation carries it to a representative. Rename a second time by the inverse of that permutation. Now every class of the labeling is a class of the representative and has its size, and every row of its tree holds. The tree refutes the labeling.

> No labeling passes the frozen test at 264 edges with the counts (6, 20, 36).

The theorem `Frozen.silent_six` proves this with the standard axioms only.

### 79   Conditional conclusion with eleven triples

`SilentTests34` collects the oriented short patterns at 120–130 edges, long rows at 119–130 and at 131 edges, and the test at 132 edges apart from the counts (6, 20, 36). `PartnerTestOpen.test` supplies the last field of `PartnerTests34`, and `bound_from_silent` proves the target for n ≥ 63 from these four inputs.

At 132 edges eleven triples of counts remain.

| Blanks t | Range of p | Possible (p,s) | Count |
| 2 | 24 | (24,40) | 1 |
| 3 | 23–24 | (23,39), (24,38), (24,39) | 3 |
| 4 | 22–24 | (22,38), (23,37), (23,38), (24,37), (24,38) | 5 |
| 5 | 21–22 | (21,37), (22,37) | 2 |

This reduction is conditional at 63 and 64. See §109 for a different argument.

---

# The count triples at 131 edges

## Scoping the field at 131 edges

### 80   Sixty-two triples

The restrictions of §§64–71 bound the counts at 131 edges in the same way as at 132 edges. The edge total is now 262 ordered edges. The check count_triples.py repeats the scalar restrictions of `PartnerInventory` with this total: 312 ≤ m + 2s, 68 ≤ s + 2t + p, p ≤ 24, p + t ≤ 28 from six blanks, the contact bounds at the smallest private group, the bounds at seven and eight blanks and the exclusions of §§64–69. A triple remains when some sizes of the six private groups and some numbers of doubles meet all of them. At 132 edges the result is the twelve triples of §72. At 131 edges it is 62.

| Blanks t | p | s | Triples |
| 0 | 24 | 44 | 1 |
| 1 | 23–24 | 42–43 | 3 |
| 2 | 22–24 | 40–42 | 6 |
| 3 | 21–24 | 38–41 | 10 |
| 4 | 20–24 | 36–40 | 15 |
| 5 | 19–24 | 37–39 | 12 |
| 6 | 18–21 | 36–38 | 8 |
| 7 | 17–19 | 36–37 | 5 |
| 8 | 16–17 | 36 | 2 |

The list is a superset of the triples with a configuration satisfying `PartnerInventory`, since the check does not place the labels on the marks.

---

### 81   Three triples excluded up to 131 edges

A configuration of a triple gives the size of each private group and the labels of two or more marks, with rows of six to eight vertices. Two configurations are equivalent when a renaming of the marks carries one to the other. The check base_refutations.py enumerates the classes of renamings of the three triples with the most blanks: 932 at (8, 16, 36), 2834 at (8, 17, 36) and 731 at (7, 19, 36). These are all their configurations; the 2464 classes that fail a scalar restriction of §§64–71 are included. For each class the file lists its least member and rational multipliers for rows of §77 at 262 ordered edges: the upper edge total, the degree caps, the caps between and inside classes, the cutoffs and edge floors inside the sets of marks, the blank contacts, the edges between private groups, a blank neighbor for a double with fourteen vertices in its graph, and a neighbor in every other row. One class of (8, 16, 36) needs one alternative of §76, at a double; every other class has one certificate. The check verifies all 4498 certificates in exact arithmetic: the multipliers combine the rows into a positive bound with coefficients at most zero on every unknown.

> Up to 131 edges, (8, 16, 36), (8, 17, 36) and (7, 19, 36) all fail the test.

Lean proves that no labeling with these counts and rows of at least six passes the frozen test (`Frozen.base_triples`). The kernel checks the certificates of the 4497 representatives in 226 modules. No certificate uses the lower bound on the edge total, and no other row depends on the total, so a representative is refuted at every total of at most 262.

With 36 incidences every row has six entries, no label has more than three marks, and at most one vertex carries three marks. Rename the marks so that the private groups do not increase. The groups and the label of three marks then fix the degrees of the multigraph of doubles. The kernel enumerates the multigraphs with these degrees, 45,905 profiles in all, and checks for each a representative and a renaming of the marks that carries the representative to the profile.

`BaseTests34` drops these triples from the long-row fields at 119–130 and at 131 edges, and `bound_from_base` proves the target for n ≥ 63 from the four fields that result. Of the 59 other triples at 131 edges, §§83–85 exclude one more.

---

## A refinement of the alternative

### 82   The number of blank edges at a class

The alternative of §76 asks whether every member of a class has a blank neighbor. Refine the first case by the number v of edges between the blanks and the class. With v blank edges some member has at most ⌊v/|C|⌋ blank neighbors. For this member the vertices with labels inside its label, apart from the member and its blank neighbors, have independence number at most two more than the label and need the edge floor for their order. The removed blanks had an edge to the member and one to each full private group of the label. In the edge counts between classes this gives a lower bound on the edges inside the label that depends on v; the case of no blank neighbor is the silent row.

The check hit_floor.py adds this row to the rows of §77 and the alternative of §76 at 132 edges. For each of the eleven triples of §79 the file gives a configuration satisfying `PartnerInventory` with integer counts that meet every row of §77 and, at every class of two or more marks, the row of one case: the silent row, or the equality with a number v ≥ 1 of blank edges together with the row above. A tree of cases follows one path for these counts, whatever alternatives and integer splits it uses, and its leaf cannot be refuted.

> The refinement excludes none of the eleven triples at 132 edges.

A further exclusion at 132 edges needs a condition beyond the classes and their blank edges, or a search over graphs.

### 83   One row of length seven

At (7, 19, 37) the six rows have 37 entries, at least six in each row. Thus one row has length seven and every pair of marks still meets a row of length six. A pair can occur at most six times. After the 19 singletons, eight labels carry 18 incidences. The two incidences above the minimum give either two triples, possibly equal, or one quadruple.

Lean packs all 64 class sizes by mask. Subtract private sizes and large labels from row lengths to obtain the pair degrees of §81. Write 444322 for the sorted private sizes (4,4,4,3,2,2). Each of six vectors gives six choices of long mark and 15 quadruples or 20 × 20 ordered pairs of triples. Swapping triples preserves the degrees and packed key. At 433333 the five equal positions can be permuted together with the long mark. Lean matches all 14,940 ordered groups and 446,505 profiles (250,683 ignoring order) to 15,647 representatives. For 105 of these, all at 433333, the proof uses §84.

---

## Seven blanks and a row of length seven

### 84   Edges lost on deleting blank neighbors

Consider a class C with label A of at least two marks. Let S consist of the n vertices with labels contained in A, including all seven blanks. Write E for the edges in S. A member z of C has only blank neighbors in S. These d neighbors are independent, so d ≤ 3. Removing them and z leaves independence number at most k = 2 + |A|, since z can be added to any independent set left over. Discard d if n − 1 − d reaches the cutoff for k. Write F(k,m) for the edge floor at order m.

Every blank has a blank neighbor. Otherwise the other six blanks have independence number at most two, impossible by R(3,3) ≤ 6. Thus the d neighbors cost d edges to z and at least d distinct edges among the blanks. For each i in A, the d neighbors and the g(i) private vertices of i form two independent sets whose union has independence number at most four. Deleting one endpoint per edge leaves an independent set, so at least d + g(i) − 4 edges join them. These costs are disjoint. Hence

> E ≥ f(d) = F(k,n − 1 − d) + 2d + Σ over i in A of max(0,d + g(i) − 4).

For a slope r take b to be the minimum of f(d) − rd over allowed d. Sum E ≥ b + rd over z in C. With v edges from C to the blanks this gives |C|E ≥ |C|b + rv. The check uses slope zero and the slopes between pairs of allowed points. It also bounds v between |C| times the smallest allowed d and 3|C|. With no allowed d the class is impossible.

### 85   The independent check

The six sorted vectors give 250,683 profiles ignoring order. The program check_seven.py expands each representative by permutations preserving the private sizes. The orbits are disjoint and their sizes sum to the enumerated count at each vector. For each of the 15,647 representatives the program verifies rational multipliers as in §81. It adds §84 at 105 representatives. A split on v takes every integer from zero through 3|C|. Other integer splits take both sides of a threshold. Every branch ends in a contradiction using only the upper bound on the edge total.

> Both Lean and the independent check exclude (7,19,37) through 131 edges.

Lean checks all 15,761 leaves. The theorem `bound_from_four_triples` removes this fourth triple from both long-row fields through 131 edges. This leaves 58 triples of §80 at 131 edges. This route leaves orders 63 and 64 open.

---

## A single remaining floor for the two endpoints

### 86   Fifty edges on 21 vertices

Let G be triangle-free on 21 vertices with independence number at most six. Section 22 gives at least 49 edges. Suppose equality holds. For a vertex of degree d let E be the number of edges left after deleting its closed neighborhood. The remainder has independence number at most five and order 20 − d, so 3 ≤ d ≤ 6. In degree order the floors for E are 38, 31, 25 and 20. Thus

> 2E + 2d² ≥ 6d + 70.

Both sides sum to 21 · 98 by the deletion identity. Equality requires (d,E) = (4,31) or (5,25). Call the seven vertices of degree four low and the other fourteen high. The degrees of the neighbors sum to 49 − E. Thus a low vertex has two low and two high neighbors. A high vertex has one low neighbor.

Take adjacent low vertices v and w. Their high neighbor sets are disjoint independent pairs. No edge joins the pairs. Indeed, suppose x adjacent to v and y adjacent to w are high and adjacent to one another. Delete x and its neighbors. Then w survives by triangle freedom but loses both v and y. This contradicts the minimum degree three at 15 vertices and 25 edges proved in §48 for independence cap five.

The four high vertices therefore form an independent set and have no neighbors among the other five low vertices. Those five have just four edges, since the low vertices induce seven edges and deleting v and w costs three. They must contain an independent triple by the five-edge floor for independence cap two. This gives an independent seven, a contradiction.

### 87   Two successive deletions

Use the floor of §86 together with 43 edges at order 20 and 70 at order 26. The lines of §22 at cap seven for orders 27, 28 and 29 are (8,110), (12,100) and (12,114), giving 79, 88 and 98 edges. At cap eight for orders 33, 35 and 36 the lines (8,164), (12,172) and (12,190) give 109, 131 and 143 edges. At cap nine for orders 42 and 43 the lines (13,241) and (15,245) give 175 and 189 edges.

At 34 vertices and 120 edges with cap eight, use (10,170) after raising the floor at order 26 from 70 to 71 for the calculation only. Each deletion leaving 26 vertices and 70 edges costs two units in the sum. There are at least (34 · 170 − 24 · 240)/2 = 10 such deletions. At 119 edges all 34 work by §54. In each remainder use (6,108) with the floor at 20 raised from 43 to 44 in the same way. At least (26 · 108 − 20 · 140)/2 = 4 deletions leave 20 vertices and 43 edges.

> The 44-edge floor at order 20 alone would remove both 119 and 120.

This floor remains open in Lean. The 108-edge case at order 33 is excluded unconditionally. Neither result settles orders 63 and 64.

---

## Long rows at the lower endpoint

### 88   Delete a mark

Suppose the residual has 119 edges. Write t for the number of blanks, p for the number of singletons and s for the sum of the label sizes. Each residual degree is seven, so each label has size at most two. Hence p + 2t + s = 68. Restore the root and the six marks. The resulting triangle-free graph has independence number at most nine and 125 + s edges.

Consider a mark whose row has length r and contains g singletons. Its neighbors are the root, g vertices of degree eight and r − g vertices of degree nine. Deleting the mark and its neighbors therefore removes 6 + 9r − g edges. The remaining 39 − r vertices have independence number at most eight.

| r | Order | Edge floor | Bound |
| 6 | 33 | 109 | s + g ≥ 44 |
| 7 | 32 | 98 | s + g ≥ 42 |
| 8 | 31 | 89 | s + g ≥ 42 |

> Long rows at 119 edges require at least 40 incidences.

Indeed, below 42 incidences some row has length six, and g ≤ 4. At 40 incidences at least two rows have length six. Each has four singletons and every other row has at least two. Thus p ≥ 16 and t ≤ 6.

### 89   Counting the profiles

The independent check regular_rows.py enumerates unordered lists of six pairs (r,g). It applies the scalar restrictions of count_triples.py with the exact number of doubles, the private group bounds and the requirement that no mark belongs to more doubles than there are double labels. The table counts profiles before and after the three inequalities.

| s | Before | After | Triples |
| 37–39 | 1185 | 0 | 0 |
| 40 | 1425 | 23 | 5 |
| 41 | 2030 | 254 | 7 |
| 42 | 2563 | 1338 | 8 |
| 43 | 2477 | 1983 | 8 |
| 44–48 | 4732 | 4732 | 45 |

Of 92 count triples, 73 survive. This is a necessary test only. It neither constructs a graph nor settles 119 edges. RamseyMark119 now proves the three deletion inequalities and the 40-incidence threshold. The profile counts come from the separate enumeration.

---

## Four rooted extensions for three floors

### 90   A vertex of degree two at order twenty

Suppose a triangle-free graph on 20 vertices has independence number at most six and at most 43 edges. Every vertex has degree at least two, since deleting its closed neighborhood leaves at most 17 vertices. At a vertex v of degree two the 17 remaining vertices need 38 edges, so the two neighbor degrees sum to at most five. One neighbor w must have degree two. Let z be the other neighbor of w. It survives deletion at v by triangle freedom. In the 17-vertex remainder every vertex has degree at least three, since its own deletion leaves at most 13 vertices with independence number at most four. Thus z has degree at least four before deletion. The neighbors of w then have degrees summing to at least six, a contradiction.

### 91   Two possible cores

At orders 19, 20 and 21, consider the last edge count below the proposed floor. In the deletion sum of §22 raise the floor by one at the listed core orders for the calculation. Each deletion attaining the old floor there costs two units. The table gives the supporting line (a,b) and the minimum number of such deletions. The cores at orders 14 and 15 have 20 and 25 edges respectively and independence number at most five.

| Order | Edges | Core orders | Line and count |
| 19 | 36 | 14 | (6,50), seven deletions |
| 20 | 43 | 14 or 15 | (8,52), four deletions |
| 21 | 50 | 15 | (8,62), one deletion |

For example, the middle row gives (20 · 52 − 12 · 86)/2 = 4. Lean proves all three counts. The theorem six_floors_of_extensions takes just four rooted exclusions, one for each combination of order and core order. Sections 140–143 supply source for these four inputs, pending verification.

---

## Enumerating the rooted extensions

### 92   Exhausting the small cores

To list the triangle-free graphs of order n, size e and independence cap k, choose a vertex of minimum degree d. Its independent neighbors have total degree at least d². Its closed-neighborhood deletion has n − d − 1 vertices, at most e − d² edges and cap k − 1. Recurse over every possible core size in edges, from the floor of §22 up to this upper bound. The edgeless case requires n ≤ k.

Each of the d neighbors of the root sees an independent subset of the core. Try these subsets in nondecreasing order of size and then of bit mask, including repetitions. Their sizes must sum to e minus the core edges and d. For each choice of j neighbors, their union of neighborhoods must meet every independent set of k + 1 − j core vertices. This excludes exactly the independent sets of size k + 1 avoiding the root. A set containing the root uses only core vertices with it. Enforce the minimum and maximum degrees on the completion. Refining vertex partitions by neighbor counts and branching over tied vertices gives a renumbered adjacency matrix for deduplication.

The program floor_extensions.py finds exactly one core up to renumbering at each of (14,20) and (15,25). For the four extensions of §91 the prescribed numbers of edges from the new neighbors to the core are 12, 18, 14 and 20 in table order. All four fail even without a minimum degree assumption. A second pass roots each full graph at a minimum-degree vertex and also finds no extension. It uses the same enumeration routine. At one more edge in each order it returns a graph. Lean independently checks its edges, triangles and independence cap, proving that 37, 44 and 51 edges are attained.

### 93   Scope of the computation

The finite check gives edge minima 37, 44 and 51 at orders 19, 20 and 21. Section 143 gives a smaller enumeration with Lean source. With those three floors, the kernel-checked deletion inequalities give the following bounds in increasing order of the number of vertices.

| Cap | Orders | Edge floors |
| 7 | 25–29 | 62, 71, 80, 90, 99 |
| 8 | 31–36 | 90, 99, 110, 121, 133, 144 |
| 9 | 38–43 | 129, 140, 152, 163, 177, 191 |

These three floors remove 119 and 120 edges from the 34-vertex tests. Section 143 supplies the 44-edge input of bound_from_twenty in source. At 132 edges the stronger floors in the induced sets of §77 invalidate ten of the eleven stored edge-count witnesses of §82. The witness at (3,23,39) passes these floors. Other counts might work at the ten affected triples, so all eleven remain open. The next argument avoids this test at order 64. Section 105 revisits the counts.
---

# A second layer of deletions

## Six numerical inputs for order 64

### 94   Selecting the cores

We use the deletion identity twice. For a graph with N vertices and E edges write d for the degree of the vertex removed and b for the edges left after deleting its closed neighborhood. By §22 the average of 2b + 2d² − ad is 2E(N − a)/N. For any fixed slope a there is a vertex at or below the average. Thus when E ≤ e and 0 ≤ a ≤ N we need only the cuts satisfying

> N(2b + 2d² − ad) ≤ 2e(N − a).

The core here is the induced graph left by the deletion, of order N − 1 − d. First take independence cap six. Starting at the floors in §§22, 53 and 86, use §92 on the selected cores of cap five, without assuming that the chosen vertex has minimum degree. The program tight_catalogue.py gives the following numbers of distinct graphs after renumbering. The columns of each row correspond in order.

| Order | Edges | Slopes | Graphs |
| 19 | 36, 37, 38 | 6, 5, 5 | 0, 11, 417 |
| 20 | 43, 44, 45 | 8, 6, 6 | 0, 15, 479 |
| 21 | 50, 51, 52 | 8, 8, 7 | 0, 4, 70 |

### 95   A cutoff at 23

At order 23 every degree is between five and six. Indeed the remaining order is at most 17 by the cutoff at cap five. Use e = 69 and a = 9. In degree five the core has order 17 and 38 or 39 edges. In degree six it has order 16 and 31 to 33 edges. For each such core try every total from 4d to 69 − b − d for the edges from the new neighbors to the core. All fail. A graph on 22 vertices with 60 edges passes the direct check of every seven-set.

> The computation gives R(3,7) = 23.

The cutoff is the first numerical input. The other five are lower bounds on edge counts at cap seven.

---

## Testing rows at cap seven

### 96   Which rows can occur together?

For each selected core of cap six list all its independent sets. The d neighbors of the deleted root are mutually nonadjacent. Their neighborhoods in the core give d rows from this list. To avoid an independent eight, every j of their rows together must meet every independent (8 − j)-set of the core, for 2 ≤ j ≤ d. The sum of row sizes is at most e − d − b. Here we allow smaller sums and impose no further degree restrictions.

Try rows in order of size, breaking ties by a fixed ordering. Allow repetitions. Each new row must meet the six-sets missed by each previous row. For j ≥ 3 record which (8 − j)-sets miss at least r rows, for 1 ≤ r < j. Reject a row missing a set already missed j − 1 times. Update the record at r by adding the sets missed by the new row and already missed at least r − 1 times. Stop if even filling all slots at the current size exceeds the budget.

For N ≥ 26 first drop the budget and try only maximal independent sets as rows. Growing every row to such a set preserves every required intersection. When this test succeeds, repeat with all rows and the budget. At order 25 go straight to the budget test.

### 97   Results of the search

| Order | e and slope | Cores tried | Budget tests |
| 25 | 64, 4 | 922 | 922 |
| 26 | 72, 8 | 26 | 21 |
| 27 | 82, 10 | 509 | 4 |
| 28 | 92, 13 | 568 | 0 |
| 29 | 101, 17 | 74 | 0 |

No extension survives. The two searches seven_extensions.py and check_active.py use the same core catalogs. The latter tests subsets of the preceding rows directly. The examples at orders 25 and 26 attain 65 and 73 edges. The check active_examples.py tests all eight-sets of each. At order 29 even the maximum degree seven allows only 101 edges.

> The five computed floors are 65, 73, 83, 93 and 102. Thus R(3,8) ≤ 29.

---

# Surviving core vertices

## A count in the two augmented colors

### 98   Lifting the five floors

Apply §22 with the five entries in §97. The following lines (a,b) give the indicated floors, using the cap-eight row in turn to compute the cap-nine row. An entry larger than half the product of order and cap excludes that order.

| Cap | Order | Edge floor and line |
| 8 | 32, 33 | 101 (7,157), 113 (9,163) |
| 8 | 34, 35 | 125 (14,146), 136 (13,170) |
| 8 | 36 | 145 (35,10) |
| 9 | 42, 43 | 180 (12,256), 194 (42,10) |

In particular R(3,9) ≤ 36 and R(3,10) ≤ 43. For the 34-vertex tests both ranges can now start at 125 edges. The two ordinary unlisted tests on 33 and 32 vertices can start at 113 and 101 respectively. The three tests after switching roots are unchanged. All these reductions assume the computed bounds.

### 99   Completing an independent set

Consider a residual of order N = 35 or 42 containing at least one active vertex of the original core F. Seek k + 1 free vertices, with k = 8 or 9 respectively. The uncolorable cases follow from the one-anchor argument leaving 29 vertices for eight, or §20 for ten. In the colorable case suppose the target fails. The residual maximum degree is at most k. Both augmented colors have independence cap k, so each needs at least e edges by §98.

Write s for the number of active vertices left. Each has at least eight neighbors in F in the original graph of maximum degree twelve. Thus at most four host neighbors lie outside its F-neighborhood. This bounds both its lone degree and its number of inactive neighbors. Its two augmented degrees sum to at most k + 4. Elsewhere the bound is 2k. Hence

> 4e + (k − 4)s ≤ 2Nk.

Thus s ≤ 4 at 35 and s ≤ 7 at 42. In one augmented color take an independent set of p active vertices, with p = 1 for s ≤ 2, p = 2 for s from three to five, and p = 3 otherwise. This uses triangle freedom and R(3,3) ≤ 6. At least N − s − 4p inactive vertices avoid this set in that color. At 35 the two lower bounds are 29 and 23. At 42 the three are 36, 29 and 23. In each case the cutoffs give k + 1 − p more independent vertices, a contradiction.

---

## A further anchor in the pair case

### 100   The transfers at 41 and 49

On 41 residual vertices suppose an active vertex x has residual degree q ≤ 7. If there is no free ten, use §20 to assume a good coloring. Each augmented degree is at least five by the cutoff 36. The lone degree is at most four, so q ≥ 6. At most four of the q edges lie outside F. At q = 6 retain one F-neighbor, and at q = 7 retain two nonadjacent F-neighbors from at least three. With x as anchor, deleting x and all its other neighbors leaves 35 vertices including an active vertex. Section 99 gives nine, and x gives ten.

Now take a residual of order at least 49 with a retained active x of degree q ≤ 9. Suppose it lacks eleven free vertices. Its maximum degree is at most ten. Again §20 permits a good coloring. Both augmented degrees at x are at least six by the cutoff 43, so q ≥ 8. At q = 8 retain a nonadjacent pair of F-neighbors. At q = 9 retain an independent triple of F-neighbors if possible. Trimming to 42 while keeping these vertices, §99 gives ten and x gives eleven.

In the last case q = 9 and the link in G on the surviving F-neighbors of x has at least five vertices and no independent triple. Each vertex y of this link has at least two neighbors there. Otherwise three other vertices miss y and two of them are nonadjacent. Keep a nonadjacent pair, call one member y, and trim to 41. Now y loses x and at least two link neighbors. Its degree drops to at most seven, so the first paragraph applies.

### 101   Scope

At order 64 the star of §21 leaves at least 42 vertices including an active vertex. Trim to 42 keeping that vertex. The pair leaves at least 49 with the required x by §5. Gluing as in §3 therefore gives thirteen in both cases. This argument uses the six external computations in §§95–97. The new Lean source bound_from_active takes them as hypotheses and awaits a fresh build. This argument stops at 64. For the order-free route see §843.
---

# Summing over four marks

## A necessary inequality for every long row test

### 102   Fifteen induced graphs

Return to a residual Q with 34 vertices, e edges and six marks. Write i for the size of a vertex label, d for its degree in Q and t, p, s for the numbers of blanks, private vertices and incidences. For each choice of four marks take the vertices labeled within that choice and restore the four marks and their incident edges. As in §77, the resulting graph is triangle-free with independence cap seven. Indeed the two omitted marks extend any independent set here.

For each graph with n vertices and E edges, §§22 and 97 give n ≤ 28 and E ≥ 10n − 187. At orders 25 to 28 the line gives 63, 73, 83 and 93. Define C(i) = (6 − i)(5 − i)/2 and a(i) = i(9 − i)/2. Each vertex occurs C(i) times. Its mark edges contribute iC(i). The ends of an edge in Q have disjoint labels of sizes i and j, so the edge occurs

> C(i + j) = 14 − a(i) − a(j) + (i − 1)(j − 1) times.

### 103   Two weighted edge counts

The sum of the last products over edges is at most (t² + W²)/4, where W = s + t − 34. For this, discard the negative terms. The remaining sum counts edges among blanks and weighted edges among vertices with i ≥ 2, with weights i − 1 totaling W. In a triangle-free graph with nonnegative vertex weights totaling H, the sum of endpoint products is at most H²/4. Take a neighborhood of maximum weight b. It is independent. Counting from all vertices outside it covers every edge and costs at most b(H − b).

The restored marks contribute 60 to the sum of the orders. Summing the fifteen inequalities and collecting the vertex terms gives

> Σ [(10 − i)C(i) + da(i)] ≤ 14e + 2205 + (t² + W²)/4.

---

## The effect on the open triples

### 104   Charging the missing degrees

Set b = 1 at a blank and zero elsewhere, and u = 1 at a private vertex and zero elsewhere. The slack h = 9 − i − b − d is nonnegative by §35. It sums to L = 306 − 2e − s − t. Put r = 7 if s + 2t + p = 68 and r = 10 otherwise. In the equality case each label has size at most two, since each vertex contributes at least two to that sum. Thus r ≥ a(i) in either case. Substituting d = 9 − i − b − h and checking i from zero to six gives

> (10 − i)C(i) + da(i) + rh ≥ 141 − 22i + 9b + 3u.

Add over the vertices and apply §103. Since 34 · 141 − 2205 = 2589, we need

> 4(2589 + 9t + 3p) ≤ 56e + 88s + 4rL + t² + W².

### 105   Which counts survive?

Apply this to the lists of §§72 and 80 before any exclusions by certificates. At 131 edges seventeen of 62 triples fail, including the four already excluded. At 132 edges five of twelve fail, including (6,20,36). The other four failures are (4,23,37), (4,24,37), (5,21,37) and (5,22,37). For example the first has L = 1, W = 7 and r = 7. The right side falls short by 35.

Thus 45 triples at 131 and seven at 132 remain in this conditional test. Each of the eleven stored witnesses from §82 fails at least one individual four-mark floor. A different witness could still work for any surviving triple. The program mark_sums.py checks the arithmetic and the exclusion lists in RamseyMarkSums. The Lean source bound_from_mark_sums awaits verification. The next argument bypasses these tests at 63.
---

# Prescribing a star

## Five forced incidences in each augmented color

### 106   Coloring the link first

Call an edge live if it is not lone in the original graph. Let T be a set in a residual R such that every edge within T is lone. Suppose all vertices of R outside T have at most seven live neighbors in R. Choose x in T. There is a good coloring of R with no red edge at x.

Start on T together with the G-neighbors of x in R. Color every edge within that neighborhood red and the rest blue. The red graph is triangle-free by K₄-freedom. A blue triangle would have at least two vertices in T, contrary to the definition of a lone edge.

Insert the remaining vertices one by one. At each vertex consider its live neighbors already present. On these at most seven vertices the link is triangle-free, so §4 gives compatible colors for the spokes. Any lone spokes can be colored blue. All neighbors of x were present initially, so the conclusion persists.

### 107   The exceptional vertices

Let r be 41 or 42. Assume R(3,8) ≤ r − 12 and R(3,9) ≤ r − 5. Seek nine free vertices on r − 7 vertices or ten on r, with an active vertex present. Suppose first there is a good coloring but the target fails. Write k = 8 or 9 respectively. By §7 each augmented degree is at least five in every good coloring.

At a vertex of residual degree q and lone degree l, the augmented degrees sum to q + l and the live degree is q − l. We have q ≤ k. Let T contain the vertices of live degree at least eight. Such a vertex requires q = 9, l = 1 and both augmented degrees five. In particular the residual has order r. Two distinct members of T must be adjacent in each augmented color. Otherwise deleting both and their neighbors in that color leaves at least r − 12 vertices for an independent eight, making ten with the pair.

Thus all edges within T are lone. If T is empty replace it by a singleton consisting of an active vertex, which has lone degree at most four. Section 106 gives an augmented red degree at most four in either case. This contradiction proves both colorable transfers.

---

# From two cutoffs to thirteen

## The same argument at consecutive orders

### 108   The uncolorable transfers

On r vertices use §20. On r − 7 ≥ 34 vertices without a free nine, the degree cap is eight. In the minimal core of this residual take an edge with at least three common neighbors by §6. The pair deletion of §5 leaves at least 34 + 4 + 3 − 16 = 25 vertices. A good coloring gives seven by R(3,7) ≤ 24. Without a good coloring a new core gives an open neighborhood of size at least eight. The two anchors finish the proof.

### 109   The final pair and star

Suppose n ≥ r + 22. The star of §21 leaves at least r vertices including an active one, so we can trim to r and use §§107–108. The pair leaves at least r + 7 with two nonadjacent active vertices x and y. Write q for the residual degree of x, at most nine. We need eleven free vertices here.

At q ≤ 4 remove x and all its neighbors, keeping y. At q = 5 or 6 retain one core neighbor of x. At q = 7 or 8 retain a nonadjacent pair among at least q − 4 core neighbors. At q = 9 retain an independent triple if possible. Each choice leaves at least r vertices with an active one. Trim, find ten and add x.

Otherwise q = 9 and §100 gives a nonadjacent pair of core neighbors, each seeing at least two vertices in the link. Keep both and trim to r − 1. If eleven free vertices were absent, the original residual degree cap was ten. One retained vertex now has degree at most seven since it lost x and two link neighbors. Anchor there, using the same choices through degree seven. The cost is at most six and an active vertex remains, including in the low case because the other retained vertex survives. Trim to r − 7, find nine and restore both anchors.

> The cutoff pairs are (30, 37) at r = 42 and (29, 36) at r = 41.

This proves the written target from 64 without external data. The next two pages address 63.

---

# A test on six independent rows

## Only orders 19 to 21 enter the new finite hypothesis

### 110   The two floors

Take a triangle-free graph with independence cap seven. It suffices to know that order 27 needs at least 81 edges and order 29 needs at least 102. The latter is impossible under degree cap seven, giving the first cutoff for r = 41. For the second use the former floor together with the 88 and 98 edges at orders 28 and 29 obtained with the lines 12d + 100 and 12d + 114 in §22. In a graph of order 36 and cap eight a deletion has degree six to eight by the original cutoff 30. In §22 the line 16d + 162 works for all three degrees.

> (36 − 16) · 288 < 36 · 162, so at least 145 edges are needed.

The maximum is 144. This proves the second cutoff conditionally. In particular only two of the five floors of §97 are needed, and even the first of those can be weakened by two edges.

### 111   The pair condition

Let Q be triangle-free with independence cap six, of order q from 19 to 21 and with at most 8q − 116 edges. Take six independent subsets of Q, allowing repetitions. The condition NoSix asserts that some two of the six rows jointly miss an independent six-set in Q.

In a cap-seven graph delete a vertex and its d neighbors. The remaining graph has cap six. If d ≥ 6, take the rows of any six of the neighbors into the remaining graph. They are independent. A missed six-set together with the corresponding pair of neighbors would be independent of size eight. Hence NoSix raises the three deletion floors to 37, 45 and 53 whenever d ≥ 6.

At order 27 use the first two improvements and keep 50 at q = 21, where d is only five. At order 29 use the third. The §22 lines 11d + 95 and 17d + 84 give the claimed floors since 16 · 160 < 27 · 95 and 12 · 202 < 29 · 84. Thus this single pair condition suffices for the target from order 63.

---

# Checking the pair condition

## Maximum number of compatible rows on each core

### 112   The compatibility graph

Enlarge each row to a maximal independent set. A pair that met every independent six-set still does so. For each maximal row list the independent six-sets disjoint from it. Every list is nonempty on the graphs below, so two equal enlarged rows fail the pair test. Join distinct rows when their lists are disjoint. Six rows passing the pair test would give a clique of size six.

The program six_rows.py enumerates maximal independent sets as maximal cliques of the complement. All independent six-sets are maximal by the cap. To find the largest compatible family, branch on the least remaining row, including it and restricting to its later neighbors, or excluding it. Stop when the number of remaining rows cannot improve the current best.

| Order | Edges | Graphs | Maximum 4, maximum 5 |
| 19 | 36 | 0 | 0, 0 |
| 20 | 43 | 0 | 0, 0 |
| 20 | 44 | 15 | 3, 12 |
| 21 | 50 | 0 | 0, 0 |
| 21 | 51 | 4 | 4, 0 |
| 21 | 52 | 70 | 63, 7 |

### 113   Scope of the check

The lower endpoints are the proved bounds of §§22, 53 and 86. The catalogues of §94 were regenerated by row_cores.py with respective slopes 4, 5, 5, 7, 10 and 9. It uses the averaging rule even below cap six, tracks the remaining number of misses permitted for each independent set, and agrees on every adjacency list after the shared canonical relabeling. The two extension algorithms in two_floors.py also reject all 89 cores.

The maximum is four on 70 cores and five on 19. Thus the computation supports NoSix. These checks are external. The source bound_from_six_rows assumes the pair condition, supplied in §147. The enumeration is external. The Lean argument uses its own coverage proof.

---

# A second argument at order 64

## Two successive anchors force exact common-neighbor counts

### 114   Smaller active residuals

First seek seven free vertices on 23 with an active vertex x. The uncolorable case follows from §4. Otherwise failure forces both augmented degrees at x to be at least five by R(3,6) ≤ 18. Hence its degree is six and its lone degree four. The two live neighbors span at most one edge. Give both spokes the color opposite that edge, choosing either color if it is absent. The other augmented degree is now four, a contradiction.

On 29 vertices seek eight with an active vertex. Again we can assume a good coloring. Failure forces both augmented degrees at least five by R(3,7) ≤ 24. An active vertex then has degree six or seven. Retaining one or two core neighbors as in §109 leaves 23 with an active vertex. This proves the claim.

### 115   Two failed anchors

Consider the colorable cases of §§107–108 at N = 35 and 42 with degree caps k = 8 and 9. Use the preceding transfers on m = 29 and 35 respectively, and on m − 6. At 42 use the 35-vertex result proved next. Each active vertex has degree at least six by §7. If its degree is below k, §109 leaves at least m vertices for the preceding transfer. If its core neighbors contain an independent triple the same holds. Hence each has degree k and at least k − 4 surviving core neighbors, with no independent triple among them.

For a surviving core edge xy, the G-link on those core neighbors of x is triangle-free. Within it y has at most two neighbors and at most two other nonneighbors. There is at least one such nonneighbor z since the link has at least four vertices. Retain y and z at x and trim to m − 1. If xy had at least k − 6 common G-neighbors in the residual, y would lose them and x, leaving degree at most five. Anchoring at y costs at most five, retaining one core neighbor at degree five or keeping z at smaller degrees. That leaves m − 6, a contradiction.

---

## Two contradictions to the forced structure

### 116   Restoring a center at 35

The link count in §115 gives at least (k − 4) − 3 = k − 7 common neighbors. Equality holds. Every active vertex therefore has exactly k − 4 surviving core neighbors. Every common G-neighbor of a surviving core edge belongs to both core neighborhoods, by applying the equality at each end.

At 35 choose an active x. Remove x and its at most four neighbors outside the core neighborhood. Add all G-edges between the surviving core neighbors of x to augmented red. Each added edge belongs to the core by the equality just proved. It has x as its only common neighbor in the original residual, so adding these edges creates no triangle.

At least thirty vertices remain. An independent eight in the enlarged color is free and its members adjacent to x are independent in G. All edges from this eight-set to x are nonlone. Thus x gives nine. In the uncolorable case one can also anchor at a vertex of the residual core, retaining three core neighbors to leave 29 and using §114 for that core.

### 117   Counting triangles at 42

The s active vertices now induce a 5-regular core graph. Each edge belongs to exactly two triangles there. Counting oriented edges and ordered triangles makes 5s even and 10s divisible by six. The two neighborhoods of any edge have union of size eight, so s ≥ 12.

In §22 use the line 13d + 241 at order 42, using 109 edges at order 33 and the original table elsewhere. Each augmented color needs at least 175 edges. Section 99 now gives 700 + 5s ≤ 756, impossible. This second written route to 64 uses §109 to finish. Both new Lean proofs at 64 await verification.

---

# Two centers at order 63

## A switch removes the need for stronger Ramsey bounds

### 118   Two degree tests

In a residual R of order N seek nine free vertices for N ≥ 34, or ten for N ≥ 41. Write k = 8 or 9 respectively. Suppose there is no free (k + 1)-set. By §§20 and 108 we can take a good coloring. As before all residual degrees q are at most k. Every augmented color has independence number at most k, so deleting a vertex and its neighbors in this color leaves fewer than 30 or 37 vertices by §22. Thus its minimum degree is at least four.

For two distinct nonadjacent vertices in that color, write d and d′ for their degrees and c for the number of their common neighbors. Deleting both closed neighborhoods leaves fewer than t vertices, with t = 24 or 30. An independent (k − 1)-set there would extend by the two vertices. Hence

> N + c ≤ d + d′ + t + 1.

### 119   A triangle would allow a switch

Let T consist of the vertices with at least eight live neighbors in R. At k = 8 every vertex of T has q = 8, lone degree zero and both augmented degrees four. By §118 two such vertices must be adjacent in both colors, impossible.

At k = 9 the lone degree on T is at most one. The two augmented degrees sum to at most ten. For a live red edge xy within T, the blue degree sum is at least ten by §118. Equality forces no common blue neighbor. Switch xy to blue. This gives another good coloring. Now xy is absent from augmented red and the red degree sum is at most 20 − 10 − 2 = 8, contradicting §118.

Thus the opposite degree sum on each live edge within T is at least eleven. In a triangle take xy and xz red and yz blue, exchanging colors if necessary. The blue degree at x is at most six, so both y and z have blue degree at least five. Their red degrees sum to at most ten, impossible. Hence T is triangle-free.

---

## Prescribing blue at one vertex or two

### 120   Two triangle-free sets

Begin on a set of centers Z together with two triangle-free vertex sets P and Q. The sets P and Q may overlap. The centers lie outside their union and each center has its entire neighborhood in R contained in one of the two sets. Suppose every vertex still outside the starting set has at most seven live neighbors in R.

Color edges within P or within Q red and all other initial edges blue. In a red triangle two edges would come from the same set, putting all three vertices there. A blue triangle through a center would have its opposite edge red. In a triangle avoiding the centers two vertices must lie together in one set. Thus the coloring is good. Extend by §106. No center has a red spoke.

If T is nonempty take x in T, with Z = {x}, P = T minus x and Q the neighborhood of x in R. Section 119 and K₄-freedom give the two triangle conditions. The augmented red degree at x is now at most one, contradicting §118. Hence every vertex has at most seven live neighbors.

### 121   Two active vertices suffice if nonadjacent

We can now prescribe blue at any one vertex. Thus every vertex has at least four lone edges by §118. Given two nonadjacent active vertices, use both as centers with their neighborhoods as P and Q. Both augmented red degrees are at most four, since an active vertex has at most four incident edges outside F. Section 118 would give N ≤ 33 or N ≤ 39. This proves both transfers.

At N ≥ 41 three active vertices also suffice. In a failure all active vertices form a clique. At a vertex x of an active triangle the degree is at least five by the lone bound and at most six, since at most two neighbors are in its F-link. Retain one such neighbor at x. At least 35 vertices remain with an active one. Sections 107–108 at r = 42 give nine, and x gives ten.

---

# The residual of a pair

## Choose the partner before the second deletion

### 122   Keeping an active pair

Take n ≥ 63 and the original pair cut of §21. At least 48 vertices remain in R, including nonadjacent active vertices x and y. The degree q of x in R is at most nine. Assume there is no free eleven in R, so its degree cap is ten.

Anchor at x. Keep all nonneighbors distinct from x and a G-independent set of F-neighbors. For q ≤ 7 the choices in §109 cost at most six and preserve an active vertex. Find ten on at least 42 by §§107–108. For q = 8 keep two F-neighbors. For q = 9 keep three if possible. In both cases §121 gives ten on at least 41. Restoring x suffices.

### 123   The link without an independent triple

Otherwise q = 9. The F-neighbors of x in R form a set L of at least five vertices. In G on L each v has at least two neighbors by §100 and at most two since its neighbors are independent. Its nonneighbors P in L other than v form a clique of size at least two. Put U equal to the nonneighbors of x in R except x, and Q equal to the F-neighbors of v in U.

Keep v and a partner w in P at x, leaving S = U together with v and w, of size at least 40. The F-neighbors of v in S are exactly Q, independently of w. Its degree d in S is at most seven since x and two link neighbors were lost.

For d ≤ 5 anchor at v as in §109, keeping w at low degree or one F-neighbor at five. Find nine on at least 35. Otherwise |Q| ≥ d − 4. If Q contains a nonadjacent pair, retain it at v and use §121 on at least 34. Otherwise Q is a clique in a triangle-free link, so it is an edge and d = 6. Some w in P misses some z in Q, since two complete cross-linked edges give a K₄. Choose this w and keep z at v. Both survive on at least 34. Apply §121 and restore v, x and the original pair.

---

# Replacing the leaf neighbors

## The residual of a star can gain a vertex

### 124   Two choices outside the center

In the star cut on page 7 let b be the center and a and c the leaves. For each leaf its pool consists of its F-neighbors outside the closed G-neighborhood of b. We want two active vertices W outside that neighborhood. At each leaf the edges to W must be live and its neighbors in W independent.

If each pool has a vertex missing the opposite leaf, use these two distinct vertices. Each leaf then sees only its own choice in W. Otherwise suppose the entire pool of a sees c. Delete the edges of F incident to a and take a good coloring by minimality. The pool of a contains an edge of each color. Indeed, if there is no red edge, color the spokes from a to the pool and b red. Color its other F-spokes blue. The latter neighbors all see b and hence are independent by K₄-freedom. Since b misses the pool this extends the coloring to F, a contradiction.

The two colored edges have at least three distinct endpoints. Choose two nonadjacent ones in this triangle-free link. Both are active. Each edge to c is live because the other end of an incident pool edge also sees c. This gives W.

### 125   The exchange

The star leaves at least 41 vertices and retains an F-neighbor z of b. With three or more active vertices use §121. Otherwise remove all active vertices except z, losing at most one. Neither leaf sees z by legality at b. Every retained neighbor of either leaf was an F-neighbor by the construction on page 7. Thus each leaf now sees only b among the anchors and remaining vertices.

Insert W. Its members are active and miss b, so neither is still present or an anchor. Nothing changes at b. Each leaf sees b and an independent subset of W by live edges. The cut is legal and leaves at least 42 with z active. Sections 107–108 give ten. Restore the star to obtain thirteen.

This completes the written argument at H = 13 from order 63. The Lean statement bound_from_63 is part of the replay in §842.

---

## Two independent refinements of the earlier tests

### 126   Only maximal rows

The direct argument above uses neither of the following tests. For §111 the previous lower bounds and parity leave precisely the six order and edge-count pairs in §112. In each graph enlarge all six rows to maximal independent sets. Require each maximal row to miss an independent six-set. If two enlargements agree, this already gives the conclusion. Otherwise there are six distinct maximal rows. Require two to miss a common six-set. This witness still works for the original rows, which proves the reduction. The hypothesis WindowTests packages these two tests. Section 147 returns to them.

### 127   Charging the blank contacts

In §§102–105 keep track of the direction of each edge. Put b(i) = 1 for i = 0 and zero otherwise, and w(i) = max(i − 1,0). The identity in §102 gives

> C(i + j) + a(i) + a(j) + b(i)j ≤ 14 + w(i)w(j) + b(i).

At each blank the sum of j over its neighbors is at least six since it sees all marks. Its degree is at most eight. Thus the net allowance for blanks is at most 2t over ordered edges. In §104 replace t² by 4t, retaining the older bound as well. At 131 edges the old margin for (6,20,38) is four. The new margin is minus eight. Under the same floor assumptions 44 triples remain at 131 edges and seven at 132. The checked lists still have 58 and eleven.

---

# Testing the maximal rows

## From adjacency masks to a rooted classification

### 128   A signature for each row

Number the vertices of Q. Visit them in reverse order, keeping the chosen set and the union of its closed neighborhoods as two bit masks. Always try skipping the next vertex. Try taking it if it lies outside the second mask. At the end keep only leaves where the second mask covers Q. The choices are independent by construction. Following the choices of any maximal independent set reaches a retained leaf since otherwise an uncovered vertex could be added.

Use one bit position per output. The signature of a row sets just the positions of disjoint outputs of size six. Require every signature to be nonzero. To exclude six pairwise disjoint signatures, try each first position and recurse on later signatures disjoint from that one. This catches every failure by taking its earliest member at each step. Two equal nonzero signatures share a witness.

The 89 graphs of §112 give 22,944 rows, including 28 of size less than six. Both tests pass in the external search. The Lean source supplies one calculation per graph.

### 129   Which graphs need to be covered?

Delete a root of degree d and its neighbors. The remaining graph has order q = n − 1 − d, c edges and independence cap five. In each window (n,e) require a numbering by one of the 89 masks whenever (q,c) occurs in the third column.

| n, e | a, b | Smaller pairs (q, c) | Cases |
| 19, 36 | 6, 50 | (14, 20) | 1 |
| 20, 43 | 8, 52 | (14, 20), (15, 25) | 2 |
| 20, 44 | 6, 62 | (14, 20), (15, 25–26) | 3 |
| 21, 50 | 8, 62 | (15, 25) | 1 |
| 21, 51 | 10, 54 | (14, 20), (15, 25–26) | 3 |
| 21, 52 | 9, 60 | (14, 20), (15, 25–27), (16, 31) | 5 |

For an unlisted Q, the cap-five floors and these omissions give 2c + 2d² ≥ ad + b at every root. Sum as in §22 to get (n − a)2e ≥ nb, false in each row. The 15 cases use only five smaller pairs. The search in row_cuts.py finds 110 smaller graphs and recovers all 89 full graphs. Sections 138–147 address this input.

---

# Near equality in the weighted bound

## Independent triples have a common neighbor

### 130   One edge below the maximum

On a triangle-free graph use nonnegative integer vertex weights of sum W equal to nine or ten. Write H for the sum of endpoint products over unordered edges, and P for the integer part of W²/4. Suppose H ≥ P − 1. We claim that any independent set S of at least three positive vertices has a common neighbor of positive weight.

Discard zero weights. Take a neighborhood B of largest weight b and let C be its complement of weight c. Count edges in both directions. From B the contribution is at most bc since B is independent. From C it is at most cb by maximality of b. Since bc ≤ P and the two contributions sum to 2H, each is at least P − 2.

Now Wb ≥ 2H gives b ≥ 4. Also c ≥ 3 since otherwise bc ≤ 16. If each vertex of B missed a vertex of C the loss from B would be at least b, impossible. Hence some vertex sees all of C, making C independent too. The same loss argument now gives a vertex of C seeing all of B.

If S met both sides there would be at least two missing cross edges, since the two part sizes have product at least two. This loses at least two in each direction, impossible. Thus S lies on one side and the opposite side supplies the common neighbor.

### 131   Retaining the surplus of each floor

Return to §§102–104 and 127 with the same floor assumptions. For each omitted pair write n for the order after restoring its four other marks. Let D sum the differences between the cap-seven floors and 10n − 187 over the fifteen pairs. Each difference is nonnegative and is at least one for n ≤ 25.

The layer test requires 6 ≤ d + i ≤ 9. Thus h ≤ 3 and the vertex inequality in §104 holds at rate nine throughout. For i ≤ 3 or i = 6 the charge a(i) is at most nine. At i = 4 or 5 it is ten, but the slack at h = 0 is three or nine respectively. With H defined using w(i) from §127, summing gives

> 2589 + 9t + 3p + D ≤ 14e + 22s + 9L + t + H.

---

# Two more exclusions

## The omitted pairs of a large row

### 132   A gain of at least two

At e = 131 consider (t,p,s) = (5,23,38) or (6,19,38). The first gives L = 1 and W = 9, the second L = 0 and W = 10. By §131 we need H ≥ 19 + D or H ≥ 24 + D respectively. Thus §130 applies and D ≤ 1.

Each of the six mark rows has size at least six. Some mark a has a row of size at least seven since the sizes sum to 38. At most four vertices are private to a. The other vertices of its row form an independent set of at least three positive vertices. By §130 a vertex x of positive weight sees all of them.

Adjacent labels are disjoint. Hence x omits a. For each mark b on x the rows of a and b are disjoint. Indeed a vertex carrying both would be a nonprivate member of the row of a adjacent to x and sharing b with it. Omitting a and b therefore leaves order at most 34 − 7 − 6 + 4 = 25 after restoration. The label of x has at least two marks. These give two distinct gains in D, a contradiction.

### 133   The conditional lists

Apply §§104 and 127 and remove both cases in §132. At 131 edges this leaves 42 triples, distributed as 1, 3, 6, 10, 12, 9 and 1 for t from zero to six. At 132 edges there remain one, three and three for t from two to four. RamseyEndpointLists records the triples. Membership is necessary for the long rows under the stated hypotheses. Whether any listed case passes the layer test remains open.

Neither these lists nor the rooted classification is used in §§118–125. The checked lists at this stage have 58 and eleven triples.

---

# A sharp bound on sixteen vertices

## A low vertex forces a second low vertex

### 134   A pair of degree three

We return to §129. In a triangle-free graph with independence cap five on sixteen vertices we claim that at least 32 edges are necessary. Section 22 gives 31. Suppose there are exactly 31. Write R(v) for the sum of the degrees of the neighbors of v. Removing v and its neighbors loses exactly R(v) edges.

Every degree is at least two since the cut has cap four and order at most thirteen. At degree two the cut needs at least 26 edges, so R(v) ≤ 5. A neighbor w has degree two. Its other neighbor x has degree at most three, since R(w) ≤ 5. But x survives in the cut at v by triangle freedom. There it loses w, while in a cap-four graph of order thirteen every degree is at least four by the cutoff nine. This excludes degree two.

The degree sum is 62 so take a vertex v of degree three. Two degree-three vertices cannot share a neighbor. They would be nonadjacent with at least nine common nonneighbors outside the pair, giving four independent vertices to add to the pair. Now the cut at v has twelve vertices and needs twenty edges. Thus R(v) ≤ 11. Its neighbors have degrees 3, 4, 4. Call the first w. The same rule applies at w with partner v.

### 135   Inside the cut

Write T for the cut at v. It has twenty edges and degrees three or four by the cutoff nine and cap four. Each degree-three vertex of T sees at most one vertex of degree four there. Indeed its cut in T has eight vertices with cap three, requiring ten edges. Its neighbor sum in T is at most ten.

Label a vertex of T by the neighbors of v it sees. The sum of label sizes is 11 − 3 = 8. Thus the set D of vertices with empty label has size at least four. For a neighbor a of v its row consists of the neighbors of a in T. They are independent. Any row whose members have original degree at most four has only singleton labels, since each member still has degree at least three in T. Such a row together with D has cap three, since we can add the other two neighbors of v.

---

# Accounting for distant vertices

## The partner row leaves no room for degree five

### 136   The two contacts

Apply §135 to the row of w. It has two members and both have original degree four. Each neighbor of either member in D has original degree at least four. Otherwise it and w would be degree-three vertices sharing a neighbor. Its degree stays unchanged in T. Thus each row member sees at most one vertex of D by §135.

At most two vertices of D miss both members. Three would contain a nonadjacent pair, violating the cap of three with the row. Consequently D has exactly four vertices and each member of the row sees one of them. This uses up its one possible neighbor of degree four in T. The eight nonempty labels in T are all singletons.

Suppose z has degree five. It sees neither v nor w, so lies in both cuts. In each it must lose a neighbor and can lose only one by the singleton conclusion. Choose its contact x among the neighbors of v. Since x differs from w, it is in the row of v in the cut at w. In that cut x sees z of degree four with a nonempty label. This contradicts the conclusion just proved for the partner row, now with v and w interchanged.

### 137   A row of three

The sum 62 now forces all vertices except v and w to have degree four. In particular every vertex of D has degree four in T. A degree-four neighbor of v has a row of three. It has only singleton labels by §135, and its members have degree three in T. At most three edges go from this row to D.

But every vertex of D must see the row by the cap of three. This already requires four edges. In fact §35 requires at least 2 · 4 − 3 = 5, as used in the Lean source. This proves the lower bound of 32. The four-regular graph in RamseyActiveExamples attains it. The external check tests all 8,008 six-sets directly.

---

# Smaller families for the row tests

## Two choices of rooted hypotheses

### 138   Thirteen cases by averaging

In §129 remove (16,31) at 52 edges by §137. At 51 edges take (a,b) = (8,64) and keep only (15,25) and (15,26). For degrees three through six the lower bounds for 2c + 2d² in an unlisted graph are 94, 96, 104 and 112. Each is at least 8d + 64, and 13 · 102 < 21 · 64. These two changes give the thirteen cases in RootCoverage.

### 139   Replacing the largest family

Only (21,52) uses the 101 graphs at (15,27). Instead keep (14,20) and (15,25–26), add (16,32), and test (14,22) only for a cut containing an isolated edge in a graph with a unique degree-six vertex. Assume an unlisted graph. Degrees range from three to six. Avoiding the four ordinary cuts gives R(v) at most 14, 19, 25 and 31 respectively.

Sum 2R(v) + 10d ≤ 50 + 2d² over all vertices. The total slack is 50 · 21 − 10 · 104 = 10 since the sums of R(v) and d² agree. A three costs ten and a four costs four. A three would be the only vertex below five and would have neighbor sum at least fifteen. So there are at most two fours and no threes.

There is a four by the degree sum. It needs another four next to it by the limit 19, so the two fours are adjacent. Their other neighbors have degree five. The degree sum forces a unique six z. Each of its six neighbors has degree five and must see a four by the limit 25. This uses all six outgoing edges of the pair. Deleting z and its neighbors leaves fourteen vertices, 52 − 30 = 22 edges and the pair isolated, as required.

FocusedCoverage has thirteen ordinary cases and the special one. The smaller graphs number 1, 1, 7, 5 and 2 at (14,20), (15,25), (15,26), (16,32) and the restricted (14,22). The external search recovers all 89 graphs. We next supply the focused cases, which also imply RootCoverage. For the later Lean replay see §842.

---

# A common chain of cuts

## The two graphs needed for the three edge floors

### 140   Four forced cuts

Write a graph type as (cap, order, edges). Consider the four types on the left. At each step we can cut at a vertex of degree two to reach the type on the right.

| Type | Next type | Maximum distant set |
| (2, 5, 5) | (1, 2, 1) | 0 |
| (3, 8, 10) | (2, 5, 5) | 2 |
| (4, 11, 15) | (3, 8, 10) | 5 |
| (5, 14, 20) | (4, 11, 15) | 8 |

The average degree is below three. Degree zero or one leaves too many vertices by the preceding cutoff, except at order fourteen. There a degree zero leaves thirteen vertices requiring 26 edges. A degree one loses at least one edge and leaves twelve requiring 20.

Let v have degree two. Its distant set D has cap two less than the original cap, since both neighbors can be added. The cut at v needs at least c edges, with c given in the middle column. The neighbor sum R(v) is at most e − c, where e is the original size in edges. At most R(v) − 2 vertices in the cut see either neighbor. Hence n ≤ 1 + R(v) + |D|. The last column makes R(v) ≥ e − c in every row. The cut is tight.

### 141   The other way to eleven

At (5,15,25) degrees are three or four. The cutoff and the 26-edge floor at order thirteen exclude degrees zero and one. Degree two has neighbor sum at most five and is excluded as in §90, since the twelve remaining vertices have minimum degree three. A five has neighbor sum at most 18 and so sees a three. But that three has neighbor sum at least 11, leaving fewer than 15 edges on eleven vertices.

If no three leaves exactly 15 edges, the cuts at degrees three and four have at least 16 and 10 edges. Thus 2c + 2d² ≥ d + 47 in both cases. Summing gives 14 · 50 ≥ 15 · 47, false. We reach (4,11,15) again.

---

# Checking the extensions

## Keeping equal rows and counting misses

### 142   A complete search

Suppose the cut has cap k and c edges. Its vertices are already numbered. Generate all independent sets as in §128, keeping every leaf. Put t = e − c − d. Order the d rows by size, then by mask. With r rows left and budget u a shortest remaining row of size s satisfies

> rs ≤ u ≤ s + (r − 1)k.

Try each such row. Keep all later choices in this order, including equality, except those jointly missing an independent k-set with the chosen row. Such a set with both neighbors would exceed the cap k + 1. Subtract s and repeat. At a leaf, for each independent set I in the cut, add its size to the number of rows missing I. Reject a sum above k + 1. The counted neighbors can all be added to I. Conversely, an independent set containing the root can have at most k other vertices.

Every actual graph follows one branch, even if two rows agree. For a surviving list the certificate numbers the target vertices by distinct positions among the cut vertices, the d neighbors and the root. Check each position and compare adjacency on all ordered pairs. Equal orders make the injection onto. This needs no uniqueness claim about the numbering algorithm.

### 143   The three floors

Starting at the empty cut for the single edge, the numbers of lists at orders 2, 5, 8, 11, 14 and 15 are 1, 1, 5, 4, 4 and 8. Each stage uses just one target graph. For §91 the two cuts at (14,20) have budgets 12 and 18. The pair test leaves 14 and 80 lists. Each admits an independent seven at the last test. At (15,25) the budgets 14 and 20 leave no lists even before that test.

This gives the computed minima 37, 44 and 51 with §92 for attainment. In source tight_six_floors supplies all three inputs of §93. The 34-vertex tests now start at 121 edges with no additional floor assumption. The tests themselves remain open.

---

# From the small cuts to the catalogue

## Nine cases use the two tight graphs

### 144   The first twelve images

Four cases of §139 were excluded in §143. At (15,25) the budgets for the remaining full sizes 44, 51 and 52 are 15, 21 and 22. All fail the pair test. At (14,20) in the 52-edge window the budget is 26. The final test rejects all 1,264 pair survivors. In the 44-edge window the budget is 19. Of 1,516 pair survivors, 144 pass. Their numberings give twelve of the fifteen catalogue graphs in this window.

### 145   Selecting the other smaller graphs

For each type use a line ad + b with (n − a)2e < nb. Some cut satisfies 2c + 2d² < ad + b by §22. Put q = n − d − 1. Apply the cutoff and edge floor at cap one less and the maximum degree at that cap. The resulting pairs are listed in full. The last column counts target graphs for the original type.

| Type | a, b | Pairs (q, c) | Graphs |
| 2, 4, 2 | 0, 5 | (2, 1) | 1 |
| 2, 4, 3 | 0, 7 | (2, 1) | 1 |
| 3, 7, 6 | 1, 11 | (4, 2) | 1 |
| 3, 7, 7 | 3, 9 | (4, 2), (4, 3) | 2 |
| 3, 8, 11 | 6, 6 | (4, 2) | 1 |
| 4, 10, 10 | 0, 21 | (7, 6) | 1 |
| 4, 11, 16 | 5, 18 | (7, 6), (7, 7) | 6 |
| 4, 12, 21 | 1, 39 | (8, 10), (8, 11) | 2 |
| 5, 15, 26 | 3, 42 | (11, 15), (11, 16), (10, 10) | 7 |
| 5, 16, 32 | 7, 37 | (11, 15), (11, 16), (10, 10) | 5 |

Apply §142 to every member of each smaller family in the third column. Each is available earlier in this table or from §§140–143.

---

# Completing the six windows

## All five remaining cases

### 146   The isolated pair

At the special cut of §139 the two adjacent vertices have degree sum at most two in the cut. Both have degree one. Cutting at either leaves (4,12,21). Restoring the isolated edge to the two possibilities of §145 gives the two inputs in the last row below. We accept all their completions, dropping the requirement of a unique six. The last two columns count lists after the final test and distinct images in the catalogue.

| Full | Cut | Lists and images |
| 20, 44 | 15, 26 | 180 lists, 15 images |
| 21, 51 | 15, 26 | 72 lists, 4 images |
| 21, 52 | 15, 26 | 626 lists, 70 images |
| 21, 52 | 16, 32 | 333 lists, 70 images |
| 21, 52 | 14, 22 | 140 lists, 24 images |

### 147   What the computation gives

The union reaches all 89 graphs. Coverage follows in the other direction from the forced cuts and the numberings of every surviving list. Combining with the maximal-row tests of §128 yields NoSix. Sections 110–111 give the cutoffs 29 and 36 for independent sets of eight and nine, hence a second argument from order 63.

The separate replay cut_replay.py reads the masks and checks all 2,031 numberings across 73 searches. For every subset it computes the independence number by deleting a vertex or taking it and deleting its closed neighborhood. For each group of chosen neighbors this gives the exact number that can be added in the cut. The replay agrees on all lists, including 28 empty searches.

The source bound_from_catalogue63 has no extra finite hypotheses. The Lean replay of §842 includes it and the direct argument. The stronger layer tests of §§102–105 and 130–133 are separate. Erdős #151 remains open.

---

# The cutoff at twenty-three

## Two cuts and one test on maximal rows

### 148   Avoiding order seventeen

Suppose a triangle-free graph on 23 vertices has independence number at most six. Write d for the degree of a root and c for the number of edges outside its closed neighborhood. Every degree is five or six by the cutoff at 18 for cap five. There are at most 69 edges. Use §94 with slope 13. Some root satisfies

> 2c + 2d² < 13d + 61.

Indeed (23 − 13) · 138 < 23 · 61. In degree five the remaining seventeen vertices need 38 edges by §22. This gives 126 on both sides, which is impossible. In degree six we have sixteen vertices with c ≤ 33. By §137 we have c ≥ 32.

Section 145 gives the five graphs at 32 edges. To obtain the 39 graphs at 33 edges use (a,b) = (6,42) in §145. The smaller pairs are (12,20), (11,15), (11,16) and (10,10). At (12,20) the line (1,37) leaves only (8,10), giving eight lists and one graph. In order, the four searches for 33 edges give 152, 260, 536 and zero lists. The 948 numberings cover all of them.

### 149   Six neighbors must miss a five-set twice

Enlarge each of the six rows to a maximal independent set in the cut. Use §128 with signatures of missed five-sets. An independent five is already maximal. Every signature is nonzero, so equal signatures at two neighbors give a common missed five-set. Among distinct signatures the largest number with pairwise zero intersection is four on 30 graphs and five on 14 graphs. The two families have 430 and 3,098 maximal rows, including 430 and 3,079 five-sets.

Thus two neighbors and five vertices of the cut are independent, a contradiction. With the witness on 22 vertices this gives the equality of §95. The source ramsey_seven23 states the upper bound.

---

# Numbering the larger families

## A sequential certificate

### 150   One integer per output

For the larger searches use the same admissible lists as in §142. Traverse the pool in increasing mask order, as in the recursion that skips the highest remaining bit first. Along any branch the selected rows are ordered by size and then mask. Across completed branches the tuples are in lexicographic order of the masks themselves. The certificate supplies exactly one integer for each surviving tuple in this order.

The low ten bits select a target graph. Starting just above them, successive groups of five bits give its vertices as positions in the extension. First come the q old positions, then the d neighbors, then the root, starting at zero. Check the target index and length, the validity and distinctness of the positions and every adjacency bit. Both lists must end together. A valid numbering gives an isomorphism regardless of how the integers were found.

### 151   Smaller families used below

Use the lines and the selection rule of §145. The type gives cap, order and edge count. At (14,22) we now need the full family, including graphs without an isolated edge.

| Type | a, b | Pairs (q, c) | Graphs |
| 3, 6, 3 | 1, 6 | (4,2) | 1 |
| 4, 9, 7 | 1, 13 | (6,3) | 1 |
| 4, 10, 11 | 1, 20 | (7,6) | 2 |
| 4, 10, 12 | 2, 20 | (7,6), (7,7), (6,3) | 10 |
| 5, 13, 15 | 2, 26 | (10,10) | 1 |
| 5, 13, 16 | 1, 30 | (10,10), (10,11), (9,7) | 4 |
| 5, 14, 21 | 3, 34 | (11,15), (10,10), (10,11), (10,12) | 16 |
| 5, 14, 22 | 2, 38 | (11,15), (11,16), (10,10), (10,11), (10,12) | 177 |
| 5, 15, 27 | 4, 40 | (11,15), (11,16), (10,10), (10,11) | 101 |

---

# Upper budgets

## When a smaller sum is allowed

### 152   The cap-six families

Continue §151 with cap six. At (17,24) there are no completions. Hence the floor at seventeen increases from 24 to 25, attained by either member of the next family. At eighteen the unique graph attains the earlier bound of 30.

| Type | a, b | Pairs (q, c) | Graphs |
| 6, 17, 24 | 1, 46 | (13,15) | 0 |
| 6, 17, 25 | 3, 42 | (13,15), (13,16) | 2 |
| 6, 18, 30 | 2, 54 | (14,20) | 1 |
| 6, 18, 31 | 3, 52 | (14,20), (14,21), (13,15) | 15 |
| 6, 19, 37 | 5, 55 | (15,25), (14,20), (14,21) | 11 |
| 6, 19, 38 | 5, 57 | (15,25), (15,26), (14,20), (14,21), (14,22), (13,15) | 417 |
| 6, 20, 45 | 7, 59 | (15,25), (15,26), (15,27), (14,20), (14,21) | 479 |

The external replay of §§151–152 checked 53,499 numberings across 428 searches. It uses the subset recursion of §147. For (20,44) and (21,51) take the fifteen and four entries of the earlier catalogue selected by order and degree sum. A layout preserves both quantities.

### 153   Searching through a given edge count

With at most e edges the sum of the row sizes is at most t = e − c − d. Use §142 with only the first inequality rs ≤ u. Retain multiplicity, the pair test and the test on every independent set at a leaf. Alternatively enlarge the rows first and charge zero for each, ordering the maximal rows by mask. Any missed set still misses the original rows. Failure of either search therefore rules out the cut. Which search to use can be decided separately for each graph.

---

# Seven edge bounds at cap seven

## All six numerical inputs of the active argument

### 154   The cuts below the lines

For each order n suppose there are at most e edges. As in §148 choose a root with 2c + 2d² < ad + b. Apply §§22 and 143 to the cut. The entries here give degree and cut size. Its order q is n − d − 1.

| Order | e | a, b | Pairs (d, c) |
| 22 | 41 | 6, 60 | (4,24), (4,25) |
| 23 | 48 | 4, 80 | (4,30), (4,31), (5,24) |
| 24 | 55 | 4, 92 | (4,37), (5,30) |
| 25 | 64 | 4, 108 | (4,44), (4,45), (5,37), (5,38) |
| 26 | 72 | 8, 100 | (5,44), (6,37) |
| 27 | 82 | 10, 104 | (5,51), (6,44), (6,45), (7,37) |
| 28 | 92 | 13, 99 | (6,51), (6,52), (7,44), (7,45) |

The two cuts with c = 24 have empty families. Apply §147 at order 27 to (6,44), and at 28 to (6,51), (6,52) and (7,44). Each has six neighbors whose rows would contradict NoSix. Use §153 everywhere else. In order from 22 to 28 the numbers of tests are 2, 16, 12, 922, 26, 494 and 479. The numbers using all rows are 2, 16, 12, 922, 21, 4 and zero. No list passes.

### 155   Consequences

The resulting floors are 42, 49, 56, 65, 73, 83 and 93. The examples in RamseyEarlierExamples and RamseyActiveExamples attain the first five. We make no claim of sharpness for the last two. Together with §§147 and 149 this supplies all of ActiveCuts.Inputs for finite vertex types in the first universe. The lifts in §98 now give the 125-edge threshold at 34 vertices and R(3,10) ≤ 43 in source. The separate 41-vertex question remains open here.

---

# Six blanks at 131 edges

## Only four distributions of restored orders remain

### 156   A stronger surplus

Consider a passing long layer at 131 edges with six blanks. Section 133 leaves only (6,18,38). There are ten other vertices after removing blanks and private vertices, and their label sizes sum to twenty. Thus all ten have double labels. By §102 the fifteen restored orders sum to

> 60 + 6 · 15 + 18 · 10 + 10 · 6 = 390.

For each restored order n use the new floors in §155. Above the line 10n − 187 the gains at 22 to 28 are 9, 6, 3, 2, 0, 0 and 0. Below 22 the gain is at least five by §22. Let D sum the gains. In §131 the missing degree L is zero, and H counts edges among the ten doubles. Thus H ≥ 21 + D and H ≤ 25, so D ≤ 4.

### 157   Excluding a restoration of order 24

If any order is below 25 it must be 24. It uses three of the four available units. Every other order is at least 26, so the older gains of §131 sum to just one. But H ≥ 24. The common-neighbor argument of §132 applies to the ten doubles and forces two different pairs with positive older gain. This is impossible.

There are at most two orders of 25. Since the average order is 26 and no order exceeds 28, the counts at 25, 26, 27 and 28 are one of

> (0,15,0,0), (1,13,1,0), (2,11,2,0), (2,12,0,1).

The order counts alone remove no triple. An independent count of edges among the doubles rules out all four distributions.

---

# Ten vertices of small degree

## The last case with six blanks at 131 edges

### 158   Counting neighbors outside a set

Let Q be triangle-free of order 34 and independence number at most eight. Suppose U consists of ten vertices of degree at most seven in Q. Write d(v) for degree inside U and B(v) for the sum of the internal degrees of the neighbors of v in U. We claim U spans at most twenty edges.

For v in U, the d = d(v) neighbors in U are independent. The vertices outside U missed by all these neighbors have independence number at most 8 − d. By §22 there are fewer than r of them, where r is the cutoff for cap 8 − d. At most 7d − B(v) contacts go outside. Thus

> 24 + B(v) < r + 7d.

For d from zero to seven the cutoffs are 37, 30, 24, 18, 14, 9, 6 and 3. In each case r + 14d ≤ d² + 54, so B(v) + 7d ≤ d² + 29.

### 159   The cancellation

Summing B(v) counts the sum of the squares of the internal degrees. These terms cancel, leaving seven times the internal degree sum at most 290. The degree sum is even, hence at most 40.

In §156 each of the ten doubles has degree at most seven in Q. Their weights are all one, so H ≤ 20. But §156 requires H ≥ 21. This excludes (6,18,38) and leaves 41 triples at 131 edges. The argument uses no restoration histogram.

---

# The sharp floor at 26

## A minimum graph cannot sit under five spokes

### 160   Covering the 73-edge graphs

Take a triangle-free graph on 26 vertices with cap seven and 73 edges. Use §94 with a = 10 and b = 90, since 16 · 146 < 26 · 90. Select a vertex of degree d whose deletion with its neighbors leaves c edges with 2c + 2d² < 10d + 90. Sections 22 and 143 give precisely the following possibilities. The budget 73 − c − d is exact.

| Cut | d, budget | Graphs, nonempty | Outputs |
| 20, 44 | 5, 24 | 15, 12 | 320 |
| 19, 37 | 6, 30 | 11, 0 | 0 |
| 19, 38 | 6, 29 | 417, 12 | 458 |
| 18, 30 | 7, 36 | 1, 0 | 0 |

Use §§142 and 150 on the families of §§151–152. The 778 numberings give the same 62 targets from either nonempty branch. The separate check by induced independence numbers verifies the slots, including each adjacency, in the emitted order.

### 161   The pair test

The 62 graphs have 51,096 maximal independent sets in all. Every one is a seven-set. The numbers per graph are 776, 784, 812, 824 and 848 on respectively 3, 10, 16, 2 and 31 graphs. For each row form the signature of the seven-sets it misses. Every signature is nonzero. The maximum number of pairwise disjoint signatures is four on every graph.

As in §149, if the graph is left after deleting a vertex and its neighbors in a graph of cap eight, enlarge each neighbor row to a maximal one. Five neighbors would include two missing the same independent seven, contradicting the cap. Thus at order 26 the cut needs at least 74 edges whenever the deleted vertex has degree at least five. The example of §97 still attains 73 without this extension requirement.

---

# Two further rows of bounds

## Where the extra edge can be used

### 162   Applying the deletion identity

At cap eight, order N and cut order 26, the deleted degree is N − 27. Use the extra edge of §161 only from N = 32 onward. Elsewhere use the ordinary floors of §§22 and 155. In the table each pair gives slope and intercept in §22. In the cap-nine column use the cap-eight entries in turn, keeping the old cutoff at 37.

| Cap eight | Size, line | Cap nine | Size, line |
| 27 | 59 (2,108) | 36 | 113 (10,162) |
| 28 | 67 (6,104) | 37 | 123 (9,185) |
| 29 | 75 (8,108) | 38 | 133 (13,174) |
| 30 | 84 (8,122) | 39 | 144 (14,184) |
| 31 | 92 (12,112) | 40 | 155 (13,208) |
| 32 | 103 (9,147) | 41 | 169 (12,238) |
| 33 | 114 (12,144) | 42 | 182 (15,233) |
| 34 | 126 (12,162) | | |
| 35 | 137 (17,140) | | |

### 163   Why 125 edges no longer suffice

For N = 34 the degree-seven cut has order 26. With 74 edges its doubled size plus twice the degree squared is at least 246, exactly 12 · 7 + 162. At degree eight the order is 25 and the ordinary 65 edges give 258, again equality. The other permitted degrees satisfy the same line. With at most 125 edges the degree sum is at most 250, but 22 · 250 < 34 · 162.

The 126-edge floor applies to every residual, independently of any labeling. Both lower tests can start there. In the full 41-vertex graph the new bound gives e + s + 6 ≥ 169. The next argument gives a stronger incidence restriction for long rows.

---

# Two successive mark deletions

## A line of slope nine for all fifteen restorations

### 164   Which mark to delete first

Use the notation of §102. Suppose all six rows have length at least six and their lengths sum to s ≤ 39. In every omitted pair a,b at least one row, say b, has length at most seven. Otherwise the total is at least 40.

Delete b and its neighbors in the rebuilt 41-vertex graph. This removes the root and the row of b as well as b, leaving at least 32 vertices of cap eight. Delete a and its remaining neighbors there. This leaves precisely the graph of §102 for that pair, including the other four marks. If the order n is 26 the second deleted degree was at least five, so §161 applies. At other orders use §§22 and 155. In every case

> E ≥ 9n − 160.

Equality in this line is possible arithmetically at 24, 25, 26 and 27. Without the extra edge at 26 the claimed line would fail for the witness in §97.

### 165   The new sum

Retain C(i), a(i), b, W and H from §§102–104 and 131. Here b indicates a blank. The two bounds on the blank contribution from §§103 and 127 hold simultaneously. Write J for the smaller of t²/4 and t. Summing over all omitted pairs gives

> Σ [(9 − i)C(i) + da(i)] ≤ 14e + 1860 + J + H.

The constant is 15(160 − 4 · 9). As before H ≤ W²/4, with W = s + t − 34. The estimate on the left can now use the minimum degree in Q.

---

# At least 39 incidences

## An inequality independent of the edge count

### 166   Cancelling all residual degrees

Each degree d in Q is at least five. Indeed its deletion with its neighbors leaves at most 28 vertices by §147. For 5 ≤ d ≤ 8 and d + i ≤ 9 check

> (9 − i)C(i) + d(a(i) − 7) ≥ 70 + 9b − 14i.

For i from zero to four the minima on the left are 79, 56, 42, 28 and 20. Subtract 14e from both sides of §165 and use 34 · 70 − 1860 = 520. This gives

> 4(520 + 9t) ≤ 56s + min(t²,4t) + (s + t − 34)².

If s ≤ 38, the inequality s + 2t + p ≥ 68 and the bound p ≤ 24 force t ≥ 3. We have t ≤ 8. For each such t the right side is largest at s = 38, since the rows give s ≥ 36. Even then it falls short by at least two, with the smallest gap at t = 3. Thus every passing long layer has s ≥ 39.

### 167   A second bound at equality

For s = 39 let r be 7, 9 or 10 according as s + 2t + p is 68, 69 or larger. Each vertex contributes at least two to that sum. Thus the largest label size is at most two or three in the first two cases. As in §104 use h = 9 − i − b − d and u indicating a singleton. Direct substitution gives

> (9 − i)C(i) + da(i) + rh ≥ 129 − 19i + 6b + 2u.

With L = 306 − 2e − s − t this requires

> 2526 + 6t + 2p ≤ 14e + 19s + rL + J + H.

---

# Complementary triples

## Three candidate counts at the upper endpoint

### 168   Five blanks and all private groups full

At 131 edges consider (5,24,39). By §44 no double occurs. The five remaining labels have fifteen marks between them, so all are triples. Adjacent triples must be complements. A triple occurs at most twice, since all its copies and a full private group at one of its marks form an independent set using just three marks, of size at most six.

Consequently each triple has at most two neighbors among the triples. Each such edge has weight four, so H ≤ 20. But §167 with L = 0 requires H ≥ 24. This removes one more triple at 131 edges.

### 169   The tests still needed

At 131 edges §166 removes eight triples from §133, including the case of §159. Section 168 removes one more. There are 33 left, distributed as 1, 3, 6, 9, 9 and 5 for t from zero to five. At 132 edges §166 leaves just

> (2,24,40), (3,23,39), (3,24,39).

The short and long tests at 126–130 edges and both endpoint tests remain open. These counts are necessary conditions only. The written proof from 63 in §§118–125 uses none of these tests. For the order-free proof see §179. General Erdős #151 remains open.

---

# Lowering the two thresholds

## Use the three smaller cutoffs together

### 170   Two centers at 33 and 40

Use the cutoffs 23, 29 and 36 for seven, eight and nine from §§147 and 149. In §118 lower both orders and both pairs of cutoffs by one. A failure at order N ≥ 33 for nine or N ≥ 40 for ten still has a good coloring. Indeed, if uncolorable, the pair in §§5–6 leaves at least N + 7 − 2k vertices with k = 8 or 9. These lower bounds are 24 and 29. In a colorable remainder use the cutoff for seven or eight. Otherwise a core supplies a free neighborhood of size at least eight. Restore the pair.

Both augmented degrees are still at least four. At a nonedge of an augmented color the degree sum is still at least 9 + c or 10 + c. The switch in §119 and prescription in §120 apply unchanged. For two nonadjacent active centers, §118 now gives N ≤ 32 or N ≤ 38, impossible.

### 171   From order 62

Sections 107–108 with r = 41 give the single-active transfers at 34 and 41. Hence three active vertices suffice at 40. In a failure they form a clique. At a vertex of an active triangle the lone degree is at least four by prescription and the residual degree is between five and six as in §121. Keep one core neighbor, find nine on at least 34 and restore the vertex.

The pair leaves 47 or more. In §122 the two branches now leave at least 41 with one active or 40 with two nonadjacent active vertices. In §123 the two stages leave at least 39, then at least 34 or 33 respectively. The star leaves 40 or more. With at most two active vertices §125 raises this to at least 41. This proves the claim from 62.

---

# A triangle away from a center

## Finding two vertices with few lone edges

### 172   When a single prescription fails

Suppose there is no free h-set in R of order N. Call a vertex high if it has at least eight live neighbors in R. Its lone degree is at most h − 9 since every residual degree is at most h − 1. Let r be a cutoff for an independent (h − 1)-set in a triangle-free graph.

Take a high vertex x. If the high vertices outside its closed neighborhood form a triangle-free set P, apply §120 with center x, this P and Q equal to its neighborhood. The augmented red degree at x is at most h − 9. Deleting x and its red neighbors leaves fewer than r vertices. Hence N ≤ r + h − 9.

### 173   Keeping a second high vertex

Otherwise there is a triangle abc of high vertices outside the closed neighborhood of x. In the set L of live neighbors of a, both b and c occur. The link on L is triangle-free. Since bc is an edge, their neighborhoods in L are disjoint. One endpoint y has degree at most half of |L| and therefore at least three nonneighbors other than itself in L. Two of those are nonadjacent.

Anchor at a. Keep y and this independent pair, together with all nonneighbors of a other than a. This is legal since the three retained spokes are live. The remaining set S has size at least N − h + 3. It contains x and y, distinct and nonadjacent. Each has lone degree at most h − 9 in S, even if some witnesses for live edges were deleted. The set S has no free (h − 1)-set, since a could be added.

---

# Three successive applications

## The live degree falls to seven

### 174   The smaller residual

In each row assume N is at least the stated order. Use §172 with r as listed. By §173 at least m vertices remain. Let t be the cutoff for h − 3. The cutoffs follow from §§22–24, 147, 149 and 155.

| Order | h | r and t | m |
| 30 | 9 | 29 and 18 | 24 |
| 38 | 10 | 36 and 23 | 30 |
| 46 | 11 | 43 and 29 | 38 |

Suppose there is a high vertex. Each row has N > r + h − 9, so §173 applies. In the first row failure of a free eight in S bounds every degree there by seven. In each subsequent row the preceding result bounds every live degree in S by seven.

Now use §120 with x and y as centers and their neighborhoods as the two sets. Their augmented red degrees are at most h − 9 each. Applying §118 for the smaller target gives

> m ≤ |S| ≤ t + 1 + 2(h − 9).

The upper bounds are 19, 26 and 34, all too small. This proves the live degree bound in R successively in all three rows. No initial coloring of R was required.

### 175   The transfers at 39 and 46

For ten on at least 39, or eleven on at least 46, suppose two nonadjacent active vertices are present. In a failure §174 permits both as blue centers. Their augmented red degrees are at most four each. Thus N ≤ 29 + 1 + 8 or N ≤ 36 + 1 + 8, respectively. Both are impossible. The pair cut at order 61 now gives eleven on at least 46, then thirteen by gluing.

---

# A star with 39 vertices left

## When every safe exchange makes a triangle

### 176   Exclusive candidates

Use b, a, c and z from §§124–125. If no legal residual for these anchors gives ten, the active vertices in each such residual of order at least 39 form a clique by §175. There are at most three. In the original residual delete all active vertices except z, then install any safe pair W of §124. The size changes by three minus the original active count, so z and W must form a triangle.

Each leaf must have an exclusive candidate, a pool member missing the opposite leaf. Otherwise §124 gives a safe nonadjacent pair. Pick exclusive x at a and y at c. The pair is safe. A second exclusive v at a would give triangles zxy and zvy. Thus x and v miss each other by K₄-freedom, making a safe nonadjacent pair at a that misses c. This is impossible, and likewise at c.

### 177   Common candidates

A member u of both pools must see x. Otherwise x,u form a safe nonadjacent pair, since both edges from a and the sole edge from c are core edges. Two common members would both see x and a. They would be nonadjacent by K₄-freedom and hence a safe nonadjacent pair. Thus at most one vertex belongs to both pools.

The closed neighborhood of b has at most 13 vertices and contains the three anchors. Outside it allow four edges at each leaf that are not in F, counting their other ends. Every remaining vertex seeing either leaf is x, y or a common candidate. Indeed an edge to just one leaf gives an exclusive candidate and two edges give membership in both pools.

---

# Removing the order assumption

## The locked star and the small orders

### 178   Recovering forty vertices

The union of the three closed neighborhoods has size at most 13 + 4 + 4 + 2 + 1 = 24. Keep z, x and y from the legal exchange, then add every vertex outside this union. No added vertex touches an anchor, so legality persists. This gives at least 61 − 24 + 3 = 40 vertices with three active ones. Section 171 gives ten, a contradiction. Restoring the three anchors gives thirteen, completing the proof from 61.

### 179   The 60-vertex obstruction

Use the triangle-free graph of Nagda, Raghavan and Thakurta [7]. RamseyWitness60 records its adjacency matrix in row order, bit 60i + j for entry (i,j) starting at zero. It has 349 edges. Every adjacent pair has disjoint neighborhoods.

To bound independent sets, split on a vertex. Exclude it, or count it and exclude its closed neighborhood. At each leaf cover the remaining vertices with edges and singletons. Each covers at most one member. Starting with budget twelve, decrease by one on inclusion. The tree in RamseyWitness60Tree has 6,350 splits and 6,351 covers within budget. An independent search also found no independent thirteen.

For n ≤ 60 pull this graph back by any injection. It remains triangle-free with independence number at most twelve. Thus H(n) ≥ 13 implies n ≥ 61. The preceding proof from 61 uses only this lower bound on H(n), so it gives the saving of thirteen in the stated K₄-free case as well. The replay in §842 includes the matrix and all 105 tree decisions.

---

# Equality in the weighted bound

## Five blanks at 131 edges

### 180   Keeping the blank edges

Return to the long rows in §§164–169 with t = 5, s = 39 and e = 131. The slack L is zero. Give a vertex with i marks weight w = max(i − 1,0). The total weight is ten. Write H for the sum of products of weights over unordered edges. With D the set of blanks, put

> J* = e(D) − Σ w(y) over edges xy with x in D and y outside D.

In §102 the sum of (i − 1)(j − 1) is exactly H + J*. Hence §167 gives H + J* ≥ 2p − 19. At p = 23 the internal degree sum of D is four by §61, so H ≥ 25.

Define the load of a vertex as the total weight of its neighbors. Choose a positive vertex of largest load b among positive vertices. Its positive neighbors form an independent set of weight b. Their weighted sum of loads is at most b(10 − b). All other vertices contribute at most (10 − b)b by maximality. Thus

> 50 ≤ 2H ≤ 2b(10 − b) ≤ 50.

Now b = 5 and every positive vertex has load five. Any smaller load would lower the weighted sum below fifty.

### 181   A label that cannot have load five

Six nonsingletons carry sixteen incidences, so one has at least three marks. All its positive neighbors have labels in the complementary set K of at most three marks. Write g(a) for the size of private group a. For a in K the nonsingleton labels within K containing a occur at most 3 + |K| − g(a) times. Indeed their vertices and the private group form an independent set using only K, so §35 applies.

Ignore the one mark with g(a) = 3 if present, otherwise any one mark of K. If K is empty the load is zero. At most two marks remain and each has g(a) = 4, allowing at most two occurrences. A neighbor of size i still contributes at least i − 1 occurrences. The load is at most four, a contradiction. The Lean source list at 131 now has 32 triples.

---

# Counting the remaining labels

## An independent finite check at five blanks

### 182   The cost of repeated pairs

Keep the parameters of §180 and let f count full private groups. Let c count edges from D to positive vertices. The sum of neighbor label sizes over D is at least 30 + f by §§35 and 127. Each blank sees every mark, and each full group alone costs six contacts. Subtract this sum from the degree sum over D, at most forty. Each internal edge contributes two and each positive contact costs its weight. Subtract these weights once more to obtain

> 2J* ≤ 10 − f − c.

Suppose the label {a,b} occurs k times. The k vertices are independent and miss both private groups. Those groups together with the blanks missed by all k have independence cap 5 − k, by adding the k vertices and applying §35. In order of caps zero to four the order bounds are 0, 2, 5, 8 and 13. Subtract the applicable bound from 5 + g(a) + g(b), replacing a negative answer by zero. At least this many blanks meet a copy. Sum over distinct pairs for a lower bound on c.

### 183   Enumerating the profiles

Sort the six group sizes from zero to four, totaling p. The 29 − p positive labels have sizes two to four by §166, totaling 39 − p. Sort by decreasing size. In the incidence matrix sort equal-size rows and equal-group columns lexicographically, ones first. The greatest row-major word in each orbit has both properties. Keep row lengths of the six marks between six and eight and impose §181 for every K and a in K.

| p | Profiles | Disjoint pairs suffice in weight | Survive |
| 24 | 671 | 0 | 0 |
| 23 | 5245 | 0 | 0 |
| 22 | 16498 | 0 | 0 |
| 21 | 20292 | 45 | 0 |
| 20 | 11767 | 2482 | 300 |
| 19 | 6613 | 6431 | 4714 |

Start with all pairs of disjoint positive labels. Drop branches below the weight required by §§180 and 182. For a triangle try deleting each edge in turn. Every triangle-free subgraph survives in some branch until rejected by weight. The program five_load.py thus excludes p = 22 and 21 externally, leaving 30 triples at 131 and three at 132. A surviving profile need not occur.

---

# Beyond K₄-free hosts

## A pair in each four-clique

### 184   Which pairs can be used?

Let G be any finite graph. Impose the following condition on each four-clique Q of G. There are two vertices x,y in Q such that every common neighbor outside Q is adjacent to every vertex of Q.

Equivalently, every maximal clique through xy contains Q. Indeed, a missing member of Q could be added to such a clique. Conversely, extend the triangle on x,y and any common neighbor outside Q to a maximal clique. It contains Q and so that common neighbor sees every member of Q.

One sufficient condition is that each Q have an edge belonging to a unique maximal clique. The pair condition also allows more overlap. Take a complete graph on six vertices with just one edge missing. The four vertices off that edge belong to both maximal cliques, as does every pair among the four. Any such pair works for this Q. In every other four-clique an edge incident to an end of the missing edge belongs to a unique maximal clique.

### 185   Preserving the original maximal cliques

Among spanning subgraphs F of G choose one minimal under edge deletion such that every nonsingleton maximal clique of G contains a triangle of F or an edge lone in F. The graph G itself qualifies by §1.

If F contains a four-clique Q, use its pair xy from §184 in G. Erase xy in F. Every original maximal clique containing both ends contains Q and hence still contains the triangle on the three vertices other than x. Inside any other original maximal clique no edge has changed. An edge there that was lone remains lone since deletion cannot create a common neighbor. This contradicts minimality.

Thus F is K₄-free. The complement of any free set in F meets each original nonsingleton maximal clique. We need no assertion that this same set is free in G. For any target k, it suffices to find a free k-set in every K₄-free spanning subgraph of G.

---

# The transversal bound

## A sufficient condition in terms of live edges

### 186   At most four live neighbors

Suppose each four-clique Q has a vertex x with at most four live neighbors in G. Three are already in Q. Every common neighbor of x and a partner in Q is live at x, since the three vertices form a triangle. There is room for at most one such neighbor outside Q. If that vertex misses some member y of Q, take y as the partner. Otherwise any partner works. This proves §184.

Five would fail for this criterion. Add three independent vertices to a four-clique, each seeing all but one of the four, with three different omissions. The original four have live degrees 5, 5, 5 and 6, and each new vertex has live degree three. For every pair in the original four at least one of the three omissions lies outside the pair. The corresponding outsider sees both ends but misses that vertex.

### 187   The conclusion at thirteen

> If H(n) ≥ 13 and G satisfies §184, then τ(G) ≤ n − 13.

Indeed the argument through §179 uses only the lower bound on H(n) and supplies a free thirteen-set in the K₄-free graph F of §185. Take its complement in the unchanged vertex set. The saving here is thirteen even when H(n) is larger.

The program clique_reduction.py checks all 32,768 graphs on seven labeled vertices with a fixed four-clique. Of these 31,316 pass §184 and 29,647 have an edge private to one maximal clique in each four-clique. The program checks the original cliques after each of 76,980 deletions. The argument itself requires no enumeration.

The following sections strengthen the layer and host results separately.

---

# Two low degrees

## Five blanks and 22 private vertices

### 188   A lower bound of 22

Take e = 131, t = 5, p = 22 and s = 39. We give a direct proof of the first new exclusion in §183. Write D for the blanks and Z for the vertices carrying at least two marks. A row with private group of size g needs at least g + 2 contacts from D. For g = 4 use §35. Otherwise each blank sees the row.

Summing counts a neighbor as often as its label size. The six rows therefore cost at least p + 12 = 34. The total degree of D is at most forty. Subtraction leaves at most six for twice the internal edge count less the weights of the positive contacts, so 2J* ≤ 6. By §180 we need H + J* ≥ 25. Thus H ≥ 22.

### 189   A common neighbor bound

For distinct vertices u,v in Z of weights i,j the number of common neighbors in Q is at most 6 − i − j. Indeed their degrees are at most 8 − i and 8 − j. For a nonedge delete both closed neighborhoods. What remains has independence cap six and hence order at most 22 by §149. For an edge the common neighborhood is empty, and the weights are at most three by §166.

There are seven positive vertices of total weight ten. If one has weight three, its positive neighbors can only carry the complementary pair of marks. Each private group has size at least two. Adding the copies of that pair to either group gives at most five vertices by §35. Thus the vertex contributes at most nine to H. The remaining weight seven contributes at most twelve by §103. This is too little.

---

# Three triples and four doubles

## The weighted upper bound is 21

### 190   Zero or one edge on the triples

The remaining weights are 2,2,2,1,1,1,1. Write x,y,z for the numbers of edges on triples, between triples and doubles, and on doubles. Then H = 4x + 2y + z and z ≤ 4. If a triple sees k doubles, then 2k + z ≤ 9. For k ≤ 2 use z ≤ 4. For k = 3 the three are independent so z ≤ 3, and for k = 4 we have z = 0.

If x = 0, any two triples see at most six doubles counting multiplicities by §189. Thus y ≤ 9. At nine some triple sees at least three, so z ≤ 3. This gives H ≤ 21. If x = 1 the adjacent triples see at most four doubles together. Apply the inequality for the remaining triple to obtain H ≤ 4 + 8 + 9.

### 191   A path on the triples

If x = 2 the ends of the path already share the middle. Thus at most one double sees both ends. No double sees the middle and an end, so y ≤ 5. To reach 22 we need y = 5 and z = 4. Every double sees a triple, and some double v sees both ends.

Any double adjacent to v must see the middle. The middle and v share both ends and have at most three common neighbors by §189. Hence v sees at most one double. Removing it leaves at most two edges among the other three, a contradiction.

The independent check low_pairs.py considers all 133,501 triangle-free graphs on seven labeled vertices. After the common neighbor tests the maxima of H at x = 0, 1 and 2 are 18, 20 and 21. The proof above needs only the uniform bound 21. The Lean source now leaves 31 triples at 131 edges and three at 132.

---

# Edges between two rows

## Keeping the fifteen inequalities separate

### 192   The exact restoration count

We now test (t,p,s) = (4,24,39) and (5,20,39) at 131 edges by external enumeration. The first case has one unit of slack in §167, the second none. The caps on residual degree are eight on blanks and 9 − i elsewhere. Denote the vertex one below its cap by v if it exists. Write [v in U] as zero if there is no such vertex.

For marks a,b let U be the union of their rows and M(a,b) the number of edges between those rows. Common members have no edges to U. Restoring the other four marks as in §164 leaves n = 38 − |U| vertices. From the 131 + 39 edges before deletion we remove the degrees in U, counting the internal edges twice. Thus

> E = 170 − 9|U| + [v in U] + M(a,b).

For n = 22 through 28 the edge floors are 42, 49, 56, 65, 74, 83 and 93. Smaller orders cannot occur since the rows have size at most eight. Exclude larger orders. Subtract 9n − 160 from the floor to get the gain g. The minimum m(a,b) for M(a,b) is 12 + g − [v in U].

### 193   The total surplus

Write i(x) for label size, d(x) for degree in Q, d for the number of blank edges and h(z) for the number of blank neighbors of z in Z. Each edge xy contributes i(x)i(y) to the sum of the M. Hence the sum R of M − m over the fifteen pairs is

> H + J* + Σ i(x)d(x) − 131 − Σ m(a,b),

where J* = d − Σ w(z)h(z). Reject negative R. Each mark's five incident surpluses sum to a number between zero and R, and the six such numbers sum to 2R.

---

# Matching the private groups

## An integer test for the remaining contacts

### 194   One row at a time

For each mark a let P be its private group, Z(a) the positive vertices of its row, c its contacts from P to the blanks, and b(z) its contacts from P to z. Its incident surplus is

> 8|P| − c + Σ wb + Σ over Z(a) of (degree − h + load) − Σ m(a,j).

Here v, when present, is in Z by the check below. To see the formula, count neighbor label sizes at each row vertex. Each nonblank neighbor contributes one plus its weight. Count each b between zero and |P|, requiring zero on Zₐ and at least one elsewhere if z misses Z(a). Adjacent vertices in Z cannot share a neighbor in P.

For each z, sum b(z) over the six groups to get d(z) − h(z) minus its degree in Z. The six c sum to 8t − 2d − Σh. For each pair add the known contributions between its rows to the lower bounds for edges between the two private groups in §§38, 60 and 66. This cannot exceed m plus either incident surplus. The supplement gives the exact inequalities.

### 195   The searches

With four blanks, enumerate the six larger labels as in §183, identifying equal inventories under mark permutations. In size patterns 432222 and 333222 there are 141 and 174 orbits. The respective maxima of H are 12 and 14. Even J* = 4 leaves R negative if v is blank or private. For v in Z the two searches try one and 1,092 assignments of the graph, v, d and h.

With five blanks the sizes are one triple and eight doubles. Use §189 for each pair in Z and branch on edges as in §183. The 4,746 assignments in five_rows.py and all those in four_full.py fail the private counts. This leaves 28 external candidates at 131 edges and three at 132. Neither exclusion enters the Lean lists.

---

# Restoring a vertex

## Hitting the cliques through one center

### 196   A strong independent set

In the graph induced by the neighbors of x, call an independent set I strong if it meets every maximal clique of the link, including isolated vertices. These cliques correspond to the nonsingleton maximal cliques through x in G, by adding x.

Isolate x. Suppose we have reduced the remaining graph as in §185, preserving an obstruction in each of its nonsingleton maximal cliques. Restore just the edges from x to I. They are lone by independence. No triangle is created, so old lone edges remain lone and there is still no four-clique.

Every original maximal clique through x contains a restored edge. Every original maximal clique avoiding x remains maximal when x is isolated, so it retains its obstruction. This proves the reduction if we can repeat the operation until §184 applies. Equivalently it suffices to find one such center in each induced subgraph failing §184. Choose a smallest induced subgraph with no reduction to see this.

### 197   A test on an ordered pair

For an edge xy let I consist of the neighbors of x that miss y, including y itself. If I is independent then it is strong. A clique of the link missing I could be extended by y.

Suppose each four-clique Q either has a determining pair as in §184 or contains an ordered pair x,y passing this independence test. Both tests persist in induced subgraphs retaining Q. A failure of §184 therefore supplies a center for §196. This proves the saving of thirteen under H(n) ≥ 13 by §187.

We may also dispense with both tests whenever there is a vertex of degree at least thirteen. Its open neighborhood contains no maximal clique since the center could be added. This argument allows triangles in the neighborhood.

---

# A fifth live neighbor

## When the center occurs in just one four-clique

### 198   Three outsiders are necessary

Let Q fail §184. Fix x in Q and put K = Q minus x. Write D for the live neighbors of x outside Q. Each y in K must see some vertex in D. Otherwise xy determines Q.

Suppose the test of §197 fails at x for each y in K. Then y misses both ends of an edge of the link. Both ends are live neighbors of x. Neither is y since the other end misses y. Thus both are outside Q. Including the vertex seen by y gives |D| ≥ 3. This proves the saving if every undetermined four-clique contains a vertex incident to at most five live edges. In particular it handles the example of §186.

### 199   The sixth neighbor

Suppose |D| = 3. Choose one outside neighbor in D for each of the three members of K. For each choice, the other two vertices of D must form the missed edge. A repeated choice makes a second four-clique with x and the two members choosing it. Three distinct choices make D a triangle, again giving another four-clique through x.

Thus a vertex of live degree six belonging only to Q suffices as well. These local conditions can be used on different four-cliques in the same host. The Lean replay in §842 includes this step.

On the 32,768 hosts of §187, clique_links.py uses the old deletion method if possible and otherwise restores a vertex. The 1,452 previously excluded hosts each take one restoration. In every case the result is a spanning graph with no four-clique and with an obstruction in each original nonsingleton maximal clique.

---

# The two exceptional links

## A written extension for degree six

### 200   When every member has small live degree

Assume every vertex on any four-clique has live degree at most six. This condition is hereditary. Repeatedly apply §196 at any vertex on a four-clique whose link has a strong independent set. We describe what is left. This classification is written only. Sections 204–207 give a different proof of the bound with accompanying Lean source.

In the link at a remaining four-clique vertex, put aside isolates. They can always be included. Fix a triangle K and let D be the other vertices, at most three. Each member of K misses an edge in D by §197, hence sees at most one vertex there. Let r count vertices of D seeing K.

For r ≤ 1 take a strong independent set in D containing the one vertex seeing K if present. Such a choice is possible through any prescribed vertex on at most three vertices, by inspection of the graphs with zero, one, two or three edges. Include a member of K missing that vertex if possible, or any member if r = 0. This hits every mixed clique and hits K whenever K is maximal.

### 201   Two or three attachments

At r = 2 name the attachments a,b. Each sees a member of K missing the other two outsiders. The third outsider z therefore sees both a and b. If a sees b, take b and a member of K seeing a. A missed clique containing z extends by b and one avoiding z extends by that chosen member. If a misses b and some member of K sees neither, take that member and both a,b.

Otherwise the three members choose a,b with multiplicities two and one. This is a five-cycle with one vertex replaced by two adjacent twins. At r = 3 the attachments are a matching and D is a triangle. This is the triangular prism. The program finds exactly 18 and six exceptional links respectively among the 4,096 graphs on six vertices with a specified triangle.

---

# The remaining four-cliques

## Shared triangles and the line graph of K₅

### 202   Pairs sharing a triangle

Both exceptional links contain exactly two triangles. Thus every vertex on a remaining four-clique lies in exactly two four-cliques. No five-clique remains. The doubled cycle gives two four-cliques sharing a triangle T. At each member of T the link must have this same type, since the prism triangles are disjoint.

Delete one edge of T for each such pair. It belongs to no maximal triangle. In the link at one end, the other two members of T are adjacent twins, so any common neighbor other than the third member sees that member. The triangle T itself extends. No further four-clique uses this edge. Each affected four-clique retains a triangle.

### 203   Five stars

An unpaired four-clique Q has prism links at each member v. Its other four-clique Q(v) meets Q only at v. Each pair u,v in Q has one common neighbor outside Q by the matching in the prism. This neighbor lies in Q(u) and Q(v). All six such neighbors are distinct since none lies in three four-cliques. They fill the four Q(v) together with the original vertices.

This gives the line graph of K₅. The five four-cliques are its stars and each vertex belongs to two stars. All six live edges at every vertex are used, so no further triangle touches it. Index the stars modulo five. Give their intersection ij the color i + j modulo five. Adjacent vertices differ in color. Keep edges whose colors differ by one in either direction. The retained graph is triangle-free and each original triangle contains a retained edge since a five-cycle has independence number two.

These components are disjoint on live edges from all other triangles. Leave lone edges unchanged. The retained edges here are lone and §202 handles the other four-cliques. Restoring the deleted vertices proves the saving at thirteen. The general problem and all four layer tests remain open.

---

# Restoring several vertices

## A local proof for live degree six

### 204   A set of centers

The conclusion of §203 admits a proof that only examines one undetermined four-clique at a time. We first restore all four vertices. In §§208–211 we reduce the requirement to two small vertices, leaving the degrees of the others unrestricted.

Isolate a nonempty set B, retaining the vertex type. Reduce the graph off B as in §185. Select some original edges touching B, including all original lone edges touching it. Require that each selected edge is lone even in the presence of every original edge off B, and that each original maximal clique of size at least two meeting B contains a selected edge.

Add the selected edges to the reduction. No new triangle arises, so old lone edges remain lone and no four-clique appears. Each original maximal clique avoiding B remains maximal off B and retains its obstruction. This is the same reduction as in §185. We can work in a smallest failing induced subgraph, applying §185 when all four-cliques are determined and otherwise choosing B within an undetermined one.

### 205   The unique common outsider

Fix an undetermined four-clique Q failing every ordered pair test of §197. At x in Q of live degree at most six let D(x) be the live neighbors outside Q. For each y in Q other than x, §§198–199 give one member of D(x) seen by y and an edge on two members missed by y. Thus D(x) has exactly three members. The pair xy has a unique common neighbor outside Q, called its contact. This vertex misses some member of Q, since otherwise xy determines Q.

If two partners of x have distinct contacts, the third outsider sees both contacts by the two missed edges. Neither partner sees this third outsider.

---

# Splitting the four-clique

## The four edges between two pairs

### 206   Choosing four spokes

First assume all four live degrees are at most six. Split Q arbitrarily into two pairs. For each x choose f(x) in D(x) missed by both vertices of the opposite pair and adjacent to the other two members of D(x).

Indeed if the two opposite vertices have distinct contacts at x, take the third outsider of §205. If they have the same contact, it misses the partner of x on its own side. Use that partner to get a second contact and again take the third outsider.

Use B = Q in §204. Besides original lone edges keep the four crossing edges and the four spokes from x to f(x). There is no triangle within the split, and opposite vertices cannot select a common outsider. No triangle can use two outside vertices since x selects only one live outsider. Thus the selected edges are lone.

### 207   No missed maximal clique

Suppose a maximal clique C through x misses all selected edges. Its vertices in Q are on the side of x. If x alone lies in C from Q, all other vertices of C are live outsiders at x. Then f(x) could be added. So C contains the whole near pair x,y.

Write c,d for the opposite pair. The only possible outsider in C is the contact w of xy. Both c and d must miss a vertex of C by maximality. Thus w belongs to C and both miss it.

The contact of cd misses a vertex r of the near pair. But c,d both miss w and f(r), two distinct members of D(r). They must see the same third member. This gives a common outsider of cd adjacent to r, contradicting uniqueness. Hence §204 applies.

---

# Leaving two vertices in place

## Independent choices at adjacent centers

### 208   The smaller set of centers

Now assume only x,y in Q have live degree at most six. Set B = {x,y}. Write w for their contact. At each center we choose an independent set of neighbors off B. Keep the spokes to these sets and all original lone edges at B.

Each set must cover the maximal cliques through its center avoiding the other center, apart from those already covered by lone edges. If the sets are disjoint we may also keep xy. If they intersect we must cover the shared cliques by the spokes. Under either rule no triangle uses a selected edge.

### 209   Choosing a vertex missed by w

Suppose w misses a in Q. At x use the contact u of xa, different from w. Take a and the third member z of D(x) besides w,u. These are independent, and z misses y. We show that the spokes to a,z work for every maximal clique C through x avoiding y.

Suppose C misses both spokes and contains no original lone edge at x. If x is its only member of Q then z could be added as in §207. Otherwise C contains a second member of Q. There is then at most one outsider in C, the contact for these two members.

Both y and a must miss a vertex of C. They see all of C inside Q, so there must be one outsider, missed by both. It can be neither w nor u. It is z, contrary to the missed spoke.

---

# Covering the shared cliques

## The two possibilities for the common neighbor

### 210   When w misses both remaining vertices

Call them a and b. Use §209 at x with a and at y with b. The chosen sets are disjoint. In fact their members in Q differ, and the outsider chosen at x misses y. Keep xy as well. All the conditions of §204 hold.

### 211   When w misses only b

At y use §209 with b. At x let u be the contact of xb. Select w, and also b if w sees u, or u if w misses u. The two vertices selected at x are independent. Every maximal clique through x,y contains b or w, since otherwise it lies in Q without b and could be extended by b. The spokes yb and xw cover these cliques.

Suppose a maximal clique through x avoiding y misses the selected edges. It omits w, so contains a vertex v missed by w. If v is in Q it is b. Then the clique must contain u too, since it omits y and its only possible outsider is the contact of xb. One of b,u was selected.

Otherwise v lies in D(x). Apart from w and u, the only member of D(x) sees w by the missed edge for b. Thus v = u and w misses u. This is precisely when u was selected, a contradiction.

When w misses u, the centers have disjoint choices. Indeed u misses y and the outsider chosen at y misses x. We can keep xy in that case too, as in the Lean source.

These cases exhaust the possibilities by §205. Neither the construction nor the verification uses a degree bound at the two vertices left in place.

---

# Two vertices suffice

## The conclusion and finite checks

### 212   The host condition

Suppose that in every four-clique at least one of the following holds. There is a determining pair, an ordered pair passing §197, or two distinct vertices of live degree at most six. Each option persists under induced restriction retaining the clique. For the last, every edge still in a triangle was already in a triangle. Sections 185, 196 and 204–211 give the reduction, and §179 gives the saving of thirteen under H(n) ≥ 13.

For example, in the line graph of K₅ add a vertex adjacent just to two members of a single star. Their live degrees rise to seven, leaving two at six in that star. Each pair still has a common outsider missing part of the star. Every ordered pair still fails by the missed edge in its original prism link. No new four-clique appears. This distinguishes the conditions even after padding the graph with isolates.

### 213   Independent checks

In four_split.py the pairs of Q are partitioned by their contacts into six single pairs or a triangle and three pairs. Complete each D(x) with private outsiders and try every optional edge among outsiders. On 16,392 graphs all 73,752 choices of split and eligible spokes passed.

In two_centers.py the two triples of outsiders intersect just in w. Both orientations passed on each of 1,088 graphs. All 512 choices permitting the optional edge in §211 also passed with that edge present. The checks inspect every maximal clique touching the centers and test loneness with all edges off the centers present. The Lean proof is included in §842. The four layer tests and the general problem remain open.

---

# Shorter cut certificates

## Two reductions in the finite checks

### 214   Start at the lower endpoint

Return to the six windows of §§138–139. For each cut order q below 18 let l be its edge floor, using 32 at order sixteen. Let u be the first edge count beyond the required interval. Check the entries l + i with 0 ≤ i < max(u − l,0). Every required b occurs at i = b − l. There are thirteen entries on each route. Nine use the tight graphs, three use (15,26) and the last uses (15,27) or (16,32). The isolated-edge test of §139 remains separate.

### 215   Fewer tests at a leaf

In §142 one may retain any list of independent sets of the cut for the final rejection test. For every entry check both its mask and its cardinality against the enumeration. Each retained set gives a necessary inequality. Shortening the list can only enlarge the family still requiring numberings. Even the empty list works if every candidate has a numbering.

In the four final searches with 51 or 52 edges, 63 such entries across 21 inputs suffice. Match the ordered list of surviving tuples to the first fields of the records and check every proposed numbering once. In §150 one may also split by the first row mask. Use consecutive intervals covering all masks, leaving the pool for the later choices unchanged. Equal rows remain possible. Number each interval separately and join the results at the shared endpoints.

The independent replay cut_screens.py uses the independence numbers of induced subgraphs, first testing only pairs of rows and then applying the selected inequalities. In all eight affected files the resulting tuples agree in order with the full test on every subset of rows. This comparison is an external check. The coverage proof requires just the inclusion above.

---

# Eight blanks

## A sharper contact count at 39 incidences

### 216   Count from both ends

Suppose a long layer passes with t = 8. By §166 it suffices to exclude s = 39 to prove s ≥ 40. Give a vertex of label size i weight w = max(i − 1,0). Use H and J* from §180. The eight blanks D span d ≥ 10 edges by §55. Write F for their full degree sum and P for the sum, over blanks, of the label sizes of their neighbors.

Each blank sees every mark, so P ≥ 48, while F ≤ 64. The edges leaving D contribute P − (F − 2d) to the sum of weights charged against d in §180. Hence

> J* = F − P − d ≤ 64 − 48 − 10 = 6.

Keeping the exact products in §§165–166 gives H + J* ≥ 520 + 9t − 14s = 46. Thus H ≥ 40.

### 217   At least nine positive vertices

The positive weights sum to 39 + 8 − 34 = 13. All lie between one and three by the degree bounds in §166, and a positive vertex of weight q has degree at most 8 − q.

There are at most eighteen singleton labels by §55. At eighteen, §56 allows only two doubles among the eight positive labels, so these labels need at least 22 marks besides the eighteen singleton marks. Hence at most seventeen labels are singletons. The positive support U has at least nine vertices.

The remaining argument uses only these weight and degree bounds, triangle freedom and the common neighbor estimate of §189.

---

# Splitting the positive support

## The support is too large

### 218   At most four on each side

Let B be the positive neighbors of a vertex of maximum load in U and let C be the rest of U. Write T(X) for the sum over X of weight times load. Then T(B) + T(C) = 2H ≥ 80. Both terms are bounded by the product of the side weights, by independence of B and maximality of the chosen load respectively.

First take X = B and Y = C, of weights x and y. Every positive neighbor from X lies in Y. Since x + y = 13 and xy ≥ 40, the possible x are 5, 6, 7 and 8. Hence xy − T(X) ≤ 2xy − 80 < x − 1. Some a in X sees all of Y, as otherwise every vertex loses at least its weight. In particular Y is independent.

Put q = w(a). If Y has at least five vertices, each other v in X sees at most 6 − q − w(v) ≤ 5 − q members of Y by §189. Thus v misses weight at least q. The loss is at least q(x − q) ≥ x − 1, a contradiction. So |C| ≤ 4. Since C is now independent we can interchange the sides to get |B| ≤ 4, contrary to §217.

### 219   The smaller long test

For 126 through 130 edges this removes respectively 5, 5, 5, 4 and 0 count triples, leaving 598, 504, 374, 232 and 109 in the external count. The check sparse_eight.py tests all 3,827 bipartite patterns of weight at least 40 on the two sides of §218 with at least nine positive vertices and fixed weight order on each side. None passes §189. The endpoint lists are unchanged. Lean is UNVERIFIED. The four layer tests and the general problem remain open.

---

# Seven blanks

## The cost of a triple

### 220   Retaining the degree term

In the long-row test suppose t = 7 and s = 39. The positive weights of §216 sum to twelve. Give a vertex a charge q of three for a label of size four, one for a label of size three at residual degree six, and zero otherwise. Let b be the sum of q. The left side in §166 exceeds its stated lower bound by at least 2q. Indeed for four marks the difference is six, and for three it is twice the degree minus ten.

Using J ≤ 7 in §165 gives H + 7 ≥ 520 + 63 − 546 + 2b. Hence

> 60 + 4b ≤ 2H ≤ 72.

Thus b ≤ 3. A four-mark label would force H ≥ 36. It has degree at most five and all its positive neighbors are doubles by disjointness. The remaining weight is nine, so H ≤ 15 + 81/4 < 36 by §103.

### 221   The size of the support

Let U consist of the doubles and triples and T of the triples. Write u and r for their sizes. Then u + r = 12. For y in U let d(y) and n(y) count neighbors in U and T. Write M for twice the edge count in U, k for twice that in T, and l for the sum of d over T, also the sum of n over U. Expanding the weights gives

> 2H = M + 2l + k,     l ≤ 5r + b,     2k ≤ r².

The last bound is Mantel's inequality. Every vertex of U has degree at most seven in Q. Repeat §158 with 34 − u in place of 24. For the sum B of internal degrees over the d neighbors, the same cutoff table gives B + 7d ≤ d² + u + 19. Summing cancels the squares against the sum of B. Thus 7M ≤ u(u + 19).

---

# Counting walks from triples

## Two bounds on the same degrees

### 222   The other endpoint

Put S = Σ n² and P = Σ nd over U. These count ordered walks of length two in U from T to T and from T to U respectively. For distinct endpoints §189 bounds their common neighbors by the sum of their residual degrees minus ten. Adjacent endpoints have none.

In S the diagonal costs l. Off the diagonal each pair x,y in T allows at most q(x) + q(y) walks. For P, starting at x in T, the diagonal costs d(x). Each of the u − 1 − d(x) other nonneighbors allows at most 2 + q(x). Hence

> S ≤ l + 2(r − 1)b,     P ≤ (u − 1)(2r + b) − l.

### 223   A short arithmetic check

For integers n,d from zero to seven, n² + 2 ≥ 3n and n² + 6 ≥ 5n. Also 2d + 21n ≤ 2nd + 14 + 7n², by considering n = 0, n = 1 and n ≥ 2. Sum to obtain

> 3l ≤ S + 2u,     5l ≤ S + 6u,     2M + 21l ≤ 2P + 14u + 7S.

For each r from zero to six set u = 12 − r. Try b from zero to three and l from zero to 5r + b. Substitute the upper bounds in §222 for S and P and discard failures of the first two tests. Take the smaller integer upper bound for M from §221 and the last test above. With k at most the integer part of r²/2, the maxima of M + 2l + k − 4b in order are

> 53, 57, 59, 58, 58, 58, 59.

All are below sixty, contradicting §220. By §§166 and 216–218, every passing long layer with at least seven blanks has forty or more incidences.

---

# Reserving one row

## Singleton bounds independent of the incidence sum

### 224   Two degrees of three

In a triangle-free graph on seven vertices of independence number at most three, two vertices of degree three force at least eight edges. If they are nonadjacent, deleting them removes six edges and leaves at least two by §22. Otherwise write xy for their edge. Their neighborhoods cover at most six vertices. Choose w outside both neighborhoods.

The nonneighbors of w other than w have independence number at most two and thus induce maximum degree at most two. Each of x,y therefore has a neighbor in common with w. These neighbors differ by triangle freedom. Deleting x,y,w costs at least five plus two edges and leaves at least one on four vertices.

Now suppose t = 7 and p ≥ 20. By §55 the groups have sizes 3,3,3,3,4,4. Reserve a row with three private vertices. The other groups cost at least 35 contacts in total, so x in §55 is at most 56 − 7 − 35 = 14. Any group of three costing only five misses two blanks of internal degree three by §55, impossible by the preceding argument. Thus the budget requires at least 12 + 7 + 3 · 6 + 2 · 10 = 57. Hence p ≤ 19.

### 225   Two classes of blanks

Suppose t = 8 and p ≥ 17. Reserve a row with fewest private vertices. The other five groups together have at least fifteen. By §55 they cost at least 4 · 15 − 25 = 35. Thus 20 ≤ x ≤ 64 − 8 − 35 = 21 and x is even. Each internal degree is two or three, since the nonneighbors have independence cap two and hence size at most five. So four blanks X have degree two and four Y have degree three.

---

# Counting contacts twice

## Eight blanks permit at most sixteen singletons

### 226   The cost on X

For one group of size g write C for its contacts from all blanks and A for those from X. Each member of Y has at most one neighbor in the group by §35. Thus C − A ≤ 4. We claim

> 17g ≤ 2(C + A) + 28.

For g ≤ 2 use C ≥ 4g − 5. For g = 4 use C ≥ 12. For g = 3 we have C ≥ 7, and C ≥ 8 suffices. At seven contacts some blank y misses the group. Every such blank belongs to Y by §55.

The four blanks nonadjacent to y other than y, together with the group, have independence cap three. The group is an independent triple. As in §35, the four blanks send at least five contacts to it. Thus at most two contacts come from the three blank neighbors of y. A second blank misses the group, so C − A ≤ 2 and A ≥ 5.

Summed over the five groups, C is at most 64 − 20 − 8 = 36. Reserving the same row on X gives a sum of A at most 32 − 8 − 4 = 20. Thus 17 · 15 ≤ 2 · 56 + 5 · 28 = 252, impossible.

### 227   Remaining counts

At 126 through 130 edges the new bounds remove 28, 22, 16, 10 and 4 count triples respectively. The external check sparse_seven.py leaves 570, 482, 358, 222 and 105. These are necessary conditions. The endpoint lists are unchanged. Lean is UNVERIFIED. The four tests and the general problem remain open.

---

# Disjoint neighborhoods

## Two costs of a four-mark label

### 228   Where the missing degrees occur

In the residual Q of §102 write q and z for the numbers of labels of size four and two. Degrees d lie between five and eight and d + i ≤ 9, so a label has size i ≤ 4. Put

> A = s + 3t + 2p − 102 = q − z,     B = max(A,0).

A vertex with four marks has degree five. Two such vertices have no common neighbor by §189. All five neighbors have at most two marks each, by disjointness of adjacent labels. Deleting the closed neighborhood leaves 28 vertices of independence cap seven, hence at least 93 edges. By §22 the sum of the five neighbor degrees is at most e − 93.

For j = 7 or 8 let F(j) sum max(j − d,0) over vertices with i ≤ 2. We can add the contributions of the q neighborhoods without overlap. Thus

> F(j) ≥ q max(93 + 5j − e,0).

At j = 8 each summand is the slack h of §104 plus one for a double. So F(8) ≤ L + z, where L = 306 − 2e − s − t. For e ≤ 132 substitution gives (132 − e)B + A ≤ L.

### 229   Surplus in a deletion

If E edges survive the closed deletion of a vertex, put c = E + d² − 6d − 81. At degrees 5, 6, 7 and 8 the floors 93, 83, 74 and 65 of §§155–163 give c at least 7, 2, 0 and 0 respectively. By §22 the sum of c is 22e − 2754.

For i ≤ 2 charge twice the summand of F(7). A triple costs at least two and a four-mark label at least seven. The triples plus twice the four-mark count total s + 2t + p − 68. Thus

> 2(s + 2t + p − 68) + (3 + 2 max(128 − e,0))B ≤ 22e − 2754.

---

# Six full private groups

## Five blanks leave no room for a repeated triple

### 230   A matching on the positive vertices

In a passing long layer suppose t = 5 and p = 24. By §44 the blanks spend all forty available incidences internally and on the six private groups. No positive vertex sees a blank. The five positive vertices have at least three marks each.

For a triple K take all vertices with label contained in K. This graph has independence number at most six by §35. Every copy of K is isolated in it, since neighbors must have disjoint labels. Deleting two copies would leave independence number at most four, yet the five blanks and the three private groups alone give seventeen vertices. The cutoff is fourteen.

Thus the only possible positive edges are between distinct complementary triples, each occurring at most once. Every positive vertex contributes at most four to the ordered weight, so 2H ≤ 20. In §180 we have J* = 2. At s = 39 the exact products in §166 give H + J* ≥ 19, impossible.

### 231   Forty or more incidences

Use the slope-ten line of §103. With b and u indicating a blank and a singleton and f the summand of F(8), we have

> (10 − i)C(i) + da(i) + 9h ≥ 132 − 19i + 18b + 9u + 5f.

Check i = 0, 1, 3, 4 and 5 ≤ d ≤ min(8,9 − i). Summing with L = 301 − 2e − s gives a lower bound of 2085 + 18e − 10s + 5F(8) for the sum in §103. The exact upper bound in §103 is 14e + 2205 + H + 2. Hence

> H ≥ 4e − 122 − 10s + 5F(8).

Here q = s − 39 and e ≤ 131 by §44. In §228 the first four-mark label costs 133 − e and every further one costs at least two. Thus F(8) ≥ 133 − e + 2(s − 40), giving H ≥ 143 − e ≥ 12. This contradicts §230. Five blanks therefore permit at most 23 singletons in the long test.

---

# A sharper walk count

## Thirty-nine incidences at five or six blanks

### 232   The required weight

Consider (t,p) equal to (5,23), (6,20) or (6,21). By §§56 and 231 these are the only cases to exclude for the bounds p ≤ 22 and p ≤ 19 respectively. Use the charges of §220, totaling b. If P counts contacts from blanks with multiplicity as in §216, then 2J* ≤ 8t − P. At five blanks §188 gives P ≥ p + 12. At six, a group of four costs eight by §35 and every other row costs at least six. Thus P ≥ 2p.

Since H + J* ≥ 520 + 9t − 14 · 39 + 2b, the lower bounds for 2H are 33 + 4b, 48 + 4b and 50 + 4b in order. Every private group has at least two members, by §56 at six blanks. A four-mark vertex has load at most three by §189. Removing it leaves weight seven or eight. Thus 2H is at most 18 + 49/2 or 18 + 64/2 respectively. Both fail since b ≥ 3 in this case.

### 233   Adjacent endpoints save both charges

Use U,T,u,r,n,l,S from §§221–222 for the remaining doubles and triples. Let D be the doubles and write m(X) for twice the edge count in X. Now u = 34 − t − p and u + r = 5 + t. Directly

> 2H = 4l + m(D).

Write q for the charge, zero off T. In §222 the adjacent ordered pairs of triples use none of their allowance. With R = Σ n(y)q(y) this saves 2R. Also 3n + 2q ≤ n² + 2 + 2nq, using q ≤ 1 when n = 0. Summing gives

> 3l + 2b ≤ S + 2u + 2R,     S + 2b + 2R ≤ l + 2rb.

It follows that l ≤ u + (r − 2)b. This retains the gain even at triples with no neighbors in T.

---

# Three exclusions at 39 incidences

## Counting the edges on the doubles

### 234   Two, three or five doubles

At six blanks and p = 20 we have (u,r) = (8,3). Thus l ≤ 8 + b and m(D) ≤ 12 by §103. This gives 2H ≤ 44 + 4b. For p = 21 we have (u,r) = (7,4), l ≤ 7 + 2b and m(D) ≤ 4. Now 2H ≤ 60 by total weight eleven, so b ≤ 2 by §232. Again 2H ≤ 32 + 8b falls short.

At five blanks and p = 23 there are four triples and two doubles. Each triple sees weight at most four by §181. Here l ≤ 6 + 2b and 4l + m(D) ≥ 33 + 4b, so l ≥ 8 + b and b ≥ 2. If the doubles are adjacent no triple sees both. Each triple then sees at most two positive vertices, giving l ≤ 8.

Otherwise m(D) = 0 and l ≥ 9 + b ≥ 11. Put k = m(T). The triple loads sum to l + k ≤ 16, so even k is at most four. For each double, its n neighbors in T are independent. Thus k ≤ 12 − n(n − 1), giving 2n + k ≤ 10 for n = 0 through 4 using also k ≤ 4. Adding the two inequalities gives l ≤ 10, impossible.

### 235   The remaining long-row counts

Starting from §227, apply §§228, 229, 231 and 234 in order. The external check deficit.py removes 130, 6, 7 and 15 further combinations. At 126 through 130 edges the counts are 504, 434, 332, 210 and 99. These are upper bounds. The endpoint lists are unchanged.

---

# Partitioning the extension searches

## Measuring the work before the last row

### 236   The first mask

A search can have no leaves even though it compares many pairs of masks. In §215 split the outermost choice into consecutive intervals of mask values. For each admissible choice count the size of the pool filtered for the next step, recursively, even on the final choice. Use these counts to place interval boundaries. Never restrict a later choice to the interval. In particular a row may repeat if compatible with itself.

The intervals cover all possible first masks. An upper endpoint of zero denotes no upper bound. For an exact budget the short list of independent sets from §215 need only retain every genuine completion. Within each interval first compare the surviving tuples with the indicated records, then check the numberings separately. For an upper budget retain the full test at each leaf.

The independent replay interval_work.py checks 1,864 intervals in 51 searches. Over the eleven graphs of order 19 with 37 edges the largest modeled count falls from 62,402,086 for one search to 663,731 for one interval. All 135 leaves over those graphs fail. These counts measure comparisons. Lean memory use remains UNVERIFIED.

### 237   The smallest edge and incidence counts

Now suppose a long layer passes at e = 126 and s = 39. We show that every label has at most two marks. Write E for the sum of max(i − 2,0) over label sizes i. By counting the labels of size zero and one,

> E = 2t + p − 29,     L = 15 − t,     W = 5 + t.

Here L is the slack of §104 and W is the total positive weight. Since p ≤ 24 and §§216–223 exclude seven and eight blanks, we have 3 ≤ t ≤ 6.

---

# Spending the deletion surplus

## At most one triple

### 238   The exact gain in the restoration bound

Write a for the left side of the vertex inequality of §166 minus its right side. With h as in §104, for labels of sizes zero through four the gains are 7h, 3h, 0, 2(d − 5), 6. Let A be their sum. At degrees five through eight let c be the minimum deletion surplus from §229, equal to 7, 2, 0, 0. Its sum is at most 18.

Check the fourteen possible pairs i,d with 5 ≤ d ≤ 8 and 0 ≤ i ≤ 9 − d. Each gives 2a + 3c ≥ 6h + 10 max(i − 2,0). Summing gives

> A ≥ 3L + 5E − 27 = 7t + 5p − 127.

Let w = 2H count the ordered products of positive weights. Use both blank bounds of §165 and keep A in §166. Thus

> 18t + 2A − 52 − min(2t, t²/2) ≤ w ≤ (5 + t)²/2.

If E ≥ 2 then w ≥ 10t + 4. This exceeds the upper bound at each of the four possible t.

### 239   What one triple would cost

Suppose E = 1. There is a single triple and all other positive vertices are doubles. Let U be their combined support, u = |U| = t + 4. Put q = d − 5 on U and zero elsewhere, and Q = Σq. Let b equal one if the triple has degree six and zero otherwise. Then

> 60 + 3Q + 2b ≤ A + 9u,     7u ≤ 18 + 5Q,

> 4u + 3 ≤ 18 + 2Q + 3b.

Indeed, let j indicate membership in U and let z indicate the degree-six triple. The vertex inequalities are 24 + 3q + 2z ≤ a + 3d + 9j, 7j ≤ c + 5q and 4j + 3 max(i − 2,0) ≤ c + 2q + 3z. Sum using the degree sum 252.

---

# Counting walks on the whole support

## The triple cannot occur

### 240   The extra unit of weight

Write n for a vertex degree inside U, M for their sum and l for the internal degree of the triple. Apply §233 to walks with both ends anywhere in U. A pair of distinct endpoints x,y allows at most q(x) + q(y) common neighbors by §189, and adjacent endpoints allow none. The diagonal contributes M. Thus

> Σ n² + 2Q + 2 Σ nq ≤ M + 2uQ.

For 5 ≤ d ≤ 7 and 0 ≤ n ≤ d we have 9n + 7q ≤ n² + 2nq + 20. At the triple, d ≤ 6 allows us to add 7n on the left and 35 on the right. Summing gives 8M + 9Q + 7l ≤ 20u + 2uQ + 35. Since w = M + 2l and l ≤ 6,

> 8w + 9Q ≤ 20u + 2uQ + 89.

### 241   Four remaining pairs

For each t from three to six try b equal to zero or one and Q from zero through 2u, retaining the last two bounds of §239. Use the smallest allowed A, the larger of 23 − 3t and 60 + 3Q + 2b − 9u. Round the lower bound for w in §238 up and both upper bounds down. The minimum shortfalls are respectively 2, 2, 1 and 3. This contradicts E = 1.

Thus 2t + p = 29. Of the thirteen pairs at 126 edges and 39 incidences in §235, only (3,23), (4,21), (5,19) and (6,17) remain. The external check floor39.py gives 495, 434, 332, 210 and 99 combinations at 126 through 130 edges. The endpoint lists are unchanged. We next improve the count away from the minimum and return to short rows.
---

# A sharp bound at order 22

## Choosing the cut before testing extensions

### 242   Smaller searches at orders 20 and 21

Three more branches of §§151–152 first used the following intervals from §236. The 44-edge branch from order 15 has seven searches in 18 parts. The 51-edge branch from order 15 has seven searches in 48 parts. The 52-edge branch from order 16 has five searches in 27 parts. They retain respectively 180, 72 and 333 numberings. The largest comparison counts per search were 392,723, 1,668,627 and 750,434. The largest counts per part are 199,697, 199,988 and 199,901.

This partition gave 1,957 intervals in 70 searches. Section 256 refines it again. The counts bound only the modeled comparisons. The three affected Lean modules still need a fresh memory check.

### 243   Two lines for cap six

The example in §95 is the only graph up to isomorphism at the minimum of 60 edges. To see this let d be the deleted degree and c the number of edges left. Use §94 at order 22. Degrees lie between four and six. With the cap-five floor at order 16 raised to 32, every degree satisfies

> 2c + 2d² ≥ 8d + 74.

Indeed the three floors for c are 38, 32 and 25. Since 14 · 116 < 22 · 74 there must be at least 59 edges.

At either 59 or 60 edges, 12 · 120 < 22 · 66. Choose a vertex with 2c + 2d² < 10d + 66. The original table leaves (d,c) equal to (5,31), (5,32), (6,25) or (6,26). The first is impossible by the improved floor at 16. In the third the unique 15-vertex graph has 82 maximal independent sets, all of size five. The signature test of §161 allows only four compatible rows, so it cannot accommodate six neighbors.

---

# Numbering all the extensions

## A pair of low degrees leaves at least 61 edges

### 244   The six surviving numberings

At degree five start with the five graphs of order 16 and size 32. At degree six start with the seven graphs of order 15 and size 26. Prescribe e − d − c edges from the neighbors to the cut. Search the rows as in §92, including repeated rows when allowed. In the table, leaves count tuples after the pair test and before the remaining independence tests.

| Edges | Cut order | Intervals, leaves | Survive |
| 59 | 15 | 47, 16 | 0 |
| 59 | 16 | 18, 0 | 0 |
| 60 | 15 | 41, 80 | 2 |
| 60 | 16 | 17, 4 | 4 |

All six numberings give the graph of §95. The generator tight22.py uses its actual adjacency masks. The separate check replay22.py verifies the permutations, reconstructs every surviving tuple and checks the cut lines and the interval boundaries. The largest modeled count in these 123 intervals is 199,934. This computation and the example prove the minimum and uniqueness claimed in §243.

### 245   When the example cannot occur

All 292 maximal independent sets of the example are six-sets. Each misses a six-set and the maximum number of pairwise disjoint signatures is four. Suppose the graph on 22 vertices remains after a closed neighborhood deletion at cap seven. With at least five neighbors, two enlarged rows miss the same independent six. Those neighbors are nonadjacent and give an independent eight. Thus the cut needs at least 61 edges.

In particular, take two nonadjacent vertices of degree five in Q of order 34 and cap eight. Deleting both closed neighborhoods leaves at least 22 vertices, and at most 22 by §95 at cap six. The neighborhoods are therefore disjoint. The second deletion still has degree five, so the remaining 22 vertices have at least 61 edges.

---

# Rounding the degree deficits

## An extra bound at 126 edges

### 246   Count from the neighbors

Return to the residual Q, with degrees five through eight. Write a,b,c for the numbers of vertices of degrees five, six and seven. At 126 edges the total deficit from eight is 3a + 2b + c = 20. At degree d the sum of the neighbor degrees is at most 126 minus the cut floor. These floors are 93, 83, 74 and 65. The neighbors therefore have total deficit at least 7, 5, 4 and 3 respectively.

Give a vertex of degree d weight r(d) equal to half its deficit rounded up. The neighbors have total weight at least 4, 3, 2 and 2 respectively. Sum these inequalities, counting each weight once for each neighbor. This gives

> 10a + 6b + 7c ≥ 68 + 2a + b,     hence 13a + 9b ≤ 72.

Now 7a + 2b ≤ 18 by §229. The excess E = s + 2t + p − 68 satisfies E ≤ 2a + b. Adding twice the deletion bound to the rounded bound gives 13E ≤ 108, so E ≤ 8. This removes eleven cases at 126 edges from §241 and leaves 1,559 in all.

### 247   Three equality cases

Consider (e,E) equal to (126,8), (127,9) or (128,8). In the first case §246 forces a = 0, b = 8 and c = 4. The eight sixes are triples and each neighbor weight bound is exact.

In the other two cases the total deficit is 2E. A triple costs at least two and a four-mark label costs three. The latter also forces at least 133 − e deficit on its neighbors, all with at most two marks. These charges are disjoint by §228. Hence no four-mark label occurs and again the triples are precisely the sixes. All other vertices have degree eight in these two cases.

---

# Complementary triples

## Two blocks would exhaust the blank degrees

### 248   The sizes of the blocks

Each six sees at least two triples. At 126 edges it needs deficit five among exactly three neighbors of degree below eight. At 127 or 128 it needs four or three, supplied only by sixes. Group triples by complementary pairs of labels. Edges among triples must cross within such a pair. Each side has at least two copies. If one side has two, the opposite side has exactly two by the common-neighbor bound of §189, giving a complete bipartite graph with sides of size two.

If both sides have at least three, this is the only block and one side has at least four. With r copies on one side, its three private groups together have cap 6 − r by adjoining those copies in §35. Thus p ≤ 8 + 5 = 13. Yet there are at most eight blanks and at most four doubles, giving p ≥ 14. We must have two blocks of four. This already excludes nine triples.

### 249   The last six contacts

Each exterior vertex sees at most one triple per block by triangle freedom and §189. Each eight sees a triple by the deletion floor of 65. At 126 edges each seven sees two triples, needing deficit four from two neighbors below eight. Thus every double sees both blocks. For a side K let b(K) count blanks seeing its copies. Its private vertices, doubles contained in K and remaining blanks have cap four by adjoining both copies. Add the two order bounds of 13 for complementary sides. Each double lies in one side, so 2t + p + z − b(K) − b(K complement) ≤ 26, where z counts doubles. Since t + p + z = 26, every blank sees both blocks. There are 32 exterior contacts, giving t + z ≤ 6.

The two partitions into triples intersect in cells of sizes 2,2,1,1. Each double fills a two-element cell. For each mark there, the four copies of the containing sides, its private group and its doubles are independent and see four marks. Thus the latter two groups total at most three. This gives p + 2z ≤ 20, forcing t = 6, p = 20 and z = 0. The six blanks spend at least 6 degrees internally, 12 on triples and 32 on the two full and four three-vertex groups by §§35 and 55. This exceeds 48. The written exclusions remove 23, 4 and 6 cases respectively, leaving 1,526.
---

# Deleting a short-row vertex

## Four centers force sixteen private vertices

### 250   The equality count

Use B, d and c from §42. One of the five vertices in B carries a second mark by the private cap, so c ≥ 6 and d is 38 or 39. Delete any z in B and its neighbors in Q. The four remaining members of B form an independent set of centers dominating the other 29 − deg(z) vertices of the cut. The cut has cap seven. Each center has degree at most seven. Its pocket of vertices meeting only that center has size at most four, by replacing the center by its pocket. Consequently

> 2(29 − deg(z)) ≤ 4 · 7 + 4 · 4 = 44.

Every degree on B is at least seven. At equality the cut H has order 26. Each center has degree seven, each pocket has four vertices, and every other vertex outside the centers meets exactly two centers. Two vertices meeting the same pair would be independent together with a pocket at one endpoint and the two unused centers. Thus all six pairs occur once. Call these six vertices the pair vertices of H.

### 251   Two sevens

If d = 38, two members of B have degree seven. Their neighborhoods are disjoint since each retains degree seven on deleting the other. They also miss B. Outside B and the fourteen neighbors there are fifteen vertices of degree at most eight. Hence the fourteen have degree sum at least 2e − 38 − 120, where e counts edges of Q. By §22 the two cuts together have at most 158 edges.

One cut therefore has at most 79 edges. Section 255 tests exactly the required extension condition on such cuts. The bound on the two cuts uses no assumption on their isomorphism types.

---

# Opposite deletions

## Why one special case at 80 edges suffices

### 252   One seven on each side

Suppose d = 39. Restore the adjacent roots v,w of §59. Let A and B be their respective five other neighbors and C the other 29 vertices. Here Q is induced on B and C. Since c = 6 there is just one edge az from A to B. Every member of B has restored degree nine. Orientation gives 45 = d + c ≤ s ≤ 45, so every member of A also has degree nine. The residual on A and C has the same e edges as Q. Both five-sets dominate C by saturation.

Let U and V be the neighbors in C of z and a respectively. These independent sevens are disjoint. In Q delete z and U to give H on the B side. On the A side delete a and V to give H′. Both have the form of §250. Write Z and Z′ for their pair vertices. For x in C put δ(x) equal to nine minus its restored degree. The total on C is 261 − 2e. A vertex of U misses a, so its degree in Q is 8 − δ(x), less one more if it belongs to Z′. Using also the opposite formula gives

> e(H) + e(H′) = 149 + |U ∩ Z′| + |V ∩ Z| − Σ δ(x),

where the sum is over C outside U and V. Thus the total is at most 161. If both cuts have at least 80 edges, their excesses over 80 plus the two shortfalls from six in the intersections total at most one. On at least one side both numbers vanish. This gives an 80-edge cut with an independent seven containing all six pair vertices.

### 253   Three pockets at a time

Two pockets have joint cap four. Adjoin their pair vertex and the two unused centers. Hall's theorem gives a perfect matching between them, since a deficient subset with the opposite nonneighbors would have size at least five. Three pockets and their three pair vertices have cap six by adjoining the omitted center. The pair vertices are independent. Each can meet only the opposite pocket of the three and must meet it, since otherwise that pocket and the three pair vertices give seven independent vertices.

---

# Joining four triples of pockets

## The external short-row exclusion

### 254   A small budget for each triple

For a triple write x for the number of edges between pockets and y for contacts with its three pair vertices. Deleting their neighbors from the twelve pocket vertices leaves cap three and at most eight vertices. Thus y ≥ 4. Normalize two perfect matchings to the identity. The third is a derangement by triangle freedom, with two possible cycle types. For x + 2y ≤ 26 enumerate all extra pocket edges through x = 18. An independent set of size j among the twelve must meet the neighborhoods of at least j − 3 pair vertices, since all the others can be added. This also suffices for cap six.

The program short_pockets.py finds no negative gap g = x + 2y − 24. Gaps 0,1,2 give 100, 2,664 and 31,332 records before simultaneous renaming. If k counts edges among pair vertices, the four gaps sum to 2(e(H) − 76 − k). The centers supply 28 edges, each pocket edge enters twice and each contact enters once with weight two.

### 255   Two finite checks

Sort the four gaps by permuting the omitted centers. Normalize three matchings at one pocket. Join the triple records on the common bipartite graphs, enumerating larger gaps directly. Include every contact choice and every affordable edge between disjoint pairs consistent with triangle freedom. Test degrees and independence. Through 79 edges the first three gaps have nine possibilities. Eighteen records survive, all at 79 edges. None allows the seven neighbor rows required by §161. Thus §251 is impossible.

For §252 take k = 0 and gap sum eight. Break ties by decreasing x. The first three gaps have fifteen possibilities. A pocket vertex must miss all six pair vertices. None of the 47,431 choices passing this and the degree tests has cap seven on the 22 outsiders. This excludes the short-row test externally.

---

# Two checks for each extension

## Shorter decisions preserve the list of numberings

### 256   Splitting at two different places

The interval method of §242 can leave many numberings with the same first mask. In the three searches by target size and edge count (20,44), (21,51) and (21,52), using inputs of orders 15, 15 and 16 respectively, we now separate two tasks.

First check the ordered lists of surviving tuples against the corresponding parts of the certificate. Split by first mask as before, using 40, 145 and 61 intervals. The largest intervals require 63,987, 63,972 and 63,970 pool comparisons in the model of §236.

Next check the 180, 72 and 333 numberings in the original lists, at most eight at a time. Take any suffix and check its first eight entries. The remaining suffix already has a proof, starting at the last group and working backwards. This works even if adjacent entries have identical first masks. Restricting the resulting statement to any interval proves validity there. The arithmetic measures search work. The memory cost of these decisions awaits a fresh build.

### 257   What a short-row test may assume

In a cut as in §250 the 22 outsiders have at most 28 contacts with the four centers. At most sixteen have a single contact, and every outsider has a contact. Equality follows. If two outsiders meet the same pair, take both, the four private vertices at one endpoint, the two unused centers and the deleted vertex. This gives an independent nine in Q.

The new conditional test supplies the bijection on pairs for each such cut. In particular it makes the matchings of §253 and the lower bound y ≥ 4 of §254 available. Sections 266–267 below handle the opposite deletion. The finite checks in §255 remain external.

---

# Counting by cells

## A second way to finish the complementary blocks

### 258   Add the six row lengths

Here is the argument used in the Lean source for the last step of §249. Suppose we have the two blocks of §248. In either block an exterior vertex can meet at most one copy. Opposite copies are adjacent. Two copies on the same side already have two common neighbors. Hence every double, needing two neighbors among the triples, lies in one side of each partition.

Intersect a side K of one partition with a side J of the other. For a mark in this cell, every label containing it lies in K or J. The entire row is independent and uses at most 6 − r marks, where r is the size of the cell. Thus each of its r rows has length at most 9 − r by §35. Since r is an integer,

> r(9 − r) ≤ 6r + 2.

The four cells together contain six marks. Summing gives s ≤ 44 without classifying the sizes of the cells.

### 259   Count contacts from all vertices

For a side K keep every nontriple with label contained in K and no neighbor among its two copies. The two sets for opposite sides cover the 26 nontriples. A nonempty label contained in K precludes a contact there. A blank cannot touch opposite sides. Each set has cap four by adjoining both copies, hence order at most 13. The cover is disjoint, so each blank meets each block.

Count all contacts to triples, including those from triples. Every vertex contributes at least two except that a singleton need only contribute one. Thus 68 − p ≤ 8 · 6 and p ≥ 20. But 24 + p ≤ s ≤ 44. We have twenty singletons, no doubles and six blanks. A private group of size g costs at least 4g − 8 blank contacts by §§35 and 55. This leaves at most 48 − 6 − 32 = 10 for the triples. They require twelve.

---

# Private groups at eight blanks

## Sixteen singleton labels leave no room for doubles

### 260   Enumerate the blank neighborhoods

In the long test at 126–130 edges suppose t = 8. By §§225–226 we have p ≤ 16. The blanks D span 10, 11 or 12 edges, with internal degrees two or three. Order them by degree. Enumerating the edges in this order, pruning triangles and rejecting independent fours, gives respectively 72, 360 and 2,520 graphs, one orbit each under permutations preserving degrees.

Represent each private vertex by the set of its neighbors in D. For a group of g on one mark, enumerate multisets of g independent masks. For each independent I in D, at most 4 − |I| members may miss I by §35. For g from zero through four the counts in eight_private.py are

| Edges | Graphs | Group counts |
| 10 | 72 | 1, 39, 137, 48, 2 |
| 11 | 360 | 1, 36, 129, 25, 0 |
| 12 | 2,520 | 1, 33, 100, 0, 0 |

### 261   The cost of sixteen

At p = 16 twelve edges are impossible. At eleven we need at least four groups of three. Each uses at least three contacts from the two blanks of degree two. This exhausts their twelve slots without covering all six marks.

At ten let X be the four blanks of degree two. Count contacts from D and from X as (C,A). For sizes two, three and four the minimal pairs are (3,2) or (4,0), then (7,5), then (12,8). Each member of X sees every group of three and sees each group of four twice. Such a repeated contact forces a positive neighbor to cover six marks, as does internal degree three. A group of four would thus require total C ≤ 36 and A ≤ 20. No six sizes summing to sixteen and including four meet both bounds. Five groups of three already cost A ≥ 25. Only 3,3,3,3,2,2 remains.

---

# Contacts of a double

## Which blanks must its neighborhood meet?

### 262   The nine group patterns

The four groups of three need at least twenty contacts from X. Each member of X can send at most five to those groups, since six would miss both small marks. Hence each sends five and needs a positive neighbor. The small groups have A = 0, so C ≥ 4 each. Thus 4 · 7 + 2 · 4 = 36 contacts are necessary, and all the bounds are tight.

Each blank has one positive neighbor and misses two private groups. Indeed, members of X miss both small groups and the others see at most one member of each group by §35. There are nine group patterns with the required costs. A double can only touch blanks missing both its groups.

For two groups and a proposed independent mask of their double, choose independent blanks outside the mask. Add private vertices missing the chosen blanks, requiring every selected pair across groups to share a blank neighbor. This forces independence by triangle freedom. All 93 choices of two patterns and a mask admit such a five. Adding the double violates §35. Without doubles, s ≥ 16 + 3 · 10 = 46, impossible by §246 at 126 edges and by 2e + s + t ≤ 306 above it. Thus p ≤ 15.

### 263   Join six groups at fifteen

Order the six groups by decreasing size, sorting ties by masks. Minimize the first run of equal sizes under the symmetries of D. At each blank reserve a positive contact for every four missed marks, rounding up, and at least one for an internal degree of three or a repeated private contact. A positive label has at most four marks. Reject pairs of groups forcing an independent six by the preceding rule even without a double.

Only ten edges survive. The sizes 3,3,3,2,2,2 give 22,911 records and 3,3,3,3,2,1 give 148. A double must meet the blank part of every forced five for its pair. At a blank with one slot left, a double using it must supply all missing marks.

---

# Bounding the number of doubles

## Fifteen singleton labels require at least 42 incidences

### 264   Counting copies

Take a set S of at most two blanks. Charge doubles touching S to its remaining slots. For each pair of marks let U be the union of the allowed masks avoiding S. If k doubles on this pair avoid S, the two private groups and the blanks outside U have cap 5 − k by adjoining the copies. Thus their total order is at most 17, 13, 8, 5, 2 or 0 for k from zero through five. Add these upper bounds on multiplicity over the pairs. Trying S in increasing size bounds the doubles by six in all but two and 31 records respectively.

In the two records every double meets at least one of three designated blanks, which have seven slots in total. Seven doubles would use one each and repeat a pair. For each such pair, any two masks using one slot each have union smaller than the sum of the two group sizes. This violates the order bound eight for two copies.

In the 31 records every double uses the last mark. Seven would fill that row with its one private vertex. Each member of X has just one slot left and misses both smallest groups, so needs a double on their marks. The four doubles are distinct. A shared one could be replaced in the row by the two blanks, independent by triangle freedom, giving nine. Four doubles and the two members of the penultimate group violate cap five. Thus s ≥ 15 + 3 · 11 − 6 = 42.

### 265   Count after the eight-blank test

Sections 258–259 leave 1,526 combinations in Lean source. Sections 260–264 exclude 21 externally, one already removed at (e,t,p,s) = (126,8,16,44). This leaves 455, 423, 321, 208 and 99 by edge count, or 1,506 in total. These counts do not certify realizability.

---

# Exchanging five vertices

## One argument for both short-row degree sums

### 266   The other graph on the same positions

Let B be the row of w and C its complement in Q. Assume |B| = 5, every label is nonempty and B dominates C. Name the five positions in B by the other five marks. Form Y by keeping the edges on C and making each named position adjacent just to those in C carrying its mark.

The graph Y is triangle-free since adjacent labels are disjoint. In an independent set with j named positions the remaining vertices use at most 5 − j marks. By §35 there are at most 8 − j of them. Thus Y has cap eight. Its five positions dominate C since w is absent there and labels are nonempty.

Some z in B carries a second mark a by the private cap. Its degree in Q is at most seven. The position named a in Y also has degree at most seven, since its original row of at most eight loses z. By §250 both degrees are seven and both cuts have the six pair vertices. The neighborhoods U and V in C are disjoint since neighbors of z cannot carry a.

### 267   The fifteen remaining vertices

Let D be C outside U and V. Write l for the contacts in Q from V to B and r for those in Y from U to B. Let d(x) be degree in Q and b(x) degree into B in Y. For the two cuts H and H′,

> e(H) + e(H′) = l + r + Σ (d(x) + b(x)) ≤ l + r + 135,

summing over D. Indeed the two cuts together count edges inside C once for each endpoint in D, since U and V are independent. Also b(x) is the label size. Each of l,r is at most 13 by §257, with equality exactly when the opposite seven contains all six pair vertices. If both cuts have at least 80 edges then the two excesses and the two shortfalls from 13 sum to at most one. This gives the special cut of §252 without choosing an orientation.

---

# The least cost of three pockets

## A direct proof of the gap inequality in §254

### 268   Four contacts

Call a pocket vertex marked here if the opposite pair vertex meets it. For an independent j-set among the twelve, at least j − 3 different pockets must supply marked members. Otherwise one can extend to seven by adding missed pair vertices. Three perfect matchings give x ≥ 12. Thus x + 2y ≥ 24 when y ≥ 6.

For y = 4 the marked sets U,V,W have sizes 2,1,1 in some order. The eight unmarked vertices T have cap three, hence at least ten edges by §55. Those in T missing U have cap two, since one can add U and both pair vertices opposite V and W. Hence at most five miss U and at least three edges join U to T.

Count also the matching edges from V and W to the pocket of U and from V to the pocket of W. They are distinct and each touches a marked singleton. This gives x ≥ 10 + 3 + 3 = 16.

### 269   Five contacts

Suppose y = 5 and x ≤ 13. The matchings form cycles visiting the three pockets in turn. By triangle freedom we get two sixes or one twelve. A bipartition splits each cycle evenly, giving two independent sixes that each need three marks. With two cycles a single edge between them preserves bipartiteness and a same-parity chord makes a triangle. On the twelve a same-parity chord has distance four, since two gives a triangle and six stays in one pocket.

Number cyclically from 0 with chord 0–4. Pockets are residues modulo three. The odd six needs one mark per pocket. The even fives omitting 0 or 4 each need two, forcing both remaining marks off the endpoints. The independent fives

> {0,2,5,8,10}     and     {2,4,6,8,11}

force marks at 10 and 6 respectively. Now 5 and 11 must both be marked, repeating an odd pocket. Thus x ≥ 14 and the gap is nonnegative in all cases.

---

# Forty incidences at 126 edges

## Walks force a large deficit on the doubles

### 270   Compare the bounds inside the doubles

Assume a passing long row has e = 126 and s = 39. By §241 we have t = 3,4,5,6 and p = 29 − 2t. All positive weights are one. Let U be the u = t + 5 doubles and D the other vertices. On U write d for degree, n for degree within U and q = d − 5. Put S = Σd, M = Σn, Q = S − 5u and k = 7u − S.

Outside U each unit missing from degree eight contributes at least three to the gain A of §238. Thus A ≥ 3(8(34 − u) − 252 + S). Since w = M, the two bounds there give

> M ≥ 16t + 2A − 52,     2M ≥ 36t + 4A − 104 − t².

Use the first inequality of §240 and sum 9n + 7q ≤ n² + 2nq + 20. There is no exceptional triple. This gives

> 8M + 9Q ≤ 20u + 2uQ.

At k = 7 the integer lower and upper bounds on M for increasing t are (28,27), (36,34), (46,42), (56,51). Increasing S by one raises the lower bound by six and the unrounded upper bound by less than two. Thus k ≥ 8.

### 271   No vertex of degree five

The deletion costs 7,2,0,0 at degrees 5,6,7,8 total at most 18 by §229. They pay twice the deficit from seven on U and three more per degree-five vertex anywhere. Hence k is eight or nine and every vertex has degree at least six. In particular k ≤ u. For every vertex x the sum of degrees of its neighbors is at most 9d(x) − 11, by subtracting the deletion floors 83,74,65 from 126.

---

# Counting from outside the doubles

## A second upper bound finishes the four cases

### 272   Count the missing degrees at the other end

Put F = 252 − S and c = S − M. These count degrees on D and edges from D to U respectively. Summing the neighbor bound of §271 over D gives an upper bound of 9F − 11(34 − u). The c neighbors counted in U contribute at least 6c. The other F − c incidences contribute at least eight each less the missing degrees at their ends. Each missing unit occurs at most seven times. Hence

> 6c + 8(F − c) − 7(8(34 − u) − F) ≤ 9F − 11(34 − u).

Equivalently 2M + 45u ≤ 18 + 8S. At k = 8 the integer lower bounds of §270 paired with these upper bounds are (22,21), (30,26), (40,32), (50,37). At k = 9 only t = 4,5,6 are possible, giving (24,22), (34,28), (44,33). Thus s ≥ 40 at 126 edges.

### 273   Remaining tests

The long counts at 126 through 130 edges are now 457, 430, 326, 210 and 99 in source, totaling 1,522. With §§260–264 they total 1,502. These are necessary conditions. The endpoint lists are unchanged.

The short test asks for the two cut exclusions in §255. We next give a proof of the gap inequality that uses only degrees and independent sets, followed by a further restriction on long rows.

---

# Removing two sets of contacts

## A degree proof of the three-pocket gap

### 274   Marked and unmarked vertices

Return to §254. Let D be the twelve pocket vertices and Z the three pair vertices. Write x for the number of edges on D and y for the contacts between Z and D. Each vertex of D meets both other pockets by the joint cap four. Thus x ≥ 12 and it suffices to consider y ≤ 5. Each member of Z meets only the opposite pocket. Its neighbors there are marked. The unmarked set T has cap three by adjoining Z, so 7 ≤ |T| ≤ 8.

Suppose two members of Z together have at most two contacts. Let R be their neighbors in D and U the remaining marked vertices. Put r = |R|, u = |U| and h = |T|. We have r ≤ 2, r + u + h = 12 and r + u ≤ y.

### 275   Three contributions to x

On T there are at least six edges if h = 7 and ten if h = 8. On adjoining the two chosen members of Z, the cap on T and U together is four. The set U is independent, so u ≤ 4. The vertices in T missing U have cap 4 − u. For u = 2,3,4 at most five, two or zero vertices miss U. This gives a lower bound on edges between T and U.

Finally the edges touching R number at least 2r − r(r − 1)/2 by the degree bound. For h = 8 the lower bounds on x at r = 0,1,2 are 18,18,16. For h = 7 we have y = 5 and r = 1 or 2, giving 15 or 14. In each case x + 2y ≥ 24.

---

# Two adjacent leaves

## Five contacts split as two, two and one

### 276   Seven vertices and six edges

Otherwise each two members of Z have at least three contacts together. Since y ≤ 5, the counts must be 2,2,1. Suppose x ≤ 13. The five marked vertices form a set M and h = 7. Write U,V for the two marked pairs. The vertices of T missing U have cap two by adjoining U and the other two members of Z. Thus U sends at least two edges to T, and so does V.

Add twice the number of edges on T, the degree sum of M within D and the number of edges joining T to M. This gives 2x, with lower bounds 12,10,4 on the three terms. All are equalities. In particular U and V each reach exactly two vertices of T and the five missed by either pair have cap two.

### 277   A contradiction in the third pocket

A triangle-free graph of order five with cap two has minimum degree two by deleting a closed neighborhood. In T, cap three gives minimum degree one by the same argument. The degree sum twelve forces at least two leaves. Deleting a leaf and its neighbor leaves five vertices of cap two, hence no other leaf among the five. Thus the two leaves are adjacent.

Both leaves must meet U and V, since neither can lie in a missed five. They must therefore be in the third pocket, which is independent. This proves the gap inequality. The argument gives it in Lean source for every choice of three centers, before the two searches in §255.

---

# Forty incidences and five extra units

## Retaining the contacts of full private groups

### 278   At most one lost edge

For long rows through 41 incidences at most two rows have length eight. The deletion order of §164 works unless both omitted rows have length eight. Then only order 26 can cost an edge, with floor 73 in place of 74. Thus 1861 suffices in §165.

Set e = 126 and s = 40. We claim 2t + p ≤ 32. Otherwise the private bounds for zero through eight blanks give

> (t,p) = (5,23), (6,21) or (7,19).

Let P count all marks seen from the blanks, with multiplicity. A row with j private vertices gives at least t contacts, and at least 2t − 4 for j = 4. In either case this is at least (t − 4)j + 12 − 2t. Sum over rows and keep the allowance 8t − P of §127. With A and w as in §238 this gives

> P ≥ (t − 4)p + 72 − 12t,     w ≥ 10t + P + 2A − 82.

### 279   The gain on the positive support

Let U consist of the vertices with at least two marks. Then u = |U| = t + 1 and the total weight is W = u + 5. Let Q sum d − 5 over U, f count all degree-five vertices and z count four-mark labels. Write v,F,Z for the respective indicators of U, degree five and four marks. With q = v(d − 5), b = max(i − 1,0) and a,c from §238, the fourteen vertex cases give

> v ≤ q + F,     4v + 3F ≤ c + 2q,

> 24 + 3q + 2b + 4Z ≤ a + 3d + 11v + 2F.

---

# Five triples cannot carry the weight

## A second walk count on the triples alone

### 280   Compare the two degree sums

Summing §279 gives u ≤ Q + f and 4u + 3f ≤ 18 + 2Q. Also

> 70 + 3Q + 4z ≤ A + 9u + 2f.

Taking f = 0, f = 1 or f ≥ 2 gives A − 4z at least 29,26,22 for increasing t. Thus w ≥ 61,72,77 respectively, plus 8z. The integer upper bounds from W²/2 are 60,72,84. This excludes t = 5 and forces z = 0. At t = 7 we have A ≤ 25, so 5Q ≤ 53 and Q ≤ 10.

There are now five triples T. Write M and k for the internal degree sums of U and T. Within T the degrees n satisfy Σ n² + 10 + 2k ≤ k + 50 by §240 with q uniformly one, since ambient degrees are at most six. Sum 5n ≤ n² + 6 to get 6k ≤ 70. Hence k ≤ 10 by parity.

Expanding the weights gives w ≤ 2M + 2k, with slack the internal degree sum of the doubles. For u = 7 triangle freedom gives M ≤ 24. For u = 8 the walk bound of §270 gives 8M ≤ 160 + 7Q ≤ 230, so M ≤ 28. Thus w ≤ 68 or 76, both impossible.

### 281   Remaining tests

At this stage the long counts are 454, 430, 326, 210 and 99, totaling 1,519 or 1,499 with §§260–264. We next rule out the five remaining cases of equality in §278.

---

# Four extra units at forty incidences

## Count the marks opposite one vertex

### 282   The next boundary

Keep e = 126 and s = 40. We prove 2t + p ≤ 31. By §280 it suffices to exclude equality at 32. Since p ≤ 24 and t ≤ 8, we have 4 ≤ t ≤ 8. The u = t + 2 vertices U carrying at least two marks have total weight W = t + 6. Use P,A,w from §278, so w ≥ 10t + P + 2A − 82 and P ≥ 6t.

Fix a vertex x. All labels of its neighbors lie in the set K of marks absent from x. For a mark in K take the neighbors in U carrying it, together with its private group. They form an independent set using only K, hence number at most 3 + |K|. Summing over K charges every mark of every positive neighbor once, plus all private vertices on K.

### 283   Delete a four-mark vertex

Suppose x carries four marks. It has degree five. Write Q = Σ over U of d − 5. By §271, 2u − Q ≤ 7. The inequalities of §279 now give 4u + 3f ≤ 18 + 2Q and 72 + 3Q ≤ A + 9u + 2f. Thus 3A ≥ 145 − 9u and A ≥ 49 − 3u.

All h positive neighbors of x have both opposite marks. Let r count private vertices on the four marks of x. By §282, p + 2h ≤ r + 10 and r ≤ 16. Use §278 on those four rows and t contacts on each other row. Erase x and apply weighted triangle freedom to the remaining weight.

> P ≥ (t − 4)r + 48 − 6t,     2w ≤ (t + 3)² + 12h.

For h from zero to five take the least r allowed, skipping values above 16. Using also P ≥ 6t, the minimum gaps between the lower and upper integer bounds on w are 14, 14, 14, 12 and 6 for increasing t. Thus no label has four marks.

---

# Four triples and their neighbors

## Two and three doubles

### 284   The degree and weight bounds

Since W − u = 4 there are exactly four triples T. Let b count those of degree six. Summing the fourteen vertex inequalities of §239, with the charge at every degree-six triple, gives

> 7u ≤ 18 + 5Q,     4u + 12 ≤ 18 + 2Q + 3b,

> 60 + 3Q + 2b ≤ A + 9u.

Here the 12 is three times the excess W − u. Take Q from zero to 2u and b from zero to four. By §278 use the larger of 6t and (t − 4)p + 72 − 12t for P. The resulting lower bounds on w for t = 4 through 8 are 36, 50, 58, 58 and 68.

Write M,k,D for the internal degree sums of U, T and the doubles respectively. Let l be the sum over T of degrees in U. Since the weights on U are one plus the indicator of T,

> w = M + 2l + k = 4l + D,     2D ≤ (u − 4)².

### 285   When every triple attains the cap

At a triple let n and j be its degrees in U and T. By §282, 2n + j ≤ 18 − (p − 12). This is 2(u − 4) + 2. If n exceeded the number u − 4 of doubles then j would be positive, contradicting the bound. For t = 4 this gives l ≤ 8 and w ≤ 34.

For t = 5 we need l = 12, hence n = 3 at every triple. Adjacent triples have complementary labels. Their two bounds in §282 count all 22 private vertices, leaving at most 36 − 22 − 12 = 2 for the sum of their degrees in T. Thus k ≤ 4. As w ≤ 52, §284 gives Q ≤ 8. At Q = 7 or 8, §270 gives M ≤ 21 or 22, so w ≤ 49 or 50 against lower bounds 50 or 52. Smaller Q fails 7u ≤ 18 + 5Q.

---

# Walks and crossing edges

## Six through eight blanks

### 286   Both endpoints among the four triples

For y in U let j count its neighbors in T, I indicate membership in T and v indicate a degree-six triple. The walk count in §233 gives Σ(j² + 2jv) ≤ l + 6b. Use

> 5j + 4v ≤ j² + 2jv + 6,

> 3j + 2Ij + 4v ≤ j² + 2jv + 2 + 4I.

Indeed these coincide on T, and elsewhere one uses j² ≥ 3j − 2 and j² ≥ 5j − 6. Summing gives 2l ≤ 3u + b and l + k ≤ u + 8 + b. In w = M + l + (l + k) bound l first by (3u + b)/2, then by w/4. Hence

> 2w ≤ 2M + 5u + 16 + 3b,     3w ≤ 4M + 4u + 32 + 4b.

### 287   Keep the degree on each crossing edge

Let S = 5u + Q, C = S − M and F = 252 − S. On U write n for internal degree, a = d − n and q = d − 5. Put V = Σ ad. The upper bound 9d − 11 on neighbor degrees holds also at degree five since 126 − 93 = 33. In §272 keep V in place of 6C. Thus

> V + 8(F − C) − 7(8(34 − u) − F) ≤ 9F − 11(34 − u),

or V + 45u ≤ 8C + 6S + 18. For 5 ≤ d ≤ 7 and 0 ≤ n ≤ d check

> 12a + 9n + 14q ≤ 2ad + 26 + n² + 2nq.

The difference is (n − 3)(n − 4) + 2(q − 1)(q − 2). Sum and use §240 to bound Σ(n² + 2nq) by M + 2(u − 1)Q. Eliminating V and C gives 6M ≤ 18 + 8u + uQ.

---

# Comparing the integer bounds

## The last three cases on the boundary

### 288   Rounding the internal degree sum

For each of t = 6, 7, 8 retain the pairs Q,b of §284. Use the smallest allowed A. For M take the largest even integer allowed by §287. If Q + 8 ≤ 2u use also 2M + 45u ≤ 18 + 8S by §§271–272. Compare the lower bound on w with the smaller of the two integer upper bounds in §286.

> t = 6, 7, 8     pairs = 33, 34, 34     least gaps = 4, 1, 1.

For example at t = 7, Q = 11 and b = 3 we need A ≥ 18, hence w ≥ 66. Since 6M ≤ 189 and M is even we have M ≤ 30. The first upper bound gives 2w ≤ 130. This illustrates why the parity matters. All five cases with 2t + p = 32 are excluded.

### 289   Count after the five exclusions

At 126 through 130 edges the long test retains 449, 430, 326, 210 and 99 combinations in source, totaling 1,514. The pair (8,16) at forty incidences overlaps §§260–264. Their further exclusions leave 1,495. We next return to 39 incidences, where a repeated double gives an extra cost at six blanks.

---

# What a repeated double costs

## Six blanks at 39 incidences

### 290   Count the weight seen by blanks

We prove that p ≤ 18. By §234 it remains to exclude p = 19. Use H and J* of §180, and let q be the total charge of §220. Write w = 2H. Sum over the six blanks to get their degree sum F and the sum P of their neighbors’ label sizes. Let R be the sum of the positive weights at the other ends of the same contacts.

Each internal blank edge contributes two to F and nothing to P or R. An edge to a vertex with i marks contributes 1 − i − (i − 1) to F − P − R. Thus 2J* = F − P − R. Now F ≤ 48 and by §232 we have H + J* ≥ 28 + 2q. Hence

> w ≥ 8 + P + R + 4q.

A private group of size four costs eight contacts on its row. Each other row costs at least six. Thus every row costs at least twice its private group size, P ≥ 38 and w ≥ 46 + 4q.

### 291   Two copies on the same two marks

Let g be the total size of their two private groups. As in §182, the two groups together with all blanks missed by both copies have independence number at most three. Indeed one can add both copies to an independent set there and use §35 on the two marks. The order bound is eight. At least 6 + g − 8 blanks therefore meet a copy, so R ≥ g − 2.

The two rows cost at least twelve together and the rest cost at least 2(19 − g). Thus P ≥ 50 − 2g. For g ≤ 6 combine this with R ≥ g − 2. For g ≥ 6 use P ≥ 38. In either case

> P + R ≥ 42,     w ≥ 50 + 4q.

---

# Two triples among nine vertices

## Comparing the two neighborhoods

### 292   The remaining label sizes

The nine positive vertices have weight eleven. If one has four marks, its positive neighbors must each carry both opposite marks. By §283 their number h satisfies 19 + 2h ≤ 16 + 10, so h ≤ 3. Erasing the vertex leaves weight eight. Hence 2w ≤ 8² + 12h ≤ 100, whereas q ≥ 3 requires w ≥ 58.

There are therefore two triples x,y and seven doubles D. Write 5 + i and 5 + j for the degrees of x and y. Then i and j are zero or one and q = i + j. Let A and B be their respective sets of neighbors in D, of sizes a and b. Put c = |A ∩ B|, S = A ∪ B, Z = D outside S and z = |Z|. Let M be twice the number of edges on D. By §§103, 189 and 233,

> M ≤ 24,     c ≤ q,     w = 4(a + b + 2δ) + M,

where δ is one for adjacent triples and zero otherwise. The sets A and B are independent. By §189 a double has at most 2 + i neighbors in A and 2 + j in B, since its degree is at most seven.

### 293   Nonadjacent triples

Suppose δ = 0. The lower bound in §290 requires a + b ≥ 6 + q, so z ≤ 1. We have a + b = 7 + c − z ≤ 7 + q, hence M ≥ 18 and neither independent side contains all seven doubles.

Sum degrees in D first on A and B, allowing overlap, then on Z. To count degrees on A sum the contacts into A from outside it. There are no edges within Z. This gives

> M ≤ (7 − a)(2 + i) + (7 − b)(2 + j) + z(4 + q).

If c is positive, a double in both sets has neighbors only in Z within D. Erasing it gives M ≤ 18 + 2z by the six-vertex bound.

---

# Counting the edges on seven doubles

## How an edge between the triples changes the bound

### 294   Finishing the nonadjacent case

If c = 0, then q + z ≤ 1. At z = 1 the upper bound in §293 is 20 against a requirement of 22. At z = 0 the bound is at most 14 + 6q since each side is nonempty. This falls short of 18 + 4q for q ≤ 1.

If c ≥ 1 then M ≥ 18 + 4(q − c) + 4z. The deletion bound forces z = 0 and c = q. For q = 1 we have a + b = 8 with both sizes at most six. Now §293 gives M ≤ 12 + 5 = 17. For q = 2 it gives M ≤ 3(14 − 9) = 15. Both contradict M ≥ 18.

### 295   Adjacent triples

Now δ = 1. The triple labels partition the six marks. Apply §282 to both vertices. Their private counts total 19, and each triple sees the other with three marks. Hence 2(a + b) + 6 + 19 ≤ 36. The sides are disjoint by triangle freedom. Put n = a + b. Then

> 4 + q ≤ n ≤ 5,     z = 7 − n,     M ≥ 38 + 4q − 4n.

Write E for the edges between the sides, F for edges from Z to S and N for twice the edges within Z. Each vertex of B already shares the neighbor y with x. It therefore sees at most 1 + i members of A. Interchanging sides gives

> M = 2E + 2F + N,     E ≤ min(b(1 + i), a(1 + j)),     2N ≤ z².

If a double label repeats, §291 forces n = 5 and q = 0, with M ≥ 22. Now E ≤ 2 and the two vertices in Z each see at most four in S. If adjacent, they have disjoint neighborhoods there, so F ≤ 5. Either way 2F + N ≤ 16, giving M ≤ 20.

---

# Distinct pairs on the two sides

## Completing the six-blank exclusion

### 296   A double outside both neighborhoods

Assume all seven double labels are distinct. Each label on A is a pair in the triple label of y, and each on B is a pair in the label of x. Take a vertex in Z. If it sees both sides its label must take one mark from each triple. Otherwise some neighbor would have to use two of the three marks while avoiding two of them. Only one pair on each side avoids the chosen mark, giving at most two neighbors in S. If it sees just one side, §292 applies. Thus F ≤ z(2 + q).

For (n,q) equal to (4,0), (5,0) or (5,1), the bounds for E in §295 give 2, 2 and 3 respectively. In the last case E ≥ 4 would require at least four on one side and two on the other. Using N ≤ 4 at z = 3 and N ≤ 2 at z = 2 gives

> M ≤ 20, 14, 20     against     M ≥ 22, 18, 22.

This proves p ≤ 18 at six blanks and 39 incidences.

### 297   Count after excluding nineteen

At 126 edges §272 already requires forty incidences. At each of 127 through 130 edges the new bound removes one combination. This leaves 449, 429, 325, 209 and 98 combinations in source, totaling 1,510 or 1,491 with §§260–264. We now exclude the last two private counts at six blanks and 39 incidences.

---

# The last two private counts

## Six blanks force forty incidences

### 298   Eleven doubles or just one triple

Keep six blanks and suppose s = 39. We have 17 ≤ p ≤ 18 by s + 2t + p ≥ 68 and §296. The positive vertices U have total weight eleven, with a vertex of label size j contributing j − 1. Their number u is 28 − p. Thus at p = 17 all eleven are doubles. At p = 18 there are nine doubles and one triple.

Write D for the doubles, M for twice the edges on U and m for twice the edges on D. If there is a triple x, let a count its neighbors in D and write its degree in Q as 5 + i, where i is zero or one. Otherwise set a = i = 0. Counting ordered products of positive weights gives

> w = M + 2a = m + 4a.

### 299   What the labels must supply

By §290 the mark contacts P from the blanks and their positive load R give w ≥ 8 + P + R + 4i. Every blank sees all six marks, so P ≥ 36 and w ≥ 44.

If a double label repeats, let g count the private vertices on its two marks. By §291, R ≥ g − 2. The two rows cost at least twelve in total and the other rows at least twice their private count. Hence P ≥ 12 + 2(p − g). Average this with P ≥ 36 and add R. This gives

> P + R ≥ p + 22,     w ≥ p + 30 + 4i.

Thus repetition requires w ≥ 47 at p = 17 and w ≥ 48 + 4i at p = 18. First we treat distinct labels using only the lower bound 44.

---

# Walks between disjoint pairs

## A bound for any number of distinct doubles

### 300   Count disjoint labels

Suppose the d double labels are distinct. Let N count ordered pairs of disjoint labels on D. For a mark used f times among them, exactly f² ordered pairs have it in common. Two different labels meet in at most one mark and each meets itself in two. Thus

> N + Σ f² = d² + d,     Σ f = 2d.

The sums run over the six marks. For integer f, (f − 3)(f − 4) ≥ 0. It follows that N ≤ d² − 13d + 72.

### 301   A common neighbor uses the remaining pair

For each z in D let n count its neighbors in D. Their n labels are distinct pairs on the four marks outside the label of z. Take their complements within those four marks. The two families each have size n, so their intersection has size at least 2n − 6. Each member of the intersection gives an ordered walk through z with disjoint endpoint labels, starting at that member and ending at its complement.

Two disjoint pairs determine the only possible label of a common double neighbor. Thus any ordered pair counted in N supports at most one such walk. If adjacent it supports none, by triangle freedom. The m ordered edges themselves use disjoint pairs. Summing the walk bound gives

> m + 2m − 6d ≤ N,     3m + 7d ≤ d² + 72.

With d = 11 this gives w = m ≤ 38. With d = 9 it gives m ≤ 30. The triple sees at most three doubles, since their distinct pairs use the three opposite marks. Hence w ≤ 30 + 12 = 42. Both bounds contradict §299.

---

# Counting outside contacts again

## The actual degree at the end of each edge

### 302   Retain two terms in the neighborhood sum

We can now assume a double label repeats. On U write n(v) for internal degree and b(v) for degree in Q, at most seven. Put H(v) equal to the neighbors of v in U. With n = n(v), let r be the cutoff of §158 for independence cap 8 − n. Fewer than r vertices outside U miss all of H(v), since H(v) is independent. Thus

> 35 − u ≤ r + Σ over y in H(v) of (b(y) − n(y)).

For n from zero to seven the values of 54 + n² − 14n − r are 17, 11, 6, 3, 0, 0, 0 and 2. Each is at least 3 max(4 − n,0). Substitute the resulting upper bound on r and write b(y) as seven minus its deficit. On summing over v, the terms n(v)² cancel against the sums of n(y). This gives

> 7M + Σ n(v)(7 − b(v)) + 3 Σ max(4 − n(v),0) ≤ u(u + 19).

At p = 17 we have u = 11. Now 7M ≤ 330 and M is even, so w = M ≤ 46, one short of §299.

### 303   At the neighbors of the triple

At p = 18 keep the term a(2 − i) at x in the first sum. Its a neighbors form an independent set. Each other double has at most 2 + i common neighbors with x. Indeed, repeat the deletion in §189 with the actual degrees. At a nonedge the two closed neighborhoods cover at least 34 − 22 = 12 vertices. Their sizes sum to at most (6 + i) + 8, leaving at most 2 + i in common. An edge has no common neighbor. Thus the sum of the internal degrees over the a neighbors is at most a + (9 − a)(2 + i). Writing B for the second sum before its factor of three, we have

> B ≥ 3a − (9 − a)(2 + i),     7M + a(2 − i) + 3B ≤ 290.

---

# Forty incidences from six blanks

## Completing the comparison

### 304   The two degrees of the triple

Substitute M ≥ 48 + 4i − 2a and the larger of zero and the lower bound on B from §303. For a from zero through 5 + i the left side exceeds 290 by at least the following amounts, in order.

> i = 0      46, 34, 22, 10, 4, 7

> i = 1      74, 61, 48, 35, 22, 18, 23

The closest case has a = 4 and i = 0. Here M ≥ 40, the triple costs eight and B ≥ 2, giving 280 + 8 + 6 = 294. This finishes the repeated case. Together with §§166 and 216–223 we have proved that every passing long layer with at least six blanks needs at least forty incidences.

### 305   Remaining tests

At each of 127 through 130 edges this removes (t,p,s) = (6,17,39) and (6,18,39). Section 272 already covers 126 edges. The long test retains 449, 427, 323, 207 and 96 combinations in source, totaling 1,502. The external exclusions of §§260–264 leave 1,483. These conditions are necessary only. The lists at 131 and 132 edges still have 31 and three combinations, or 28 and three with external exclusions.

---

# Disjoint neighborhoods of degree five

## Locating the missing degrees

### 306   Unmatched vertices

Return to the 34 vertices of Q. Call 8 − d the deficit of a vertex of degree d. Suppose e ≤ 129. Let f count all vertices of degree five and let z be twice the number of edges among them.

Their open neighborhoods are disjoint. For an adjacent pair this follows from triangle freedom. For a nonadjacent pair §189 shows that the two closed neighborhoods cover at least twelve vertices. Each has size six. In particular the vertices of degree five induce a matching and isolated vertices, so z ≤ f.

By §228 each open neighborhood contains total deficit at least 40 − (e − 93). Each unmatched center contributes three more outside their union. Thus

> f(133 − e) + 3(f − z) ≤ 272 − 2e.

For f ≥ 4 the first term alone is too large. For f = 3 we have z ≤ 2 and the excess is at least 130 − e. Hence f ≤ 2.

### 307   Deficit outside the positive support

Let U consist of the u = 34 − t − p vertices with at least two marks. Write G for the sum of the gains of §238 and q for the total charge of §220. On U the gain equals twice the charge. Elsewhere it is at least three times the deficit. The deficit on U is at most 2u + f. We obtain

> G ≥ 2q + 3 max(272 − 2e − 2u − 2,0).

---

# Counting the neighbors of blanks

## Four or five blanks at 39 incidences

### 308   One neighbor of degree below eight

Assume e ≤ 128 and s = 39. At degrees 5, 6, 7 and 8 the deletion floors of §229 give neighbor deficits totaling at least 5, 3, 2 and 1 respectively. Indeed subtract e from eight times the degree plus the floor. Choose one such deficient neighbor for each blank.

Use F, P and R of §290 for the t blanks. Each chosen neighbor in U contributes at least one to R per choice. Any other chosen vertex contributes at least three to G and can serve at most three blanks, since its blank neighbors are independent. Thus R + G ≥ t + 2q.

Write x for twice the number of edges on the blanks. We have F + R = P + x. In §§165–166 retain G and use 2J* = x − 2R from §180. With w the ordered weight and F ≤ 8t, this gives

> w + x ≥ 18t − 52 + 2(R + G),     w ≥ 10t − 52 + P + R + 2G.

### 309   Three marks beyond two per positive vertex

Take (t,p) = (4,24) or (5,22). Then u is six or seven and the weight on U totals u + 3. A four-mark vertex has at most one or two positive neighbors respectively by §283. Erasing it gives 2w ≤ u² plus twelve per such neighbor, so w ≤ 24 or 36.

Otherwise there are three triples. By §233 their internal degrees in U sum to at most u + q. The doubles contribute at most four or eight ordered edges among themselves. In either case w ≤ 8t − 4 + 4q.

---

# Five blanks and ten doubles

## Forcing equality in the contact count

### 310   The edges on five blanks

At (4,24) with e ≤ 127 we have P ≥ 24 and G ≥ 12 + 2q. Thus §308 gives w ≥ 36 + 4q, contradicting §309. At (5,22) with e ≤ 128 we have P ≥ 34 by §188. Now w ≥ 32 + (R + G) + G ≥ 37 + 4q, again too large.

Keep t = 5. Since p ≥ 19, some private group has size four. Each independent set of blanks must see at least its own size in distinct members of this group. Otherwise adjoin all missed members to contradict §35.

Hence x ≤ 10. Indeed, if all blank degrees among blanks are at most two this is immediate. Otherwise one blank sees three others, the maximum by independence. Its three neighbors and the complementary pair are both independent. Their contacts in the group overlap, so triangle freedom forbids at least one of the six possible crossing edges.

### 311   The degree sum on ten doubles

Suppose p = 19. All ten vertices of U are doubles, so w = M in §302. By §308,

> 38 + 2(R + G) ≤ M + x,     R + G ≥ 5.

Thus M ≥ 38. Let S sum the ambient degrees d on U. For internal degree n and 5 ≤ d ≤ 7,

> 32 ≤ 4d + n(7 − d) + 3 max(4 − n,0) + n.

Sum and apply §302 to get 6M + 320 ≤ 290 + 4S. Outside U the deficit is 192 − 2e + S, so G ≥ 3(192 − 2e + S).

---

# The price of a repeated pair

## Two contacts reach two different blanks

### 312   How the contacts split

Section 311 gives 9M − 339 ≤ 2G ≤ M − 28. Thus M = 38, forcing x = 10, R + G = 5 and S ≥ 65. The outside deficit now forces e = 128, S = 65 and G ≥ 3. Hence R ≤ 2 and P = F + R − x ≤ 32.

Distinct double labels give 3M ≤ 102 by §301. Take two copies of the same pair. Let g count private vertices on those two marks and c count contacts from the two copies to blanks. As in §291 we have g − 3 ≤ c ≤ R ≤ 2. Each row costs at least five contacts, and at least its private count plus two by §188. Thus

> 32 ≥ P ≥ 10 + (19 − g) + 8 = 37 − g.

Hence g = 5, c = R = 2 and each of the two rows costs exactly five.

### 313   The missed blanks

Let B be the blanks touched by either copy. All other blanks have no positive neighbors since the copies use all of R. Each missed blank sees a deficient neighbor by §308. That neighbor contributes at least three to G. Two different such neighbors would cost at least six, so the missed blanks share a neighbor and are independent.

There are at most three missed blanks. Thus B has two members. If they were adjacent the independent triple outside B could send at most three edges to B, leaving at most four edges on the blanks. This contradicts x = 10. Hence B is independent too.

---

# Five fewer long-row combinations

## The remaining cases at 39 incidences

### 314   An extra contact on one row

The larger of the two private groups in §312 has size at least three. Some blank in B must meet that group, since otherwise their union would be independent of size at least five in the one-mark graph of §35. That blank also meets a copy of the double on the same row. Each other blank must see the row at least once. This requires six contacts, contradicting §312.

At 39 incidences and 127 or 128 edges, five blanks therefore require exactly twenty or twenty-one private vertices. At 127 edges four blanks require at most twenty-three.

### 315   Remaining tests

At 126 edges §272 excludes 39 incidences. At each of 127 through 130 edges the remaining pairs at 39 incidences have three blanks and 23–24 private vertices, four blanks and 21–24, or five blanks and 19–22, subject to §314.

This removes three combinations at 127 edges and two at 128. Across all incidence counts the long test retains 449, 424, 321, 207 and 96 combinations in source, totaling 1,497. The external exclusions of §§260–264 leave 1,478. These are necessary conditions only. The endpoint lists still have 31 and three combinations, or 28 and three with external exclusions.

---

# Two partitions of the six marks

## Counting a label wherever it fits

### 316   A choice for each double

Return to the residual Q with e edges, t blanks, p private vertices and s incidences. Put E = s + 2t + p − 68. By §229 this counts triples plus twice the number of four-mark labels. We treat (e,E) = (127,8) and (126,7). Neither case permits four marks, as shown below.

Group the triples T into blocks by the partition of the marks into a label and its complement. Edges in T cross between opposite sides of the same block. A double adjacent to a triple lies on the opposite side of that partition.

### 317   Two row bounds

Among vertices with labels contained in sides of one fixed partition, every row uses at most three marks. Section 35 gives at most six vertices per row and 36 incidences in all.

Now let each vertex choose either of two partitions. A mark belongs to one side of each. If these sides intersect in a cell of size a, its row uses at most 6 − a marks and has length at most 9 − a. Summing a(9 − a) ≤ 6a + 2 over the four cells gives s ≤ 44. This extends §258 to doubles that fit only one partition.

---

# Blank contacts with triples

## What four populated sides require

### 318   The cost of a side

Write r for the number of triples and c for the number of edges from blanks to triples. On a side K with k copies of its label, count the nontriples whose labels lie in K. Those missed by all copies have independence cap 6 − k by adjoining the copies in §35. For k from one through four this gives order at most 17, 13, 8 and 5 respectively, each at most 21 − 4k. Only a blank can meet a copy, since adjacent labels are disjoint.

Suppose two blocks cover T, all four sides have one to four copies each and every double lies on some side. A blank counts four times, a private vertex twice and a double at least once. Adding the bounds gives

> 34 − r + 3t + p ≤ 84 − 4r + c.

For one block of size b with the same copy bounds, counting just blanks and private vertices gives 2t + p + 4b ≤ 42 + c.

### 319   What the blanks can spend

Let x be the degree sum within the blanks. A group of g private vertices costs C contacts as in §55. We have x + c + Σ C ≤ 8t. We need the case 2t + p ≥ 32.

---

# The private groups

## At most ten contacts remain

### 320   Six bounds for the cost

At five through eight blanks the respective lower bounds for x are 4, 6, 12, 20. For five blanks use C ≥ 3g − 6 by §§35 and 55. At six use C ≥ 4g − 8, improved to C ≥ 3g − 4 when x = 6 by §§62 and 65. In that case the blanks form a matching. Five of them cannot miss a group of two, since they would have independence cap two.

At seven use C ≥ 5g − 10. For x below 16 use C ≥ 4g − 6. Indeed a group of three costing only five forces x ≥ 16 by §224, and a group of two misses at most five blanks. At eight use C ≥ 4g − 5 by §226.

### 321   Sum over the six marks

For C ≥ ag − b the remaining budget is c ≤ 8t − x − ap + 6b. Substituting p ≥ 32 − 2t gives c ≤ 6, 8, 10, 10 respectively. At seven blanks the stronger line for x below 16 gives c ≤ 8. Hence

> c ≥ t + 3 forces t = 7, p = 18 and x = 16.

---

# Eight triples at 127 edges

## Two spare degrees force a neighbor

### 322   No isolated edge

At e = 127 and E = 8 the total degree deficit from eight is 18. Each triple costs at least two. Each four-mark label costs three and requires at least six more on its neighbors by §228. These charges are disjoint, so there are eight triples and no four-mark labels.

Reserve two units at each triple. Only two units remain anywhere. At degree d with i marks, the neighbors have total deficit at least 10 − d ≥ 1 + i by §§228–229. Every double and triple therefore sees a triple. For adjacent triples the two neighborhoods are disjoint. They need at least eight units together. At least six are reserved, so the two endpoints have total degree at least three within T.

### 323   Four sides are too costly

Each block therefore has both sides populated and size at least three. One partition would give s ≤ 36 by §317, whereas s ≥ 39. Thus there are two blocks of size at most five each. No side has more than four copies.

Now s ≤ 44, so 2t + p ≥ 32. Since t + p ≤ 26 we have t ≥ 6. Section 318 requires c ≥ 3t + p − 26 ≥ t + 6, contradicting §321.

---

# Seven triples at 126 edges

## Six edges inside T

### 324   No degree five

Now e = 126 and E = 7. Let f count vertices of degree five and q count four-mark labels. By §229 the deletion costs at degrees five through eight are at least 7, 2, 0, 0 and total 18. Thus

> 2E + 5f + F(7) ≤ 18 + 2q.

With at most two marks a five costs 5 + 2 and a six costs one. A triple costs two plus five if it has degree five. A four-mark label costs 4 + 5 less two. By §228 we have F(7) ≥ 2q. Thus f = q = 0. The seven triples have degree six.

### 325   Seven or eight sixes

Section 246 allows at most eight sixes. At eight, equality forces each six and seven to see exactly three and two vertices below degree eight respectively, including at least two sixes. The four sevens take at least eight of the 24 contacts from sixes to low vertices. Thus each six sees exactly two sixes. Removing the one outside T leaves six edges. Every double still sees T.

With seven sixes, let M,N be the internal degree sums on T and on the six sevens, and k the edges between. Section 246 gives 2M + k ≥ 35. The 21 eights require 63 units of deficit, so 2(42 − M − k) + 42 − k − N ≥ 63. Thus 4M ≥ 42 + N and M ≥ 12 by parity.

---

# A double missing all triples

## The exceptional labels fit in four places

### 326   How many blocks can occur

For a set of a triples, 1 ≤ a ≤ 5, write U for its internal degree sum. Then 3U + 8 ≤ 8a by the triangle-free product bound through four and §280 at five. Three or more blocks would split T into three nonempty parts without edges between parts. Each has size at most five. Adding gives 3M ≤ 32, contradicting M ≥ 12, where M again counts ordered edges in T.

### 327   If a double misses T

By §325 there are seven sixes. A double missing T must have degree seven and see at least four sevens. Thus N ≥ 8, forcing M ≥ 14. A triple isolated in T would see at least five sevens, excluding this double. The two would have four common neighbors, impossible by §189.

Every block therefore has size at least two. Two blocks would give 3M ≤ 40 by §326. With one block we have p + 21 ≤ 36 by §317. Since N ≤ 18 by triangle freedom, at most four doubles miss T. All other labels fit the partition, so s ≤ 36 + 8 = 44. Without a missed double, §§317 and 326 give s ≤ 44 directly.

---

# Six possibilities at excess seven

## The boundary below 44 incidences

### 328   Both sides must occur

If s ≤ 43 then 2t + p ≥ 32. Since t + p ≤ 27 and t ≤ 8 we have t ≥ 5 and p ≥ 16. Thus every double sees T by §327. No side has five copies, since each of its three private groups would have size at most one by §35, giving p ≤ 15.

A block of size at least six would use both sides, requiring c ≥ 14 by §318, contrary to §321. Thus there are two blocks of sizes two to five. Both contain an edge since neither alone can supply six by §326. Now §318 requires c ≥ 3t + p − 29 ≥ t + 3. Hence t = 7, p = 18 and s = 43.

### 329   Counts before the private group refinements

At (126,7) the other five possibilities have s = 44, t from four to eight and p = 31 − 2t. Sections 323 and 328 remove 16 combinations at 127 edges and 28 at 126. The long test retains 421, 408, 321, 207 and 96 combinations, totaling 1,453 or 1,436 with §§260–264. These are necessary conditions only. Endpoint counts are unchanged.

---

# Two exclusions at excess seven

## Four combinations remain at 126 edges

### 330   Sides sharing two marks

Return to §329. If p ≥ 23, at most one group has size below four. One block would give p + 21 ≤ 36 by §317. There are therefore two by §326. Choose sides meeting in two marks. Their complements also meet in two.

All copies of the chosen sides and a full private group at a common mark form an independent set using four marks. Section 35 allows at most seven vertices, hence at most three copies. Applying this also to the complements gives at most six triples. This excludes (4,23,44) in (t,p,s) order.

### 331   The last case at 43 incidences

For (7,18,43), §§321 and 328 force ten contacts to triples and x = 16. The six private groups have at most 56 − 16 − 10 = 30 contacts. Summing C ≥ 5g − 10 gives equality, so both doubles are silent.

Equality excludes sizes zero and one. A group of two costs at least two, so is excluded too. Thus all have size three and cost five. For either double §60 requires 7 · 4 ≤ 16 + 5 + 5, impossible.

---

# Eight blanks and sixteen singletons

## A direct proof of the exclusion in §262

### 332   What a low blank sees

Let t = 8 and p = 16. Call the blanks of internal degree two low and those of degree three high. By §225 these exhaust D. With l low blanks, x = 24 − l ≥ 20. Write A for the contacts of a group from low blanks.

For a low blank v take its five other nonneighbors in D. They have cap two and minimum degree two. Add the members of one private group missed by v. This union has cap three by §35, so the five can send at most five contacts to the added vertices. If at least three were added, each would need degree at least two since its other nonneighbors have cap two and order at most five. Thus v misses at most two group members.

### 333   Repeated contacts

A group of three has C ≥ 7 by §55. If no blank saw two members, the blank neighbors of each member could join the other two in an independent set of cap four. That gives C ≤ 6. A repeat is possible only at a low blank since D with one group has maximum degree four. Thus A ≥ l + 1.

---

# Four low blanks

## The cost of meeting the six rows

### 334   Reserving a neighbor

A group of four gives C ≥ 12 and x + C ≤ 32, forcing l = 4. Each low blank sees this group twice. With at most six neighbors outside D it must miss a private group.

Otherwise reserve a row with at most two private vertices. The other five groups have at most 5l contacts from low blanks. By §333 they cannot all have size three. To reach sixteen, two groups have size two and four have size three. Now 4(l + 1) ≤ 5l forces l = 4. The unreserved small group has A = 0.

In either case each low blank misses a group, as does each high blank with at most five exterior neighbors. Each needs a positive neighbor to cover a missed mark. Thus Σ C ≤ 36 and Σ A ≤ 20.

### 335   Disjoint neighborhoods

Two low blanks sharing a neighbor in D would be nonadjacent. The second lies among the five other nonneighbors of the first, so needs both its neighbors there by §332. This excludes the shared neighbor. The four low blanks send eight contacts within D, so every blank sees exactly one low blank.

---

# Equality in both counts

## The private groups determine which doubles can occur

### 336   A group of two

The blanks missing a group of two have cap two, so there are at most five. If there are five, each needs two neighbors among them. By §335 they send just five contacts to low blanks in all. Thus at most two of the five are low. In particular C ≥ 3, with A ≥ 2 at C = 3. If A = 0 every high blank meets the group.

### 337   Count each low contact once more

For every group

> 11g ≤ 2C + A + 14.

At size two use §336. At three use C ≥ 7 and A ≥ 5. At four use C ≥ 12 and A ≥ 8. Summation gives 176 ≤ 72 + 20 + 84 = 176. Only sizes two and three can attain equality. Four groups therefore have size three, using all twenty low contacts.

In (g,C,A) order the costs are (3,7,5) four times and (2,4,0) twice. Every blank spends seven degrees on blanks and private vertices, leaving exactly one positive neighbor. The low blanks miss both small groups. The high blanks see both.

---

# Doubles at eight blanks

## At most two copies of the small pair

### 338   A double on large groups

A double meeting a low blank must supply both small marks. A high blank has four private contacts, so a double there supplies two missed large marks. A silent double can use only the small pair by §60. Two large groups give order fourteen and a mixed pair requires 32 ≤ 20 + 4 + 7.

### 339   A cut of order thirteen

Suppose a double uses two large marks. It meets a blank v missing the first group. Another blank w misses it by §333 and C = 7. Blanks missing that group are pairwise adjacent by §35. Hence the double meets only v in D.

The other seven blanks with both groups have cap four by adjoining the double. At order thirteen the minimum degree is four. Yet w loses v and has degree at most four even in D with the second group. This is impossible.

---

# The long test after twelve exclusions

## Seven cases still use the external eight-blank calculation

### 340   Count the doubles

All doubles carry the small pair and avoid the four high blanks. These four with one small group contain an independent triple by the cutoff at six. Adjoin all doubles. Section 35 allows five vertices on two marks, hence at most two doubles.

The ten positive labels give s ≥ 16 + 30 − 2 = 44. The budget 2e + s + 8 ≤ 306 excludes e ≥ 128. At 127 this forces s = 44, contrary to §323. At 126 we have E ≥ 8, excluded by §§246–249. Thus p ≤ 15 by §226.

### 341   The remaining tests

Sections 330–331 leave s = 44, 5 ≤ t ≤ 8 and p = 31 − 2t at (126,7). Section 340 removes ten combinations already excluded externally. The long test retains 417, 404, 318, 206 and 96 combinations, totaling 1,441 or 1,434 with §§263–264. These are necessary conditions only.

---

# Two partitions are necessary

## Seven units of excess at 126 edges

### 342   At most two doubles miss the triples

Return to the four cases in §341. Write T for the seven triples. By §324 they all have degree six and no label has four marks.

Suppose some double misses T. By §327 there is a single block. All doubles missing T belong to the six vertices of degree seven and each sees at least four of the six. No two such doubles can be adjacent, since their neighborhoods within the six would have to be disjoint. Thus at least four of the six are outside this set of doubles. The other labels fit the single partition, giving s ≤ 36 + 2·2 = 40 by §317, contrary to s = 44.

### 343   Orient the two blocks

Every double therefore sees a triple and lies on the opposite side of its partition. By §§317 and 326 there are exactly two nonempty blocks. Choose sides K and J, one from each, meeting in two marks a,b. Their complements also meet in two marks. Flipping both sides if necessary, at least four triples have label K or J. They belong to both rows a,b. Each row uses only marks in K or J, hence has length at most seven by §35.

---

# The two common marks

## A restriction on the neighbors of a shared triple

### 344   One triple sees at most one other

Suppose every copy of K or J sees two or more triples. Each of these neighbors must carry the complementary label. If both K and J occur, at least four opposite copies are needed in addition to the four selected copies. If only one occurs, its block has order at most six since the other block is nonempty. The two opposite copies then share at least four neighbors, contrary to §189.

### 345   Restore four marks

Write U for the union of rows a,b. Its size is at most 7 + 7 − 4 = 10. As in §192 the restoration has cap seven and order 38 − |U|, hence at most 28. Thus both rows have length seven and share exactly four entries. Each common entry is isolated in U. Only edges between the two exclusive parts of size three can occur, so U spans at most nine edges.

Write d and i for residual degree and label size. Removing U costs the sum of d + i there, less the edges counted twice. The floor of §155 gives

> 93 ≤ 126 + 44 − Σ over U of (d + i) + 9.

---

# Where the missing degrees occur

## Four units inside the union leave only two outside

### 346   Every shared triple sees two others

Reserve two units of deficit for each triple. The remaining amounts z = 8 − d − 2[vertex in T] are nonnegative and total 272 − 252 − 14 = 6. On U every vertex has d + i + z ≥ 9, so §345 gives at least 90 − 86 = 4 units of z in U. A shared triple sees none of U. Its neighbors need total deficit at least five by §246. With at most two units of z they must include two triples, contradicting §344. Thus E ≤ 6 at 126 edges.

### 347   Four blanks and six full groups

Now let e ≤ 128 and (t,p,s) = (4,24,39). We sharpen §309 to w ≤ 24 + 4q. A four-mark label already gives w ≤ 24. Otherwise the six positive vertices are three triples and three doubles. If the doubles are independent use §233, giving w = 4l ≤ 4(6 + q).

If two doubles are adjacent, no triple sees three positive vertices. Indeed §282 allows eighteen places on the three opposite marks, twelve used by private groups. Three positive neighbors would have to be all three doubles, impossible by triangle freedom. Thus l ≤ 6 and w ≤ 24 + 4 = 28. At least one triple has degree six by §306, so q ≥ 1.

---

# A second use of the deficient neighbor

## Four blanks at 39 incidences through 128 edges

### 348   Each private vertex serves at most one blank

Sections 307–308 give G ≥ 6 + 2q and

> 24 + 4q ≥ w ≥ P + R + 2G − 12.

Since P ≥ 24 we need P = 24, R = 0 and G = 6 + 2q. Each blank meets each row once. Two blanks seeing the same private vertex would be independent and miss the other three members of its group, violating §35.

Choose a deficient neighbor for each blank as in §308. Since R = 0 each choice is private or blank. A deficient private vertex gives gain at least three and is used once at most. A deficient blank gives at least seven by §238 and serves at most three blanks. Thus G ≥ 8 + 2q, impossible.

### 349   Five fewer combinations

The long test retains 413, 404, 317, 206 and 96 combinations at 126–130 edges, totaling 1,436 or 1,429 with §§263–264. These are necessary conditions only. Both searches of §255 remain external. Endpoint counts are unchanged. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Seven blanks revisited

## Nineteen private vertices would force one group of four

### 350   Reserve a row with fewest private vertices

Suppose the seven blanks D admit nineteen private vertices, the maximum left by §224. Let x be the sum of degrees within D. Thus x ≥ 12. For each mark let g be its private group size and C its number of contacts from D.

Reserve a row with fewest private vertices. If it has at most two, the other five groups contain at least seventeen. For x < 16, §§55 and 320 require

> 56 ≥ x + 7 + 4 · 17 − 5 · 6 ≥ 57.

For x ≥ 16 use 56 ≥ x + 7 + 5 · 17 − 5 · 10 ≥ 58. Thus one group has size four and five have size three. Write B for the contacts to the full group and S for the total to the five smaller groups.

### 351   The leaves

At a blank let d count neighbors in D, f all private neighbors and c those in the full group. We have 1 ≤ d ≤ 3 since the other nonneighbors in D have cap two. Call a blank with d = 1 a leaf.

Its five other nonneighbors in D have minimum degree two among themselves. Hence any two leaves are adjacent and there are at most two. The proof of §332 uses just these five nonneighbors, so a leaf misses at most two members of each group. Its seven exterior places go to two members of the full group and one from each smaller group.

---

# Charging the full group twice

## The blank graph has exactly six edges

### 352   A repeated contact

Every blank meets the full group and d + c ≤ 4 by §35. Also B ≥ 10. The leaves have c = 2 and blanks of degree three have c = 1. Thus some blank with d = 2 has c = 2. It has only four places left and misses a smaller group. By §55 that group costs at least 14 − 6 − 2 = 6. Every smaller group costs at least five, giving S ≥ 26.

Whenever d + f = 8 the blank must meet every private group to cover all six marks. Apart from the leaves this forces d = 2 and one contact per group. Hence always

> 2d + f + c ≤ 11.

Indeed at d + f ≤ 7 use d + c ≤ 4. At equality in the degree budget use the two contact patterns above.

### 353   The sum over the blanks

Summing gives 2x + 2B + S ≤ 77. Thus 2x ≤ 77 − 20 − 26 = 31, so x < 16. By §320 each smaller group now costs at least six. Hence 2x ≤ 27 and x = 12 by parity.

There must be two leaves and five blanks with d = 2. Write Z for those of degree two with d + f = 8. We have

> 40 ≤ B + S ≤ 2 · 7 + 5 · 5 + |Z| = 39 + |Z|.

Thus Z is nonempty. Also B + S ≤ 44, so some smaller group costs exactly six.

---

# A group with six contacts

## Its repeated contact must be next to every member of Z

### 354   The four other nonneighbors

Fix a smaller group P with six contacts. Some blank w misses it. This blank has degree two since both leaves meet P. Its four other nonneighbors in D together with P have cap three, since one can adjoin w. As P is independent of size three, the four send at least 2 · 4 − 3 = 5 contacts to P by the argument of §35.

Thus some blank v meets P twice. It has degree two. Neither blank neighbor of v can miss P. Otherwise applying the previous paragraph to that neighbor puts five contacts outside v in addition to the two at v.

### 355   Where the six contacts go

The two leaves are adjacent and have no further neighbor in D. Thus the contacts at v, its two blank neighbors and the leaves already account for all six. Each member of Z meets P exactly once, so is a neighbor of v.

It follows that |Z| ≤ 2, giving B + S ≤ 41 and S ≤ 31. At least four smaller groups cost exactly six. Choose z in Z and let r and s be its two blank neighbors. For each of these four or more groups, one of r,s has a repeated contact.

---

# At most three repeats

## The contradiction and the remaining long rows

### 356   Two nonadjacent blanks

A blank repeating a contact to a smaller group has d = 2 and d + f ≤ 7. After meeting the full group it has at most four contacts to smaller groups, hence at most two repeats.

The blanks r and s are nonadjacent. They cannot both miss the same smaller group, since adjoining its three members would violate §35. If each repeats, they have at most eight contacts to the five groups together. Five contacts are needed just to meet the groups, leaving at most three repeats. If only one repeats it gives at most two. Both bounds contradict §355. Thus seven blanks allow at most eighteen private vertices.

### 357   Nine fewer combinations

At seven blanks and nineteen private vertices the removed incidence counts are 41 at 126 edges, 40 through 42 at 127 and at 128, and 40 and 41 at 129. None remained at 130.

The long test retains 412, 401, 314, 204 and 96 combinations, totaling 1,427 or 1,420 with §§263–264. These are necessary conditions only. The endpoint counts are unchanged. Both short searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Two private counts

## The same pairs at two consecutive edge counts

### 358   Keep the weight of each blank contact

We claim 2t + p ≤ 32 at each of (e,s) = (126,41) and (127,40). Indeed p ≤ 24, and for t = 5, 6, 7 and 8 the bounds are 23, 21, 18 and 15 by §§231, 56, 356 and 340. The only possible exceptions are (t,p) = (5,23) and (6,21).

Thus assume 2t + p = 33 with one of these pairs. The positive support U has size u = t + 1. Its vertices carry two, three or four marks and have weight one less than their mark count. Write W = s + t − 34 for their total weight and w for the sum of products of endpoint weights over ordered edges.

Let P sum the label sizes seen by the blanks, R the weights seen by them, and G the gains of §238. Count with multiplicity. By §278 we have P ≥ (t − 4)p + 72 − 12t, giving 35 and 42 respectively. Keep R as in §308, with one possible lost edge as in §278. We need

> w + 28s ≥ 1038 + 10t + P + R + 2G.

Here 1038 is twice 520 less two for the lost edge. In particular every contact from a blank to a triple contributes two to R.

### 359   At most six contacts to triples

Write T for the triples and c for their contacts from blanks. At five blanks, §320 charges at least 3p − 36 = 33 contacts to private groups. The internal degree sum is at least four, so c ≤ 40 − 33 − 4 = 3. At six blanks use 4p − 48 = 36 and an internal sum of at least six. Thus c ≤ 6 and always 2c ≤ R.

---

# Edges between triples

## A local bound from the two complementary labels

### 360   Add the endpoint degrees

Write n(x) for the degree in T. If triples x,y are adjacent, their labels are complementary. Each occurs at most four times. Indeed five copies would leave room for at most one private vertex on each of their three marks by §35, giving p ≤ 15.

The neighbors of each endpoint in T carry the opposite label. Apply §318 to this block. Its size is at least n(x) + n(y), so

> 33 + 4(n(x) + n(y)) ≤ 42 + c.

Thus the two degrees sum to at most three. If R < 6 they sum to at most two. In particular the maximum degree in T is at most two, falling to at most one when R < 6.

### 361   Summing along edges

Let B be T or T with one more vertex. Write d(x) for the degree in B. Suppose d(x) + d(y) ≤ k on every edge in T, with 2 ≤ k ≤ 4. For x in T we have n ≤ d ≤ n + 1. Therefore

> 2d + kn ≤ 2nd + k.

The difference is (n − 1)(2d − k), nonnegative also at n = 0. Summing the edge bound gives 2 Σ nd ≤ k Σ n, with sums over T. Cancellation yields 2 Σ d ≤ k|T|. Adding a single double to B increases the sum of degrees on any one edge by at most one, by triangle freedom.

---

# Six triples at 126 edges

## The weight is too small even with one double

### 362   How much gain is necessary?

Here E = W − u = 6. With z four-mark vertices, §229 counts 2E + 3z in deletion costs and §228 requires at least 2z more units of deficit below seven on their neighbors. Each such unit costs at least two. Thus 12 + 7z ≤ 18 and z = 0. There are six triples and u − 6 doubles.

Let Q sum d − 5 over U, where d is the degree in the residual graph. Let f count all degree-five vertices. Section 279 gives

> Q + f ≥ u,     18 + 2Q ≥ 4u + 3f,

> G ≥ 72 + 3Q − 9u − 2f.

For u = 6 the three ranges f = 0, f = 1 and f ≥ 2 give G ≥ 36, 31 and 32. For u = 7 they give 30, 28 and 29. In the last range substitute the second bound for Q and round up.

### 363   The two contradictions

At five and six blanks §358 now gives w ≥ 37 + R and w ≥ 48 + R respectively. Let l sum the degrees in U over the triples. With at most one double, §284 gives w = 4l.

At five blanks use §361 with B = U and k = 3, giving w ≤ 36. At six use k = 4, giving w ≤ 48. This requires R = 0. Now §360 permits k = 3 even after adding the double, again giving w ≤ 36.

---

# Five excess marks at 127 edges

## A four-mark label would force a repeated double

### 364   The charge for five units of excess

Here E = 5. Let b be the total charge of §220 and z the number of four-mark labels. A triple costs one unit unless it has degree five. A four-mark label has degree five and costs three. With f ≤ 2 by §306 this gives b + f ≥ E + 2z. The deficit outside U is at least 18 − 2u − 2. Section 307 gives

> G ≥ 2b + 3(16 − 2u) ≥ 48 − 6t + 4z.

Thus §358 requires w ≥ 39 + R + 8z at five blanks and w ≥ 44 + R + 8z at six.

### 365   The two opposite marks

Suppose a four-mark vertex has h neighbors in U. All are doubles on the same opposite pair. As in §283, p + 2h ≤ 16 + 10 and 2w ≤ (W − 3)² + 12h by erasing that vertex.

At five blanks W = 11 and h ≤ 1, so w ≤ 38. At six blanks W = 12 and h ≤ 2. To reach 52 we need h = 2. Each opposite group has at least three private vertices by §62. By the cap-three argument of §69, at most two blanks miss both doubles. Hence R ≥ 4, requiring w ≥ 56 against w ≤ 52. This excludes four-mark labels.

---

# The doubles miss an endpoint

## Five triples and either one or two doubles

### 366   Charge the missed ends of the edges

Let M be the degree sum in T. Section 361 with B = T and k = 3 gives 2M ≤ 15, hence M ≤ 6 by parity. For a double with j neighbors in T, its 5 − j nonneighbors there meet every edge. Thus M ≤ 4(5 − j) by §360. For M = 0, 2, 4 and 6 this gives j ≤ 5, 4, 4 and 3.

Recall l = M + Σ j, summing over doubles. At five blanks one double gives l ≤ 9 and w = 4l ≤ 36, short of 39. At six blanks two nonadjacent doubles give l ≤ 12 and w ≤ 48. Adjacent doubles see at most five triples between them so w ≤ 4 · 11 + 2 = 46. Thus R ≤ 4 by §364. Now §360 gives M ≤ 2(5 − j) for each double, so l ≤ 10 and w ≤ 42, short of 44.

### 367   Four fewer combinations

The long test retains 410, 399, 314, 204 and 96 combinations at 126 through 130 edges, totaling 1,423 or 1,416 with §§263–264. These are necessary conditions only. Both searches of §255 remain external. The endpoint counts are unchanged. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Seven triples on two partitions

## Two disjoint sets of missing degrees

### 368   Spare degrees

Return to Q with e edges. Let T consist of exactly seven triples. Let n(x) count neighbors in T. At a vertex of degree d with i marks put z = 8 − d − 2[vertex in T]. This is nonnegative since d + i ≤ 9. The z values sum to 258 − 2e.

By §§229 and 246 the neighbors have total deficit at least 8d + F − e, where F is 93, 83, 74 or 65 for d = 5, 6, 7 or 8. Since 8d + F ≥ 137 − d ≥ 128 + i,

> 2n(x) + Σ over neighbors of x of z ≥ 128 + i − e.

### 369   Cancel the edge count

Suppose two distinct blocks contain T and every label fits a side of one of their partitions. Then s ≤ 44 by §317. Sections 343–345 give two rows of length seven sharing four vertices, including a triple x with n(x) ≤ 1. Their union U has order ten and spans at most nine edges.

Restoration gives 93 ≤ e + s − Σ over U of (d + i) + 9. On U, d + i + z ≥ 9, so U needs at least 174 − e − s ≥ 130 − e spare units. The neighbors of x lie outside U and need at least 129 − e more by §368. This exceeds the total by at least one.

---

# A path and two isolated edges

## Seven excess marks from 128 edges

### 370   Three blocks are necessary

Let E = s + 2t + p − 68 = 7 and 127 ≤ e ≤ 130. If q labels have size four, their disjoint neighborhoods cost at least (133 − e)q units of deficit by §228. Their own degrees and those of the triples cost at least 14 − q. Hence 14 + (132 − e)q ≤ 272 − 2e. This forces q = 0 and e ≤ 129. There are seven triples.

Whenever every positive vertex (at least two marks) sees T, all labels fit sides of the occupied blocks by §316. With s ≥ 39, §§317 and 369 require at least three blocks. Each has at least two vertices, so their sizes are 3, 2 and 2. With no isolated vertices the graph on T is a path on three vertices and two isolated edges.

### 371   The dense cases

For e ≥ 128 a positive vertex missing T needs at least 128 + i − e spare units on its neighbors by §368 and at least 3 − i on itself. This exceeds 258 − 2e. Thus §370 applies.

If t + p ≤ 25 there are at least two doubles. Each costs one spare unit or more. So e = 128, there are exactly two doubles and each costs one. Every triple with n = 1 needs a double neighbor by §368.

---

# Counting the doubles

## The two ends of an isolated edge

### 372   At most 22 private vertices

In §371 with two doubles, the ends of each isolated edge see different doubles by triangle freedom. Their labels lie on opposite sides, so the doubles have disjoint labels. Both leaves of the path carry the complement of its center label. Only one double can fit in the center's three marks. It therefore sees both leaves and one end of each isolated edge.

On the four marks outside this double lie its four triple neighbors and the other double. Including the private vertices on these marks, each restricted row has at most seven entries by §35. At most 28 − 12 − 2 = 14 private vertices occur here, with at most eight on the remaining pair. This excludes (t,p,s) = (2,23,48).

### 373   Four doubles at 127 edges

Keep E = 7 and now let e = 127 and t + p ≤ 23. There are at least four doubles. They use all four spare units, so their number is exactly four. Write D for this set and j for the number of neighbors in D. Section 368 becomes

> 2n + j ≥ 1 + i.

Every triple with n = 1 sees at least two doubles. Two such triples sharing a triple neighbor together see at least three distinct doubles, since §189 allows them at most two common neighbors altogether.

---

# A vertex missing the triples

## What the four doubles force at 127 edges

### 374   The isolated edge is impossible

If there were an isolated edge in T, its ends would divide D into two pairs. Labels of doubles from opposite pairs are disjoint. At most two of the four doubles can therefore fit inside any three marks. A triple missing T would need all four doubles as neighbors, impossible. All doubles see T, so §370 gives the path. Its leaves require three distinct doubles inside the center label by §373, again impossible.

If every positive vertex saw T, §370 would supply an isolated edge. Choose a positive vertex x missing T. It sees every double other than itself, by §373.

### 375   Uniqueness

Two such vertices cannot be adjacent since they share a double neighbor. Neither can then be a double, so they would be triples sharing all four doubles, contrary to §189.

Every other positive vertex sees a triple different from x. This follows from uniqueness unless x is a triple. In that case no triple sees x. All doubles see x and thus form an independent set. By §373 each double needs at least two triple neighbors.

---

# The two remaining centers

## Covering all labels except one

### 376   At most two partitions

Call a triple with n ≥ 2 a center. Every triple with a neighbor in T lies in a block with a center by §374. Each such block has at least three vertices, so there are at most two. By §375 every label except that of x fits on a side of one of these partitions. For s ≥ 40 one partition is insufficient, since §317 allows only 36 incidences besides at most three at x.

If x is a double, §317 on the remaining vertices gives s ≤ 44 + 2 = 46. We show that a triple x is impossible for s ≥ 40.

### 377   Two paths

Suppose x is a triple. It cannot belong to either center's block by §369. Both blocks must then have exactly three vertices, each forming a path. Write K and J for the center labels. The two leaves in each path require three distinct doubles inside its center label by §373. Since there are four doubles, at least one lies inside both K and J. Write P for its pair of marks.

---

# Five common entries

## A second use of four restored marks

### 378   The exceptional vertex is a double

All doubles lie in the complement of the label at x. Its intersection with K contains P and has size at most two since x is outside the block of K. Thus at least three doubles have label P. Both marks of P occur at both centers and those three doubles. Neither occurs at x. Their rows use only marks in K or J, hence at most four marks. Each has length at most seven, so their union has size at most nine. Section 345 requires ten or more. This proves s ≤ 46 and excludes (4,19,48) and (5,18,47) at 127 edges.

### 379   Three fewer combinations

At 126 through 130 edges the long test retains 410, 397, 313, 204 and 96 combinations, totaling 1,420 or 1,413 with §§263–264. Eighteen require the path and two isolated edges. Three at 127 edges instead require a double missing T and no isolated edge in T. These conditions are necessary only. Endpoint counts are unchanged. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Three identical doubles

## The last cases with four doubles at 127 edges

### 380   Every degree is fixed by its label

Take e = 127, s + 2t + p = 75 and t + p ≤ 23 in the long test. Then s + t ≥ 52. By §35 we have 254 + s + t ≤ 306. Hence t + p = 23 and s + t = 52. Equality in the sum of the degree bounds forces degree eight at every blank and d + i = 9 at every other vertex. Since t ≤ 8, we have s ≥ 44.

By §§373–378 we have seven triples, four doubles and s ≤ 46. The unique positive vertex x missing the triples is a double. Write X for its label.

### 381   The two blocks

The two centers of §376 now account for all seven triples. Their blocks have sizes three and four since each needs two triple neighbors. The pair X meets both sides of each partition. Otherwise every label fits one of the two partitions, contradicting §369.

Call the center label of the smaller block K. Its two leaves require three different doubles inside K by §373. These are precisely the three doubles other than x. They all meet x, so all three labels equal the same pair P of marks in K outside X.

---

# The rows of the repeated pair

## One row must have length eight

### 382   The cost of the union

Let U be the union of the two rows indexed by P. They share at least four entries, namely the center carrying K and the three doubles. Put u = |U| and let M count edges in U. The common entries are isolated there. By §§192 and 380 the restoration of the other four marks has

> order 38 − u     and     127 + s − 9u + M edges.

If both rows have length at most seven then u = 10 and M ≤ 9 by §345. The restored graph would have at most 127 + 46 − 90 + 9 = 92 edges at order 28. The floor is 93.

### 383   A cell of size one

Let r be a mark of P whose row has length eight. Let J be the side of the larger block containing r. Every entry of the row uses only marks of K or J by §376, since x is absent. By §317 the cell K intersect J has size one. Thus the other mark of P lies on the opposite side. Its cell in K has size two, so its row has length at most seven.

Write B for the four triples of the larger block. Each belongs to exactly one of the two rows. At most 8 + 7 − 2 · 4 = 7 entries occur in just one row.

---

# The four-cycle inside the union

## Three vertices outside the cycle can add only five edges

### 384   An exterior vertex sees at most one vertex of B

Both X and P meet both sides of B, so no double sees any vertex of B. By §373 every vertex of B must have at least two neighbors among the triples. They all lie on the opposite side of B. Thus the sides have two copies each, with all four edges between them.

An exterior vertex cannot meet adjacent vertices by triangle freedom. Two nonadjacent vertices of B already share their two opposite neighbors. Section 189 rules out a third common neighbor since both have degree six.

### 385   The edge bound is tight

Only the exclusive entries can contribute edges in U. Besides B there are at most three of them. They contribute at most three edges into B and two among themselves. Hence M ≤ 4 + 3 + 2 = 9. The order is 27 or 28. On both orders the floor is at least nine times the order less 160, so

> 182 − 9u ≤ 127 + s − 9u + M.

Thus s = 46 and M = 9. Equality requires all seven exclusive entries. The two rows have lengths seven and eight and intersect in four places. This gives u = 11, leaving 83 edges at order 27. The three entries outside B in the exclusive parts form a path and each meets B once.

---

# One combination left with four doubles

## The private groups and the long test

### 386   The six private counts

The two rows indexed by P already contain four common entries and two vertices of B each. The remaining entries must be private, giving group sizes one and two. Four marks remain to be counted. Section 564 gives a second derivation.

Write K as P together with a, and let X = {a,b}. Now reverse the orientation and take J to contain a and one mark of P. The other two cells outside K have sizes one and two, with b in the latter. At a the row contains the center, x and two copies in B, leaving at most four private places. At b the two leaves, x and two copies in B leave at most three. The other two marks outside K occur at both leaves and two copies each in B. Section 317 allows at most four and three private places respectively. These bounds sum with the first two to seventeen, so all are attained.

### 387   Two fewer combinations

At 127 edges §385 excludes (7,16,45) and (8,15,44). Only (6,17,46) remains in §380. The long counts are 410, 395, 313, 204 and 96 at 126 through 130 edges, totaling 1,418 or 1,411 with §§263–264. These are necessary conditions only. Both searches of §255 remain external and the endpoint counts are unchanged. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# A double and the two leaves

## Each isolated edge accounts for all the spare degrees

### 388   Exactly one end

In the long test assume e ≥ 128, s + 2t + p = 75 and t + p ≤ 26. By §§370–371 the seven triples induce a path on three vertices and two isolated edges. There are 34 − t − p ≥ 8 positive vertices, so at least one is a double.

Take either isolated edge. Each end has one triple neighbor, so §368 requires at least 129 − e spare units on its neighbors. The two neighborhoods are disjoint by triangle freedom. Together they use the full 258 − 2e units. Every vertex with positive spare must therefore see exactly one end of each isolated edge.

### 389   A smaller private group

A double d has positive spare. Write P for its pair of marks, K for the center label of the path and J for the complementary label on both leaves. On each isolated edge the end seen by d avoids P, so the other end contains P.

If P meets J, a mark in their intersection occurs at d, both leaves and both ends missed by d. Its row has length at most eight, leaving at most three private places.

Otherwise J and the two labels at the ends seen by d are triples in the four marks outside P. They share a mark since each omits just one. It occurs at both leaves and both of these ends. Restricted to the four marks its row has length at most seven by §35, again leaving at most three private places. Thus p ≤ 23, excluding (2,24,47) at 128 edges.

---

# Three triples and four doubles

## At least one triple has degree six

### 390   The charge at five blanks

Suppose (t,p,s) = (5,22,39) in the long test. The seven positive vertices have total weight ten, counting a label of size i with weight i − 1. Let b be the total charge of §220. As in §§188 and 232, the contacts from blanks cost at least p + 12 = 34. Hence 2J* ≤ 40 − 34 = 6, while H + J* ≥ 520 + 45 − 14 · 39 + 2b. Thus

> 32 + 4b ≤ 2H ≤ 42.

The upper bound follows from §§189–191, which use only the label and common neighbor bounds for this weight profile. Thus b ≤ 2. A four-mark label would cost three. There are exactly three triples T and four doubles D.

### 391   How many contacts are needed

Each triple x has degree five or six and contributes q(x) = d(x) − 5 to b. If b = 0 the degree sum is at most 27 · 8 + 4 · 7 + 3 · 5 = 259, giving e ≤ 129. But §306 then permits at most two vertices of degree five. Thus 1 ≤ b ≤ 2.

Write h for the number of edges between T and D, and m and M for twice the edge counts inside T and D respectively. Then M ≤ 8 by triangle freedom, so

> 2H = 4(h + m) + M     and     h + m ≥ 6 + b.

For distinct vertices u and v the argument of §189 bounds their common neighbors by d(u) + d(v) − 10. For two triples this is q(u) + q(v).

---

# The contacts of three triples

## The triples must span exactly one edge

### 392   Independent triples

Suppose m = 0. For each double let n count its triple neighbors. Then Σ n = h, and Σ n(n − 1) counts ordered pairs of distinct triples with a common double. Summing §391 over the six ordered pairs gives Σ n² ≤ h + 4b. Since 3n ≤ n² + 2 for integers n,

> 6 + b ≤ h ≤ 4 + 2b.

This forces b = 2, h = 8 and M = 8 by §§390–391. Yet each triple seeing j doubles satisfies 4j + M ≤ 18 by §190. With M = 8 this gives j ≤ 2 and h ≤ 6.

### 393   A path

Suppose the triples induce the path a,c,y. Their labels and those of every double they meet fit the partition given by the label at c and its complement. The blanks and private vertices also fit. If r doubles miss all the triples, §317 gives 39 ≤ 36 + 2r. Hence at most two doubles meet the path.

Only the ends can share a double, and they already share c. Thus h ≤ 2 + q(a) + q(y) − 1 ≤ 1 + b. Since m = 4 this contradicts §391. Triangle freedom now leaves only one edge on the triples.

---

# The last edge

## A shared double would force another charge

### 394   Only one end can share

Let ac be the edge and y the third triple. Let X,Y,Z be the doubles seen by a,y,c respectively. Triangle freedom makes X and Z disjoint. A double in X and one in Z have disjoint labels since they lie on opposite sides of the partition. They cannot both meet y, since four marks cannot fit outside its three. Orient ac so that Y and Z are disjoint. Then

> 4 + b ≤ h = |X ∪ Y ∪ Z| + |X ∩ Y| ≤ 4 + q(a) + q(y) ≤ 4 + b.

Equality forces all four doubles to be covered, q(c) = 0 and M = 8 by §§390–391. Since b > 0 choose d in X intersect Y. Removing d leaves at most two edges on three doubles, so d sees at least two doubles. Each avoids X and Y by triangle freedom and thus belongs to Z. Now d and c share these neighbors and a. Their degrees are at most seven and five, allowing only two common neighbors by §391.

### 395   Three further exclusions

Section 389 removes one combination at 128 edges. Sections 390–394 remove (5,22,39) at 129 and 130 edges. The counts from 126 through 130 edges are 410, 395, 312, 203 and 95, totaling 1,415 or 1,408 with §§263–264. These are necessary conditions only. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Four spare degrees at 127 edges

## Seven triples and at least two doubles

### 396   A vertex missing the triples

In the long test take e = 127, s + 2t + p = 75 and t + p ≤ 25. By §370 there are seven triples T, no larger labels and D = 27 − t − p ≥ 2 doubles. We prove s ≤ 47. By §368 the spare amounts z sum to four. With n counting triple neighbors and i marks at a vertex,

> 1 + i ≤ 2n + sum of z on the neighbors.

A double pays at least one spare unit. If a vertex x with at least two marks misses T, its own spare is at least 3 − i. Equality is forced, and every other vertex paying positive spare sees x. By triangle freedom each neighbor of x can see spare only at x.

### 397   A missed double gives at most 46

If x is a double, it pays one. A second positive vertex missing T would have to see x by §396 and would then see at most one spare unit, an impossibility. An isolated edge in T is also impossible. Its two ends need two spare units each, so their disjoint neighborhoods must account for all four, including x.

Call a triple with n ≥ 2 a center. Since no triple misses T, every occupied block has a center. Each such block uses at least three triples, so there are at most two. Every other double meets T and fits a side of an occupied block. Section 317 gives s ≤ 44 + 2 = 46.

---

# Where the double labels can lie

## The path with two isolated edges

### 398   Overlapping pairs agree

Suppose every positive vertex meets T. By §370 the triples form a path on three vertices and two isolated edges. Write K for the center label and J for its complement on both leaves.

Every double sees one end of each isolated edge by §396. Its pair of marks lies on the opposite side of each partition. The two sides containing the pair are different, since the two isolated edges are in different blocks. Their intersection is exactly the pair. A second pair meeting the first must lie in both these sides and therefore equals the first.

### 399   Count every double

Suppose a double has pair P contained in K. Its two neighboring isolated ends and both leaves have labels inside the four marks outside P. Every double uses either P or just these four marks by §398.

The two rows restricted to P have five places each by §35. The four rows restricted to the complementary marks have seven each. Together they count every private vertex, both marks of every double and three marks on each of the four specified triples. Thus

> p + 2D + 12 ≤ 2 · 5 + 4 · 7 = 38.

Since s = 21 + p + 2D this gives s ≤ 47. With D ≥ 3 such a P always exists. Each leaf needs two spare units, at most one of which can come from outside the doubles. A double seeing a leaf has both marks in K.

---

# Counting contacts on the leaves

## Two doubles or a triple with no triple neighbors

### 400   Two doubles outside the center

Continue with the path, D = 2 and neither pair contained in K. Each pair contains a mark in J. This mark occurs at the double, both leaves and one end of each isolated edge. Its private group has size at most three.

If p ≥ 23 there can be only one such mark. Thus the pairs overlap and by §398 agree. But two copies of any pair leave at most six private places on their two marks by §35, giving p ≤ 6 + 16 = 22 regardless of the graph on T. Hence s ≤ 47 here too.

### 401   A missed triple and at least three doubles

Now suppose a triple x misses T. Its spare is zero by §396. Every double sees x, so sees no spare and needs at least two triple neighbors. Its pair lies in the complement Y of the label of x.

If D ≥ 3 no other triple can miss T. Otherwise the two triples share at least three doubles, contrary to §189. No edge in T is isolated. Indeed each end would need a double neighbor as in §399. The two doubles would have disjoint pairs inside Y, which has only three marks.

Thus each triple except x lies in a block with a center. At most two such blocks fit. Each double has a triple neighbor other than x. By §317 all labels apart from that of x contribute at most 44, giving s ≤ 47.

---

# A partition fixed by two pairs

## The remaining missed triple and the long test

### 402   Two doubles opposite x

Keep x and Y from §401, now with D = 2. To reach s ≥ 48 we need p ≥ 23. By §400 the two pairs are distinct. They overlap and cover Y, so the only partition fitting both is the one at x.

Every block other than that of x has size at least three. A second triple missing T would also see both doubles, fixing the same partition. An isolated edge would likewise fit both pairs by §396. These exhaust the possibilities in a block of size at most two.

At least two blocks besides that of x are required, since both doubles fit at x and §317 bounds two partitions by 44. The other blocks therefore use all six remaining places. Each double sees a second triple by §401. Thus deleting x leaves all labels covered by those two partitions and s ≤ 44 + 3 = 47.

### 403   Two fewer combinations

This removes (2,23,48) and (3,21,48) at 127 edges. At 47 incidences (3,22,47) and (4,20,47) still require the path with two isolated edges or a triple missing T. The long counts at 126 through 130 edges are 410, 393, 312, 203 and 95. They total 1,413 or 1,406 with §§263–264.

---

# Six blanks and 21 private vertices

## Four contacts to the positive support

### 404   The cost of a silent double

Take t = 6 and p = 21 in the long test. By §§35 and 56 three private groups have size three and three have size four. Write U for the seven vertices with at least two marks, T for the triples, x for twice the number of edges among the blanks, C for their contacts with private vertices and H for their contacts with U.

We have x + C + H ≤ 48. By §320 either x = 6 and C ≥ 3p − 24 = 39, or x ≥ 8 and C ≥ 4p − 48 = 36. Thus H ≤ 4.

If a double sees no blank, let g be the total size of its two private groups. By §60 their contacts together with x cost at least 6(g − 3). The other four groups cost at least 4(21 − g) − 32. Since g ≥ 6 we get x + C ≥ 46 and H ≤ 2.

### 405   A matching on the triples

Two doubles with the same label together require at least four contacts with blanks by §291, since their two groups have at least six members. A third double would have to be silent, impossible by §404. Thus with at least three doubles all their labels are distinct.

With at least two doubles the number c of contacts from blanks to T is at most two. Indeed either some double is silent or the doubles use at least two of the four contacts.

For any edge of T the block of its two complementary labels has size k with 33 + 4k ≤ 42 + c by §§318 and 360. Thus k = 2. Each such edge occupies its own block, so T induces a matching, possibly with isolated vertices.

---

# Forty incidences at six blanks

## The deficit of a neighbor outside the support

### 406   A lower bound through 128 edges

Keep t = 6, p = 21 and suppose s = 40. If q vertices have four marks, there are 5 − 2q triples and 2 + q doubles. The total weight on U is 12. Use w, P, R and G as in §358. That argument applies through 41 incidences by §278 and gives

> w ≥ P + R + 2G − 22 ≥ 20 + R + 2G.

Suppose e ≤ 128. Each blank needs a neighbor of degree below eight by §308. Since H ≤ 4, at least one such neighbor lies outside U. It contributes at least three to G by §238. On U the gain is twice the charge b of §364, where b ≥ 3 + 2q since there are at most two vertices of degree five by §306. Hence G ≥ 2b + 3.

The same choice of neighbors gives R + G ≥ 6 + 2b by §308, since no vertex serves more than three blanks. Adding yields w ≥ 29 + 4b ≥ 41 + 8q.

### 407   No four-mark label

A vertex with four marks has degree five. Its positive neighbors must use the complementary pair. If q ≥ 1 there are at least three doubles, so by §405 at most one can be its neighbor. Erasing the vertex leaves weight nine. Section 283 gives 2w ≤ 81 + 12 = 93, impossible through 128 edges.

At e ≥ 129 its neighbors need total deficit at least 133 − e by the deletion floor 93 of §229. The deficit at any vertex equals its weight plus the slack of §104. Even using all the slack gives at most 1 + 260 − 2e, too little. We are left with five triples and two doubles.

---

# Two doubles and five triples

## At least four triples have degree six

### 408   The maximum ordered weight

Write M for twice the number of edges on T, h for the edges from T to the doubles and a for the edge count on the doubles. By §405, M ≤ 4. Counting the two orientations gives

> w = 4(M + h) + 2a.

Each double misses at least one end of every matching edge by triangle freedom. Thus h ≤ 10 − M. If a = 1 the doubles have disjoint neighborhoods on T and h ≤ 5. Hence w ≤ 40 in both cases. Section 406 now requires e ≥ 129.

### 409   An isolated triple

Suppose two triples have degree five. All triples have degree at most six and the doubles at most seven. The total deficit is at least 14 and at most 272 − 2e ≤ 14. Thus e = 129, the three other triples have degree six, the doubles seven and every vertex outside U eight.

A triple of degree five needs neighboring deficit at least four, and one of degree six needs at least two, by §229. A matching on five vertices leaves an isolated triple. It must therefore see both doubles, forcing their pairs of marks into a single three-set.

Each degree-five triple needs a double neighbor since its one possible triple neighbor contributes at most three. If the two fives are adjacent, doubles seeing opposite ends have disjoint pairs, impossible inside a three-set. Otherwise each five can receive at most two from T and needs both doubles. Two fives have no common neighbor by §306. This proves the claim.

Thus G ≥ 8 and w ≥ 36 + R. The pairs are distinct. Indeed two copies require four blank contacts by §405. With C ≥ 36 this gives P ≥ 44 and R ≥ 4, forcing w ≥ 42 by §406.

---

# How the doubles meet the matching

## Each matching edge needs a blank contact

### 410   A common triple

Let B and F be the two neighborhoods on T. Put u = |B ∪ F| and j = |B ∩ F|. Then h = u + j. Since R ≥ 2c, §§408–409 give 36 + 2c ≤ 4(M + h) + 2a. Thus M + h ≥ 9 and c ≤ 2.

If j is positive, the two pairs fit inside a three-set and overlap. Then B ∪ F is independent since meeting opposite ends requires disjoint pairs. Hence u ≤ 5 − M/2 and j ≥ 4 − M/2 ≥ 2.

The distinct pairs cover that three-set, determining the label of every common triple. Three copies are impossible. Adjoining them to an independent set on their three private groups leaves cap three there by §35, allowing eight vertices where there are at least nine. Thus j = 2. Neither copy can meet T since its block would have size at least three. Then M ≤ 3, contradicting j ≥ 4 − M/2.

### 411   Disjoint neighborhoods

Now h ≤ 5, so M = 4, h = 5 and c ≤ 1. Every triple sees a double. Opposite ends use different doubles, so both pairs fit the partition of each matching edge. Section 318 charges both doubles in addition to the blanks and private vertices. Each block needs at least 12 + 21 + 2 + 8 − 42 = 1 blank contact. The two blocks are disjoint by §405. This contradicts c ≤ 1.

This excludes (6,21,40) at 128, 129 and 130 edges, the remaining occurrences. At 126 through 130 edges the long counts are 410, 393, 311, 202 and 94, totaling 1,410 or 1,403 with §§263–264.

---

# Where a blank can meet a positive vertex

## Six blanks and 21 private vertices

### 412   Two charges for a missed set of marks

Retain the notation of §404, with no restriction on s. Call the three private groups of size three small. The other three are full. A blank uses one place for each neighbor among the blanks and private vertices. Let B consist of the blanks using at most seven places. Only these can meet U. A blank missing a small group belongs to B since it must see that mark somewhere in its neighborhood.

Let Z consist of the blanks missing all three small groups. Their neighbors outside U are independent and use at most the three full marks. By §35 each such blank uses at most six places. The full groups cost at least eight contacts apiece. Writing C₁, C₂, C₃ for the costs of the small groups gives

> x + C₁ + C₂ + C₃ + |B| + |Z| ≤ 24.

### 413   A missed blank of degree one

Degrees here count only neighbors among the blanks. If a small group misses a blank z of degree d, the other 5 − d blanks nonadjacent to z together with the group have independence cap three. For an independent set of three in this graph the contact bound of §35 gives at least 2(5 − d) − 3 contacts from those blanks. Indeed each hits the set and at most three have just one neighbor in it.

Thus a group of cost at most five misses some blank of positive degree. If this blank has degree one, its neighbor is missed too. At cost four or less there are at least two missed blanks, each of degree at least two. They must be adjacent, since otherwise they and the group form an independent five.

---

# The location of the free places

## At most one blank neighbor per positive vertex

### 414   At most two blanks have room

Suppose |B| ≥ 3. Each small group costs at least four by §320. Hence the even sum x is six or eight. No blank is isolated, since the other five would have independence cap two and need at least five edges. Thus at most x − 6 blanks have degree at least two.

At x = 6 each small group costs at least five by §320. Section 412 forces all three costs to be five, |B| = 3 and Z empty. Each group misses an edge in B by §413. The matching has at most one such edge on three vertices, putting both ends in Z.

At x = 8 the three costs total at most thirteen. Every group of cost four misses the same two blanks of degree at least two. If all three costs are four these two blanks belong to Z, violating §412. Otherwise the third cost is five, |B| = 3 and Z is empty. The third group misses either a blank of degree at least two or both ends of an edge in B. In either case at least one of the two blanks is in Z.

### 415   Adjacency and distinctness

When |B| = 2 and x = 6 some small group costs five. When |B| = 2 and x ≥ 8 some small group costs four. In both cases §413 gives an edge in B. By triangle freedom every vertex in U therefore sees at most one blank. Two equal doubles require four contacts by §405. Hence all double labels are distinct.

At s = 41 and e ≥ 128 this already excludes four-mark labels. As in §407 a four-mark vertex has at most one positive neighbor. Its neighbors need deficit at least 133 − e but have at most one plus the total slack 259 − 2e.

---

# Triple neighbors and degree deficits

## The two sides of a fork

### 416   A matching for every incidence count

Suppose a triple has two triple neighbors. Its label K and the complementary label J have at most two copies each by §410. For each side keep the private vertices on its marks and the blanks missed by all its copies. By §318 one copy allows at most seventeen vertices, two copies at most thirteen.

The two sides keep all 21 private vertices between them. At least four blanks lie outside B and count twice. Thus two copies on each side would require 29 places where there are only 26. There is just one copy on the center side, adjacent to both copies on the other side. By triangle freedom every blank counts at least once. Now the two sides require 21 + 6 + 4 = 31 places where there are only 17 + 13 = 30.

Thus T induces a matching. At s = 42 the excess is seven. For e ≥ 128 this contradicts the path required by §§370–371.

### 417   Two disjoint neighborhoods

Set e = 127 and s = 41. Two of the at least four blanks outside B are adjacent by §35. Their neighborhoods are disjoint and lie outside U. Give a vertex of degree d deficit 8 − d. By §229 the neighbors of a vertex of degree five through eight have total deficit at least 6, 4, 3 or 2 respectively. Thus at least four units of deficit lie outside U.

Write i for label size, a for the gain of §238, r for the deficit outside U and zero on U. For 5 ≤ d ≤ 8 and d + i ≤ 9 the five formulas of §238 give

> 4i + 6[i = 0] + 2[i = 1] + 2[i = 4] + 5r + 2d ≤ a + 22.

Summing gives G ≥ 22 + 2q where q counts the four-mark vertices. With P ≥ 42, §358 now gives w ≥ 36 + 4q + R.

---

# Equality at 127 edges

## A silent double removes the possible loss

### 418   The ordered weight

There are 6 − 2q triples and 1 + q doubles. By the deficit argument of §370, the four-mark vertices and triples need at least 12 − q units themselves, and the disjoint neighborhoods of the former need another 6q. The total is eighteen, so q ≤ 1.

Write M for twice the number of matching edges, h for the contacts between triples and doubles, and a for the number of edges on the doubles. Each double misses an end of every matching edge. A four-mark vertex meets at most one double by §415 and no triple. Hence

> 2h ≤ (1 + q)(2|T| − M),     w ≤ 4(M + h) + 2a + 6q.

If q = 1 then M + h ≤ 8 and w ≤ 40. Equality is necessary by §417 and forces a = 1 and R = 0. Both doubles are silent, so each uses two small marks by §63. The two pairs intersect, contradicting adjacency.

### 419   All restorations are lossless

With q = 0 we have M ≤ 6 and w ≤ 24 + 2M ≤ 36. Section 417 forces M = 6 and R = 0. Each mark occurs at most three times on the six matched triples, since the endpoints of each edge have disjoint labels. The silent double uses only small marks. Each row thus has length at most seven, with at most four entries outside T.

The exceptional pair of §278 is impossible. Restoring the two units dropped from §358 now requires w ≥ 38. This excludes (6,21,41) at 127 edges.

Together with §416 the long counts from 126 to 130 edges become 410, 392, 310, 201 and 94. The total is 1,407 in source, or 1,400 with §§263–264. At six blanks and 21 private vertices the list still allows 42 incidences at 127 edges and 41 at 128 or 129 edges. These are necessary conditions only. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Seven blanks at forty incidences

## Counting the deficits at both ends of an edge

### 420   What each vertex has to see

Let Q have 126 edges. Take long rows with s ≤ 41. We will show that at s = 40 there are at most seven blanks and that seven force exactly fourteen private vertices.

At a vertex x write i for its label size and d for its degree. For a neighbor y use j,k. Sum over the d neighbors. The sum of 8 − k is at least N(d), where N(5), N(6), N(7), N(8) are 7, 5, 4, 3 by §246. The sum of j is at least 6 − i, since every absent mark must occur on a neighbor. At most three neighbors are blank, by triangle freedom and §35.

### 421   Four multipliers

Use h for each neighbor, z for each unit of deficit, c for each mark seen and b for each blank neighbor. The following integers suffice. They depend only on x.

| Marks i | Degree d | h, z, c, b |
| 0 | 5 | 620, 0, 0, 0 |
| 0 | 6 | 442, 0, 0, 0 |
| 0 | 7 | 104, 5, 0, 160 |
| 0 | 8 | 24, 178, 24, 62 |
| 1 | 5 | 312, 19, 0, 222 |
| 1 | 6 | 208, 80, 0, 148 |
| 1 | 7 | 147, 104, 43, 31 |
| 1 | 8 | 0, 104, 0, 0 |
| 2 | 5 | 386, 100, 0, 0 |
| 2 | 6 | 208, 61, 0, 0 |
| 2 | 7 | 104, 18, 0, 0 |
| 3 | 5 | 319, 0, 0, 0 |
| 3 | 6 | 276, 0, 0, 0 |
| 4 | 5 | 491, 0, 0, 0 |

---

# Cancelling the neighbor sums

## The only extra term counts edges on triples

### 422   Two local comparisons

For an ordered edge xy put D(x,y) = z(8 − k) + cj and B(x,y) = h + b[j = 0], using the row of x in §421. Write g for the gain of §238 and G for its sum. Each of the fourteen rows gives

> dh + 3b + 287d + 312[i = 1]

> ≤ zN(d) + c(6 − i) + 172g + 1927 + 69[i = 0] + 369i.

Let B,D be the sums of B(x,y), D(x,y) over all ordered edges. By §420 the left side pays for all the terms of B at x, and the first two terms on the right are covered by D at x. Thus

> B + 287 · 252 + 312p ≤ D + 172G + 34 · 1927 + 69t + 369s.

For an edge put f = (i − 1)(j − 1). Substitution for the 191 ordered pairs of rows with i + j ≤ 6 gives

> 172f + D(x,y) + D(y,x) ≤ B(x,y) + B(y,x) + 136[i = j = 3].

### 423   Eliminate the gain

Let F sum f over ordered edges and M count the ordered edges on triples. Add the last comparison over unordered edges to obtain 86F + D ≤ B + 68M. On the other hand, retain the signed product of §102 throughout §§165–166, with the gain of §238 and one possible lost edge by §278. This gives

> F + 28s ≥ 1038 + 18t + 2G.

Multiply by 86 and add the two upper bounds. Both directed sums cancel, as does the gain. We obtain

> 96074 + 1479t + 312p ≤ 2777s + 68M.

---

# The seven exclusions at 126 edges

## Seven blanks leave no room for an excess mark

### 424   The square bound on triples

Set s = 40. The excess E = 2t + p − 28 counts triples plus twice the number of four-mark vertices. It lies between zero and eight by §246. By triangle freedom, 2M is at most the square of the number of triples, hence at most E². Section 423 gives

> 855t + 312E ≤ 6270 + 68M.

At E = 0 this forces t ≤ 7. At E = 1 we have M = 0, so t ≤ 6. For 2 ≤ E ≤ 8 we have E² ≤ 10E − 16. Thus 855t ≤ 5726 + 28E ≤ 5950, again giving t ≤ 6. With seven blanks this leaves p = 14. By §272 eight blanks now need at least 41 incidences.

### 425   Remaining long rows

From §419 remove the three combinations with t = 7 and p from 15 to 17 and the four with t = 8 and p from 12 to 15, all at 126 edges and 40 incidences. Only (8,15,40) was already excluded by §§263–264 at this edge count.

For 126 through 130 edges this leaves 403, 392, 310, 201 and 94 combinations in source, totaling 1,400. With §§263–264 the counts are 402, 390, 308, 200 and 94, totaling 1,394. These are necessary conditions only. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Marks seen from blanks

## Private groups strengthen the local comparisons

### 426   Six blanks at 126 edges

We prove that at 126 edges and forty incidences there are at most six blanks. Six allow at most eighteen private vertices. We first count the marks seen from blanks, then deal with the seven-blank case of §424 by counting doubles of degree seven.

Keep the notation of §§420–423, allowing s ≤ 41 for now. Write P for the sum of j over ordered edges starting at a blank. A neighbor contributes once for each of its marks. The bound of §278 can exceed the local requirement of six per blank. We will keep a term in P after summation so that we can use this improvement.

### 427   A charge per mark

Take B(x,y) = h + b[j = 0] as before. Set D(x,y) = z(8 − k) + cj + 116[i = 0]j. Use the following multipliers at x.

| Marks i | Degree d | h, z, c, b |
| 0 | 5 | 900, 0, 0, 0 |
| 0 | 6 | 640, 0, 0, 0 |
| 0 | 7 | 367, 50, 0, 0 |
| 0 | 8 | 116, 251, 0, 0 |
| 1 | 5 | 579, 25, 0, 174 |
| 1 | 6 | 562, 281, 0, 0 |
| 1 | 7 | 251, 193, 58, 0 |
| 1 | 8 | 0, 193, 0, 0 |
| 2 | 5 | 612, 165, 0, 25 |
| 2 | 6 | 386, 125, 0, 0 |
| 2 | 7 | 193, 59, 0, 0 |
| 3 | 5 | 579, 63, 0, 0 |
| 3 | 6 | 390, 0, 0, 0 |
| 4 | 5 | 806, 0, 0, 0 |

---

# At most eighteen private vertices

## Each full group costs eight contacts at six blanks

### 428   Summing the charges

Check the fourteen rows and the 191 ordered pairs with i + j ≤ 6. With f = (i − 1)(j − 1) the comparisons are

> dh + 3b + 578d + 929[i = 1]

> ≤ zN(d) + c(6 − i) + 232g + 4791 + 10[i = 0] + 185i,

> 232f + D(x,y) + D(y,x) ≤ B(x,y) + B(y,x) + 148[i = j = 3].

The neighborhood bounds of §420 cover the first two terms on the right of the vertex estimate. This leaves 116P in the sum D. Thus

> B + 578 · 252 + 929p + 116P ≤ D + 232G + 34 · 4791 + 10t + 185s.

The edge estimate gives 116F + D ≤ B + 74M for the ordered mass M on triples. Substitute the lower bound of §423 for F to get

> 103170 + 2078t + 929p + 116P ≤ 3433s + 74M.

### 429   The cost of nineteen

Take s = 40 and t = 6. Each row needs at least six contacts from blanks. A row with four private vertices needs at least eight by §35. Thus a group of size a costs at least 2a and P ≥ 2p. We obtain

> 1161p ≤ 21682 + 74M.

The excess E = p − 16 satisfies 2M ≤ E² and E ≤ 8. If p ≥ 19 then 3 ≤ E ≤ 8, so E² ≤ 11E − 24. This gives 754p ≤ 14282, less than 754 · 19. Hence p ≤ 18.

---

# Doubles of degree seven

## Two counts for the last case at seven blanks

### 430   The two extra bounds

Still at 126 edges and forty incidences suppose t = 7. Section 424 gives p = 14 and E = 0. The other thirteen vertices are doubles. Let S consist of the doubles of degree seven. We will need a lower bound on both n = |S| and the number of edges on S.

Put R(k) equal to half the deficit 8 − k rounded up. At x the neighbors have total R at least N(d)/2 rounded up, by §246. Also x sees at most one vertex of degree five, since two such vertices have no common neighbor by §306.

### 431   Two sets of multipliers

For each value of q below use the six entries h, z, c, b, r, u at x. Put

> D(x,y) = z(8 − k) + cj + rR(k),

> B(x,y) = h + b[j = 0] + u[k = 5].

| i, d | q = 30 | q = 48 |
| 0, 5 | 111, 0, 0, 0, 0, 0 | 126, 0, 0, 0, 0, 0 |
| 0, 6 | 64, 0, 0, 0, 0, 0 | 84, 0, 0, 0, 0, 0 |
| 0, 7 | 47, 0, 22, 0, 0, 0 | 42, 0, 10, 0, 0, 0 |
| 0, 8 | 0, 17, 0, 0, 30, 0 | 0, 42, 0, 0, 0, 0 |
| 1, 5 | 111, 5, 0, 0, 0, 0 | 126, 26, 0, 0, 0, 0 |
| 1, 6 | 64, 0, 11, 0, 0, 0 | 84, 0, 45, 0, 0, 0 |
| 1, 7 | 17, 17, 0, 30, 0, 0 | 30, 18, 12, 12, 0, 0 |
| 1, 8 | 0, 17, 0, 0, 0, 0 | 0, 18, 0, 0, 0, 0 |
| 2, 5 | 81, 22, 0, 0, 0, 0 | 78, 29, 0, 0, 0, 33 |
| 2, 6 | 34, 2, 0, 0, 15, 0 | 36, 6, 0, 0, 0, 10 |
| 2, 7 | 17, 2, 0, 0, 0, 0 | 18, 0, 0, 0, 0, 0 |

---

# Too many edges on the doubles

## Counting the same edges from outside

### 432   Which edges to retain

Let N′ be N(d)/2 rounded up. At q = 30 take δ = 102, a = 0 and H equal to 705, 765 or 761 for i = 0, 1 or 2, adding 64 on S. At q = 48 take δ = 24, a = 12 and H equal to 66, 138 or 340, subtracting 46 on S.

For each column check the eleven vertex types and all 121 ordered pairs. The two inequalities are

> dh + 3b + u + δd ≤ zN(d) + c(6 − i) + rN′ + qg + H,

> qf + D(x,y) + D(y,x) ≤ B(x,y) + B(y,x) + q[i = j = 0] + a[x,y in S].

The vertex comparison gives B + 252δ ≤ D + qG + Σ H. Let M now count ordered edges on S. There are at most ten unordered blank edges by §35 since the maximum blank degree is three. The edge comparison gives qF/2 + D ≤ B + 10q + aM/2.

### 433   Nine are necessary

Section 423 gives F/2 − G ≥ 22. Thus 12q + 252δ ≤ Σ H + aM/2. Substitute the seven blanks, fourteen private vertices and thirteen doubles. The two columns respectively give

> 526 ≤ 64n,     46n ≤ 190 + 6M.

Now 9 ≤ n ≤ 13. All degrees on S in the ambient graph are seven. Section 221 gives 7M ≤ n(n + 19) ≤ 41n − 117, using (n − 9)(n − 13) ≤ 0. This forces 76n ≤ 628, contrary to n ≥ 9. Thus t ≤ 6. At 126 edges seven or more blanks now need at least 41 incidences by §272.

---

# Five blanks at 128 edges

## A four-mark vertex costs too much gain

### 434   The two blank edges

Take e = 128, t = 5, p = 23 and s = 40. The five full private groups cost at least six blank contacts apiece. Reserve five more contacts to the remaining row as in §61. The internal degree sum of the blanks is even, at least four and at most 40 − 30 − 5 = 5. Hence it is four.

Write w for the ordered sum of products of positive weights and R for the total positive weight seen from blanks, as in §358. Then F = w + 4 − 2R. The cancellation in §423 holds at any edge count since the residual degree terms cancel. This gives

> w ≥ 4 + 2R + 2G.

The six positive vertices have excess five. Write q for the number carrying four marks and b for the charge of §220. By §§306 and 364 at most two degrees are five and b ≥ 3 + 2q. The total deficit is sixteen. At most fourteen units lie on the six positive vertices. Section 307 therefore gives G ≥ 2b + 6 ≥ 12 + 4q.

### 435   Charging five neighbors

Suppose a vertex carries four marks. By §365 it has at most one positive neighbor and w ≤ 38. Its neighbors have at most two marks each and total deficit at least 93 + 40 − 128 = 5.

At each vertex put v = max(i − 2,0) + 2[i = 4]. By §238 we have g + 2[d = 5] ≥ 2v. On the five neighbors use the stronger comparison

> g + 2[d = 5] + 7[i = 2] ≥ 2v + 3(8 − d).

For i = 0,1 the gain covers the deficit term. For i = 2 use d ≥ 5, with the extra two units at five. Summing gives G + 4 + 7 ≥ 2(5 + 2q) + 15. Thus G ≥ 18, requiring w ≥ 40.

---

# The matching forces short rows

## Restoring the lost edge rules out equality

### 436   Three positive entries per row

There are five triples and a double. Section 366 gives w ≤ 36. Hence §434 forces R ≤ 4. By §360 the triples induce a matching. Let M be their internal degree sum and j the number adjacent to the double. The double misses an end of every matching edge. Thus M ≤ 4 and 2j + M ≤ 10. Now

> 28 ≤ w = 4(M + j) ≤ 28.

Equality forces M = 4 and j = 3. An independent set of triples takes at most one end from each of the two edges and possibly the isolated triple. An independent set containing the double must miss its three neighbors among the six positive vertices. Either way a row has at most three positive entries, along with at most four private entries.

Section 164 now restores every pair without losing an edge, raising the lower bound on w by two to 30. This contradiction excludes (5,23,40) at 128 edges.

### 437   Remaining long rows

At forty incidences remove (6,19,40) and (7,14,40) at 126 edges and (5,23,40) at 128 edges. This leaves 401, 392, 309, 201 and 94 combinations at 126 through 130 edges, totaling 1,397 in source. With §§263–264 the total is 1,391. These are necessary conditions only. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Five blanks at 39 incidences

## What the degrees on the support cost

### 438   Two lower bounds on the weight

In the long test let e ≤ 128, t = 5 and s = 39. Sections 272 and 314 leave p = 20 or 21. Use the notation of §308 and let S be the sum of ambient degrees on the positive support U. Put u = |U| = 29 − p. The total positive weight is ten. We have x ≤ 10, R + G ≥ 5 + 2q and P ≥ p + 12 by counting at least p − 18 full groups as in §188. Thus

> w ≥ 38 + 4q,     w ≥ p + 15 + 2q + G,     G ≥ 3(8(34 − u) − 2e + S).

The last bound counts the deficit outside U by §307. At p = 21 a four-mark vertex has at most two positive neighbors by §365, forcing 2w ≤ 49 + 24. At p = 20 the nine positive vertices share just one unit above weight one. Thus all positive labels are doubles or triples. Put h(v) = d(v) − 5. By §§189 and 391 two distinct vertices have at most the sum of their h values in common neighbors.

### 439   Two nonadjacent triples

Take p = 21. There are two triples with h values i,j in {0,1}, so q = i + j. Their neighborhoods B,C among the six doubles D are independent. Put a = |B|, b = |C|, z = 6 − |B ∪ C| and let M be twice the edges on D. For nonadjacent triples w = 4(a + b) + M, with M ≤ 18 and a + b + z ≤ 6 + q.

A double in both sides sees only the z untouched doubles within D. Its deletion gives M ≤ 12 + 2z, too small. Hence a + b ≤ 6. If M < 18 then q = 0 and a + b = 6. Each vertex outside B in D sees at most two in B by the common-neighbor bound with the first triple. Likewise for C. Thus M ≤ 2(6 − a) + 2(6 − b) = 12, again too small.

At M = 18 deletion gives minimum degree three on D. Thus 3a ≤ (6 − a)(2 + i), giving a ≤ 2 + i. Similarly b ≤ 2 + j, whereas a + b ≥ 5 + q.

---

# Two adjacent triples

## Count common neighbors at both ends

### 440   Exactly four doubles meet the triples

Keep p = 21. Write H for the sum of h over D. Then S = 40 + q + H, so §438 gives w ≥ 12 + 5q + 3H. For adjacent triples §282 gives 2(a + b) + 6 + 21 ≤ 36 since the labels are complementary. The sides are disjoint. Thus

> a + b ≤ 4,     w = 4(a + b + 2) + M.

Unless a + b = 4 and q = 0, the first bound of §438 forces M = 18 and w = 38 + 4q. Then H ≤ 8. But every degree on D is three by deletion and the degree sum. The 36 ordered walks of length two with distinct ends have nonadjacent ends. Each endpoint has only two possible other ends. Section 189 therefore gives 36 ≤ 4H.

### 441   The two untouched doubles

Let Z be the two doubles outside B and C. Write J,K for the sums of h on B ∪ C and Z. Let E count edges between B and C, F edges from Z to their union and N twice the edges on Z. Then

> 14 ≤ M = N + 2E + 2F,     3(J + K) ≤ 12 + M.

Each member of B shares its triple with the opposite triple, in addition to any neighbors in C. Counting both ways gives J ≥ 4 + 2E. A member of Z sees at most its h value in each side, so F ≤ 2K. Together these imply 8E ≤ 2N + F. If N = 2 then F ≤ 4 by triangle freedom, forcing M ≤ 12. If N = 0 and E > 0 then F ≤ 6, impossible.

Hence M = 2F and F ≥ 7. The number of edges from Z to either side is at most one plus the sum of h on that side. For size at most one or at least three use h ≥ 1 on the side and at most four contacts. For size two, both vertices share their triple, and every contact beyond the first two costs another common neighbor. Thus F ≤ 2 + J. At F = 7 this gives J + K ≥ 9 and at F = 8 at least ten. Both contradict the displayed bound. This proves p = 20 whenever e ≤ 128, t = 5 and s = 39.

---

# One triple and eight doubles

## Equality leaves no deficit outside the support

### 442   The two ends of a contact

Take e = 127 and p = 20. Let i be h at the only triple, B its neighbors among the eight doubles D, and Z the other doubles. Put a = |B| and z = 8 − a. Write H,J for the sums of h over D,B respectively. Write M,N for twice the edges on D,Z respectively and F for edges between B and Z. Since S ≥ 45 + i + H, §438 gives

> 38 + 4i ≤ w = 4a + M,     8 + 5i + 3H ≤ w.

Section 311 applied to eight doubles gives 6M + 256 ≤ 216 + 4(40 + H). Also M = N + 2F and 2N ≤ z². Count common neighbors with the triple at each vertex of Z. Then count ordered walks between distinct members of B via the triple or Z. A vertex seeing n members supplies n(n − 1) ≥ 2n − 2 walks. Hence

> F ≤ (2 + i)z,     F + J ≤ H + iz,     a(a − 1) + 2F ≤ 2z + 2(a − 1)J.

### 443   Three numerical possibilities

For i = 0,1 and 0 ≤ a ≤ 5 + i, try 0 ≤ N ≤ z²/2 and 0 ≤ F ≤ (2 + i)z. Keep the two bounds on w with 6M ≤ 120 + 4H and try 0 ≤ J ≤ H in the last two tests. The remaining tuples (i,a,M,N,F,J,H) are

> (0,3,26,12,7,3,10),   (0,4,22,8,7,3,10),   (1,4,26,8,9,4,9).

In each case w = 38 + 4i. Thus R + G ≤ 5 + 2i. If the deficit off U is positive, §307 gives G ≥ 3 + 2i. Then R ≤ 2 and some blank misses U. Its neighbors need at least two units of deficit by §417, forcing G ≥ 6 + 2i. Hence all 25 vertices outside U have degree eight. This gives S = 54, but every tuple has i + H = 10. Thus at 127 edges five or more blanks require forty incidences, using §§166 and 304 for six or more.

---

# Six blanks at 127 edges

## Where four units of deficit can occur

### 444   The triple matching

Take t = 6, p = 21, e = 127. Sections 304, 366 and 419 give s ≥ 42. If there are r four-mark vertices, §228 gives 5r + s − 42 ≤ 46 − s. Thus r = 0. The seven positive vertices carry at most 21 marks, forcing s = 42 and seven triples T. They induce a matching with possible isolated vertices by §416.

Let B be the free blanks of §412 and O the others. Then |O| ≥ 4. The four spare units of §368 all lie off T by §417, whose two disjoint neighborhoods need only the absence of positive neighbors. Every member of O sees at least two units. An isolated triple sees at least four units. Every other triple sees at least two. The two ends of a matching edge therefore split the four units equally.

### 445   A vertex carrying two units

Each vertex carrying units sees all isolated triples and one end of each edge, hence at least four triples. There is an isolated triple since seven is odd, so these vertices are independent.

Suppose four vertices carry one unit each. They have total degree 28. At least sixteen contacts go to T and at least 2|O| to O. Outside the union of these three sets at least

> 34 − (4 + 7 + |O|) − (28 − 16 − 2|O|) = 11 + |O|

vertices miss all four. This is at least fifteen, whereas independence cap four permits at most thirteen. Thus some vertex y carries at least two units. It has degree at most six, leaving at most two neighbors in O. A member of O missing y needs two units, so y carries exactly two and that member sees every other vertex carrying units.

---

# Two vertices of degree six

## Coverage forces edges among the blanks

### 446   The remaining two units

If the remaining units lie at distinct vertices, both vertices must see the same end of each matching edge, opposite the end seen by y. They share at least four triples and the member of O found in §445. Two vertices of degree seven can share at most four neighbors by §189.

Thus a second vertex carries both units. The two vertices have degree six. Together they see all of T and O. Each must see exactly four triples and two members of O. They share a single triple, their neighbors in O are disjoint and |O| = 4. These lists exhaust both neighborhoods. The two members of B are adjacent by §415, so neither can be a vertex carrying units.

### 447   The cost of the three small groups

A blank and any distinct nonneighbor have a common neighbor by coverage. Each member of O misses one of the two vertices carrying units. It cannot see a triple, so it needs a neighbor in O. Thus the internal degree sum on O is at least four. The edge in B gives two more.

Use x for the degree sum on all six blanks. By §412 the three small group costs total at most 22 − x. Each is at least four. If x > 6, parity gives x ≥ 8 and one group costs four. By §413 both free blanks then miss it and have internal degree at least two. This requires two edges to O, hence x ≥ 10. Now all three costs are four. Both free blanks miss all three groups, requiring at least 10 + 12 + 2 + 2 places against the 24 in §412.

---

# The last blank contacts

## Three contacts are necessary and only two fit

### 448   A contradiction at the matching

We have x = 6 with no edge between B and O. Each free blank misses both vertices carrying units. Coverage against each must use a triple. If the free blanks together see only two triples counting multiplicity, each must see the unique shared triple. This is impossible since they are adjacent.

Thus at least three contacts go to T. The three full groups require at least 24 contacts and the three small ones at least fifteen by §320. Since 6 + 3 + 24 + 15 = 48, every small group costs five. Each misses both free blanks by §413, since a missed blank must be free and has internal degree one. Section 412 now requires 6 + 15 + 2 + 2 ≤ 24. This contradiction excludes 21 private vertices at six blanks and 127 edges for every incidence count.

### 449   Remaining tests

Remove (5,20,39), (5,21,39) and (6,21,42) at 127 edges and (5,21,39) at 128 edges. The long test now lists 401, 389, 308, 201 and 94 combinations at 126 through 130 edges. The total is 1,393 in source or 1,387 with §§263–264. At 128 edges the list still permits (5,20,39) and (6,21,41). These are necessary conditions only. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Five blanks at 128 edges

## Delete the triple before counting common neighbors

### 450   Eleven choices of edge counts

Take e = 128 and (t,p,s) = (5,20,39). Keep the notation of §442, call the triple x and put K = H − J. The deficit off U is now S − 56. Section 438 gives

> w = 4a + M ≥ max(38 + 4i, 2 + 5i + 3H).

Repeat §443 with this change, taking N even and K ≤ 2z. Trying J after both weight bounds and 6M ≤ 120 + 4H gives 706 comparisons. The 33 remaining tuples (i,a,M,N,F,J,H) have eleven distinct choices of (i,a,N,F). Write f(v) for the number of neighbors of v in B, for v in Z. Thus f(v) ≤ h(v) + i.

### 451   A cycle on four doubles

Seventeen tuples have i = 0, z = 4 or 5 and N ≥ 2z. In each,

> F > a(z − 3),     2K + 2z < 2F + N + 4.

Some member of B sees an independent set I of size z − 2 in Z. The two remaining vertices in Z are nonadjacent, since otherwise there are at most 1 + |I| edges. They share at least r = N/2 − |I| ≥ 2 neighbors in I.

Delete x and its neighbors. The remaining 28 vertices include Z and have independence cap seven. Deleting two nonadjacent vertices and their neighbors leaves at most seventeen by independence cap five. Thus a nonadjacent pair with c common neighbors has degree sum at least 9 + c. On Z the remaining degrees are at most 5 + h(v) − f(v). Apply the bound first to the pair outside I and then to two of their common neighbors in I. In the sum of h − f they give at least r − 1 and one respectively. All other terms are nonnegative. Thus K ≥ F + r, impossible.

---

# The path and the stars

## Count the common neighbors on the other side

### 452   Two complementary pairs

The last tuple with i = 0 has a = z = 4, N = 6, F = 8 and J = 4. Each vertex of Z sees two in B. Since N > z there is a path of length two in Z. Its ends see the same pair in B, complementary to the pair seen by the middle vertex. The first pair shares x and the two ends, the second x and the middle vertex. Section 391 gives J ≥ 3 + 2.

### 453   When the triple has degree six

The fifteen tuples with i = 1 have z = 3 twice and z = 4 thirteen times. In each F ≥ 9, F > a(z − 2) and N ≥ 2(z − 1). Some member of B sees z − 1 independent vertices in Z, forcing a star with N = 2(z − 1). At z = 3 the center and one leaf see at most five members of B between them, the other leaf at most three.

At z = 4 the tuples with N = 6 give F ≥ 10 and J ≤ 5. If the center sees d in B, each leaf sees at most min(3,4 − d). Thus d = 1 and all leaves see the same three. Each pair among the three shares x and the three leaves. Summing §391 gives 2J ≥ 12. This completes the exclusion. By §§166, 304 and 441 five or more blanks at 128 edges require at least forty incidences.

The check eight128.py tries the eleven choices with all labeled triangle-free graphs on Z, giving 155 cases. It lists 754 ways for members of B to see independent sets with total F and f(v) ≤ 2 + i. Of 29,124 assignments on B tested against §391, the passing ones give 7,404 extensions to Z with the required sums and f(v) ≤ h(v) + i. All fail the pair test of §451 after deleting x and its neighbors.

---

# Six blanks exclude a double

## A restriction on shared private neighbors

### 454   Two independence bounds

Suppose t = 6 and p = 21. We show that no vertex d carries exactly two marks a,b. Write A,B for their private groups. Call d silent if it misses every blank. By §35 any independent three blanks see at least two distinct vertices of each small group and at least three of each full group. Otherwise adjoining two missed members gives an independent five.

The blanks missed by d together with A and B also have independence cap four, by adjoining d in §35. Thus if a blank sees both r in A and w in B, any independent three blanks missed by d must see r or w. Indeed r,w are nonadjacent by triangle freedom.

As in §§412–415, any free blank forces an adjacent free pair. With three blank edges some small group then costs five and misses an edge. With more edges some group costs four and misses two adjacent blanks of degree at least two. Five edges would force all three groups to cost four and miss the same two free blanks, requiring 10 + 12 + 2 + 2 ≤ 24 in §412. With no free blank every group meets every blank and at most three edges fit. No blank is isolated by §414.

### 455   A matching with two free blanks

With three edges the blanks form a matching. If two are free, the small groups cost at most sixteen in all and each costs at least five. All three cannot cost five, since both free blanks would miss all three, violating §412. Thus the costs are 5,5,6 and each free blank has one place left.

A silent d requires two small groups costing at least twelve together by §§60 and 63. If d meets a blank, the two missed groups of cost five must give its marks. The other free blank is then isolated among the five missed blanks and A,B. Removing it leaves ten vertices of independence cap three, impossible.

---

# Three colors on six blanks

## The matching and the path

### 456   A matching with no free blank

All six blanks now meet every small group exactly once, since the three full groups need 24 contacts. Both A and B are small by §63. Color each blank by its neighbor in A, and separately in B. Adjacent blanks have different colors in each group. No independent three have the same color by §454.

Name the blank edges xf, yl and uv. Applying §454 at u to the triple f,l,v shows, up to symmetry, that f,u have the same A color. They then force f,v to have the same B color. Indeed at f try the triples x,l,v and x,y,v. Both miss its A neighbor. Its B neighbor misses x and cannot see both l and y, so it must see v.

Apply the same rule at v to this B color shared with f. Now v,x share an A color. Thus y,l avoid both A colors used by f,u and v,x, leaving just one for this edge.

### 457   A path and a separate edge

With four edges there are two adjacent free blanks x,y of degree two and four of degree one. Write f,x,y,l for the path and uv for the other edge. Each blank meets the full groups at most four times. At a leaf reserve one place for its blank neighbor and three for the small groups. At a center reserve two for blank neighbors and one free place, plus either a small group contact or a second free place by §412.

Thus each blank meets the full groups four times and each full group costs eight. Each leaf meets every small group exactly once. Each center has at most one contact in all with the small groups.

---

# The separate edge

## Both ends must share a private neighbor with a path leaf

### 458   The full groups

In each full group four blanks have distinct single contacts and two have two each by §35. For a blank seeing two members, the blanks seeing just one of these apiece must be adjacent. Otherwise the three blanks violate §454.

If f has two contacts, those single contacts occur at y,l or u,v since f is adjacent to x. In the latter case the other blank with two contacts must also repeat u,v, since no edge on x,y,l avoids both that blank and its neighbors. The two blanks with two contacts and u then violate §454. Hence f,l together see at most two members. Each of u,v sees a member they miss.

Thus u shares a neighbor with f or l in a small group among A,B. Otherwise choose neighbors of u in both groups missed by f,l. Both miss v, violating §454. The same holds for v.

### 459   The two centers

Sharing at f,u in a small group forces y to meet that group by §454. Sharing at l,u forces x to do so. If d sees x, then x misses each small group among A,B. Indeed if x has a small group contact it has just one place left, so d must supply both other small marks. Hence u,v must both share at f, in different groups. This requires two small group contacts at y.

Thus d is silent, so A,B are small. Suppose f,u share in A. Then y meets A and misses B. At f the triple l,x,v misses its A neighbor. Its B neighbor misses x and cannot see v since that would force y to meet B. Hence f,l share in B. Now v cannot share there, so l,v share in A. The adjacent centers both need the third member of A by triangle freedom and §454 applied to f,y,u and l,x,v. This contradiction excludes d. In particular 41 incidences are impossible since the seven positive vertices must carry at least 21 marks.

---

# The six-blank limit

## A parity obstruction on seven triples

### 460   At most twenty private vertices

For 126 ≤ e ≤ 130 a passing layer with six blanks has p ≤ 21 by §56. At equality §§454–459 leave seven vertices with at least three marks each. Write r for the number of four-mark labels. Then s = 42 + r. The deficit bound of §228 gives

> r(264 − 2e) + 4e + 4(75 + r) ≤ 816.

Already r = 1 requires 568 + 2e ≤ 816. Thus all seven are triples. At 126 edges §325 requires at least six edges among them, while §416 allows only a matching. At 127 edges §448 applies. At 128 or more edges every triple sees another by §371. Each sees at most one by §416, giving odd degree sum seven. Hence p ≤ 20 throughout the interval, independently of the incidence count.

### 461   Return to five blanks

Now take (t,p,s) = (5,21,39) in the long test. Use P,R,G,q,w from §§307–308. Put C = P + R and let δ be the deficit off the eight positive vertices. We have C ≥ 33 since P ≥ p + 12. The second weight inequality of §308 uses only s = 39 and the blank degree bound, so it still gives

> w ≥ C − 2 + 2G ≥ C − 2 + 4q + 6δ.

A four-mark label costs three in q and forces w ≤ 36 as in §438, impossible. Thus there are two triples x,y and six doubles D. We prove w < C + 2 + 4q. This will force δ = 0. Suppose to the contrary that w ≥ C + 2 + 4q. Since w is even we have w ≥ 36 + 4q.

---

# Two triples and six doubles

## What fits on three marks

### 462   Two costs at the blanks

For the label of a triple let g count private vertices on its marks and k count doubles in D with both marks there. Each of the three rows has at most six entries supported on these marks by §35. Counting as in §282 gives g + 2k ≤ 15 after reserving three places for the triple. We claim g + k ≤ 12 if C ≤ 36.

Otherwise g ≥ 11, so at least two of the three private groups are full. Some triple with these marks must see a blank. Indeed, if all its copies miss the blanks, then the five blanks, the g private vertices and the k doubles admit no independent six by adjoining a copy in §35. This gives at most seventeen vertices, too few. A contact adds one to P above the baseline on each full group there, since each already needs six private contacts. It also adds two to R. Hence C ≥ 33 + 2 + 2.

If C ≤ 34 all six doubles have distinct labels. A repeated label has at least five private vertices on its two marks, since the other four have at most sixteen. By §182 its copies together need at least 5 + 5 − 8 = 2 contacts with blanks.

### 463   Nonadjacent triples

Write B,E for the neighborhoods in D of x,y, of sizes a,b. Let i,j be the degrees of x,y above five, so q = i + j. Write M for twice the edges in D. If x,y are nonadjacent, §439 gives w = 4(a + b) + M < 38 + 4q. Thus w = 36 + 4q and C ≤ 34.

Put z = 6 − |B ∪ E|. Since |B ∩ E| ≤ q we have M ≥ 12 + 4z. If z = 0, all edges cross from B to D outside B. At least two vertices there see two or more in B, since otherwise at most a + (6 − a) − 1 edges fit. Each such vertex must use two marks of x, since two distinct labels in B cover the three opposite marks. Both vertices belong to E, so their labels together force y complementary to x. Now the two slot bounds give 21 + 2 · 6 ≤ 30.

---

# The doubles missed by both triples

## When the two sides are complementary

### 464   A matching on four vertices

If z > 0 in §463, a common neighbor would see only the z missed vertices in D and deletion gives M ≤ 12 + 2z. Thus B,E are disjoint. Then M = 12 + 4(z + q) ≤ 18 forces z = 1, q = 0 and M ≥ 16. Say a ≥ 3. Each vertex outside B in D sees at most two in B by §391. At most two edges fit among those outside, so all three must see two in B. Their labels fit the three marks of x, making them independent, impossible.

Hence x,y are adjacent and their labels complementary. Now w = 4(a + b + 2) + M. Write k,l for the two counts of fitting doubles. Then a + b ≤ k + l ≤ 4 by §462 since the private counts add to 21. At a + b = 4 we need C ≥ 37, forcing q = 0 and M ≥ 16. Every fitting double lies in S = B ∪ E. At least one side has g ≥ 11. Its fitting doubles are distinct in label, since a repeated pair permits at most six private vertices on its marks by §282. Thus each vertex outside S sees at most one on this side and at most two on the other.

Each vertex of S sees at most one within S by §391, since it already shares its triple with the opposite triple. If the other two doubles are adjacent, they have at most four contacts into S together, giving M ≤ 14. Otherwise a double seeing n ≤ 3 in S leaves at most 4 − n edges there. Thus twice the edges on S plus 4n is at most fourteen. Average over the two doubles to get M ≤ 14 again.

### 465   Three contacts

We are left with a + b = 3, q = 0 and M = 16 or 18. Say a ≥ 2. At M = 16 we have C ≤ 34. The labels of two members of B intersect. We show in §466 that they have two common neighbors in D. Both labels there fit the marks of x. Thus k + l ≥ 4, contradicting §462.

---

# Eight or nine edges on six doubles

## A restriction on the two remaining layers

### 466   The last graph cases

At M = 16 remove the two members of B. If they have one common neighbor, let u count the four remaining vertices missed by both. The two removed vertices send 5 − u edges to the four. Their common neighbor sees at most u of the four, with at most two edges among the other three. This gives at most seven edges. With no common neighbor equality requires two neighbors each and all four edges between the neighborhoods. Each neighborhood uses at least three marks by distinctness. These sets of marks are disjoint, hence exhaustive, forcing the original two labels disjoint as well.

At M = 18 every double has degree at least three within D by deletion. Thus 3a ≤ 2(6 − a) by §391, so a = 2 and b = 1. Inside B ∪ E there is at most one edge as in §464. An edge would require its ends to see at least two each among the other three doubles, impossible. Thus all nine edges cross. A label in B and one in E use four marks, leaving only two for the three opposite doubles. Section 282 permits at most four private vertices on this pair, against at least five. This proves §461.

### 467   Remaining tests

Remove (5,20,39) at 128 edges and (6,21,41) at 128 and 129. The counts at 126 through 130 edges are 401, 389, 306, 200 and 94, totaling 1,390 in source or 1,384 with §§263–264. The lists still allow (5,21,39) at 129 and 130, now with degree eight on all 26 blanks and private vertices. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Beyond the second neighborhood

## Two triples, six doubles and 26 vertices of degree eight

### 468   The weight still needed

Return to (t,p,s) = (5,21,39) in the long test at e ≤ 130. Keep x,y,D,B,E,a,b,M,q,C from §§461–466, now using the conclusion δ = 0. Let ε indicate adjacency of x and y. Since C ≥ 33 and the weight is even,

> w = 4(a + b + 2ε) + M ≥ C − 2 + 4q,     w ≥ 32 + 4q.

At w = 32 + 4q we have C ≤ 34 and distinct double labels by §462. We always have M ≤ 18. Deleting a double of degree r in D gives M ≤ 12 + 2r by triangle freedom.

### 469   Counting again at degree five

At a vertex of degree five in Q let N be its neighborhood and S the sum of the five neighbor degrees. The 28 remaining vertices span e − S ≥ 93 edges. They send S − 5 edges into N. Say f have no neighbor there and call them distant. For each member of N at most four vertices see just that member, since with the other four members they form an independent set.

> 56 ≤ S − 5 + 20 + 2f,     S ≤ e − 93 ≤ 37.

Thus f ≥ 2. At equality S = 37 and all five groups of four are full. A distant vertex has degree at most seven since all its neighbors are among the 28, where the independence number is at most seven. Hence it belongs to D or is a triple.

---

# Adjacent triples

## Using every place at the other end

### 470   Equal degrees

Suppose x,y are adjacent. The sides B,E are disjoint. Put h = a + b and let Z consist of the 6 − h doubles on neither side. The triples have complementary labels. By §462 at most four doubles fit entirely on one side or the other, at most three if C ≤ 36. In particular h ≤ 4. Two sixes need h = 4 by §468, then w ≥ 37 − 2 + 8 = 43 against w ≤ 42.

Two fives need h ≥ 2. For either triple with nonempty side, S ≤ 36 since the other triple costs three degrees and a double at least one. Thus at least three distant doubles lie in Z and miss the entire side. Hence h ≤ 3. The h vertices see at most h(3 − h) edges to Z. Inside the two parts of sizes h and 6 − h, triangle freedom allows at most five edges together at h = 2 and four at h = 3. Thus 4h + M ≤ 22, too few.

### 471   A five and a six

Let x have degree five and y six. We need h ≥ 3 and M ≥ 16 by §468, using C ≥ 37 at h = 4. Pick u in B, since otherwise S at x is 38. Its degree in D is at least two. If f ≥ 3 it sees at most b + |Z| − 3 = 3 − a in D, and |Z| ≥ 3. If f = 2 then S = 37 forces a = 1. Besides x, four neighbors of y see just y in N. A neighbor of u in E sees both y and u. Thus u sees at most one in E and |Z| − 2 in Z.

---

# Separated triples

## When the two degrees agree

### 472   Four crossing edges

Both alternatives in §471 force h = 3, a = 1, b = 2 and M = 16 by deletion. Thus w = 36 and the labels are distinct on D. The two members of E use intersecting pairs on the marks of x. By §466 they have two common neighbors in D whose labels must fit y. This gives four fitting doubles against §462.

Now let x,y be nonadjacent fives. Their neighborhoods are disjoint by §391. Outside both closed neighborhoods the 22 vertices have degree sum at least

> 2e − 10 − 2(e − 93) = 176.

Thus all have degree eight. In particular B,E partition D. Each side contains an isolated vertex of D by §469 at the opposite triple, since at most one distant vertex can be the other triple. No double sees more than two across by §391. We need M ≥ 8. Hence both sides have size three and exactly four edges cross. The labels are distinct by §468. Two vertices in E each see two in B, so their labels fit x. Together they exhaust its marks and force y complementary to x. All six doubles then fit, impossible.

### 473   Two sixes with a common double

Let x,y be nonadjacent sixes. Put c = |B ∩ E| ≤ 2 and z = 6 + c − a − b. A shared vertex sees only the z missed doubles within D. At c = 1 deletion gives M ≤ 12 + 2z, so 40 ≤ w ≤ 40 − 2z. Distinct pairs allow at most three per side, against a + b = 7. At c = 2 deleting both gives M ≤ 8 + 4z, so w = 40 again. Two distinct shared pairs force identical triple labels. Hence |B ∪ E| ≤ 3, requiring M ≥ 20.

---

# Covering the doubles

## A complete bipartite graph and a small side

### 474   Two sixes without overlap

If c = 0 then w ≥ 40 forces B,E to cover D and M = 16 or 18. At M = 16 the labels are distinct. Here and below a cover with distinct labels and M ≥ 12 is impossible by the crossing argument of §463.

At M = 18 every double sees at least three in D. Thus B,E have size three and all nine edges cross. No pair occurs three times, since the pair has at least five private vertices on its marks and only ten places by §35. Hence each side exhausts the three marks outside its triple. The two sets of marks are disjoint, again forcing complementary triples with all six doubles fitting.

### 475   A five and a six without an edge

Let x be the five. Now c ≤ 1. Each side has size at most four by §282 since at least nine private vertices use its three available marks. A side of four gives M ≤ 12. Indeed the two remaining doubles send at most four edges to it together if adjacent, otherwise at most three each by §391.

Among the 6 − a doubles outside B at least one is distant from x by §469. If c = 1 at least two are distant since y shares a neighbor with x. Each other double outside B sees at most two in B. Counting also the edges outside B by triangle freedom gives

> a = 4 implies M ≤ 6,     a = 3 implies M ≤ 12 − 4c.

---

# The last mixed degrees

## Two neighbors on one side and three on the other

### 476   Nine edges

We need w ≥ 36. At a = 4 we have a + b ≤ 7 and M ≤ 6, too few. At b = 4 we have M ≤ 12, or M ≤ 8 if a = 3 since then c = 1. Thus w ≤ 36, forcing distinct pairs on a side of four, impossible. At a = 3 this leaves only b = 3, c = 0 and M = 12, a distinct cover excluded in §474.

Hence a = 2, b = 3 and M = 16 or 18. Pick v in B outside E since c ≤ 1. At M = 18 all edges between E and its complement in D are present by deletion. Thus B misses E by independence. Both members of B share three neighbors with y, forcing degree seven by §391. At x this gives S = 38, impossible.

### 477   Eight edges

At M = 16 the double labels are distinct. Each pair of members of E uses intersecting labels and has two common neighbors in D by §466. If some double outside E sees at most one in E, both other outsiders see all of E. The first needs degree at least two in D. Hence it meets one of the others, misses E by triangle freedom and meets both others. These two now share four neighbors in D. Their own pairs use at least three marks, leaving at most three distinct pairs for the four.

Thus each outsider sees at least two in E and its label fits y. If B met E, the common member and v would have disjoint labels inside the three marks outside x. Hence both B labels fit y. They exhaust its marks and force complementary triples. Five fitting doubles contradict §462.

---

# Five blanks at 39 incidences

## Only two label inventories remain in the sparse interval

### 478   The private count

Sections 468–477 exclude (5,21,39) through 130 edges. At 39 incidences and at least five blanks, §§305 and 315 leave five blanks and 19 to 22 private vertices. Sections 390–394 exclude 22. The floors at 126 through 128 leave just 129 and 130 edges.

Give every vertex beyond the blanks and private vertices two marks. This leaves 39 − p − 2(29 − p) = p − 19 marks to distribute. Thus p = 19 leaves ten doubles. At p = 20 there are eight doubles and one triple. Neither inventory admits a four-mark label.

### 479   Remaining tests

Remove one combination at each of 129 and 130 edges. The lists at 126 through 130 now have 401, 389, 306, 199 and 93 combinations, totaling 1,388 in source or 1,382 with §§263–264. These are necessary conditions only. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Five blanks at the endpoint

## The case with no spare degree

### 480   Two triples at 131 edges

Consider (t,p,s) = (5,21,39) at e = 131. Section 461 leaves six doubles and two triples. The sum of the degree caps is

> 26 · 8 + 6 · 7 + 2 · 6 = 262 = 2e.

Both triples therefore have degree six. This matters because the bound e ≤ 130 in §469 was needed only at a vertex of degree five. The weight bound of §468 follows from §461 throughout this range. Here q = 2, so w ≥ 40.

For adjacent triples §470 uses the complementary labels and the bound on contacts, without a deletion at degree five. For nonadjacent triples §§473–474 exclude both a shared double and disjoint sides. This replaces the external exclusion of p = 21 in §183.

### 481   The entire range at 39 incidences

When t ≥ 5 and s = 39, §305 gives t = 5. The degree budget 2e + s + t ≤ 306 gives e ≤ 131. Section 478 now applies with §480 at the new endpoint. The possibilities are e = 129, 130 or 131, with either ten doubles and 19 private vertices or eight doubles, one triple and 20 private vertices.

These are necessary conditions in the source. The second inventory at 131 edges is excluded separately by the external search of §§192–195.

---

# Two vertices of degree five

## Where the eighteen units of deficit can lie

### 482   The low vertices at 127 edges

Let K consist of the vertices of Q of degree less than eight. We use only the residual graph in §§482–484. Set e = 127. Write D(v) = 8 − d(v), so the total deficit is eighteen. By §229 the sum of D over the neighbors of a vertex of degree d is at least 8d plus the deletion floor minus 127.

> d = 5, 6, 7, 8    gives at least    6, 4, 3, 2.

A vertex of degree at most six must therefore have at least two neighbors in K, since each contributes at most three. At a five the neighbor sum S in §469 is at most 34. Thus at least four vertices are distant from that five, since 61 ≤ 34 + 20 + 2f for the distant count f. All four belong to K.

### 483   Nonadjacent fives

Let x,y have degree five. By §306 these are the only fives. Their sets B,E of neighbors in K are disjoint. If x and y are nonadjacent, B and E use at least six units each, and x and y use the remaining six. Thus they account for all of K.

At least three vertices distant from y lie in B, since only x could be elsewhere. Each sees just x in K by triangle freedom and distance from y. Hence each has degree seven. All other members of B have deficit at most two. This gives 6 ≤ 2|B| − 3, so |B| = 5. Likewise |E| = 5 and |K| = 12.

---

# Charging the low vertices

## Two bounds for the same gain

### 484   Adjacent fives

Now y belongs to B and x to E. Either side needs at least three members to supply six units, since only the other five can supply three. The four vertices distant from x lie outside both sides, since y is adjacent to x.

Suppose |K| ≤ 10. Then each side has size three and all remaining low vertices are distant from x. Take v in B other than y. If v has degree six, it needs another low neighbor z besides x. This z cannot be in B by triangle freedom. It cannot be distant from x because of v. But z in E gives v and y two common neighbors x,z, whereas §391 allows only 6 + 5 − 10 = 1.

Thus B supplies at most 3 + 1 + 1 = 5. This contradiction and §483 show that |K| ≤ 10 permits at most one five.

### 485   A gain of at least eleven

Take (t,p,s) = (4,23,39) at 127 edges. Write g for the vertex gain of §238 and G for its sum. Let i denote label size, b the indicator of a blank, j of a private vertex and u of a label of size at least two. For 5 ≤ d ≤ 8 and i + d ≤ 9, substitution gives

> 3[d < 8] ≤ g + 3u,

> 20 + 2(i + 2b + j) ≤ g + 3d + 6u + 5[d = 5].

There are seven vertices with u = 1. Writing f for the number of fives and using total degree 254 gives G ≥ 3|K| − 21 and G ≥ 16 − 5f. If |K| ≥ 11 use the first. Otherwise f ≤ 1 and the second gives G ≥ 11.

---

# Five doubles and two triples

## The required weight exceeds the available weight

### 486   The lower bound and the quad

Keep (4,23,39) at 127 edges. Each blank meets each of the six rows. Thus P ≥ 24 and §308 gives

> w ≥ 40 − 52 + P + R + 2G ≥ 34.

The seven positive vertices have weight nine, leaving two units after assigning one to each. A four-mark vertex would leave six doubles. On its two missing marks there are at least 23 − 16 = 7 private vertices and ten places by §282. Each neighboring double needs two places, so at most one fits. The six doubles span at most nine edges, giving w ≤ 18 + 6 = 24.

### 487   The upper bound with two triples

The other possibility has two triples and five doubles. Let h count their edges to the doubles plus twice the edge between the triples if present. Write M for twice the edge count on the doubles. Triangle freedom gives M ≤ 12, so w = 4h + M ≥ 34 needs h ≥ 6.

Each triple has eighteen places on its missing marks, with at least eleven used by private vertices. Each positive neighbor needs at least two more. If the triples are adjacent their missing sets partition the marks, so 23 + 2h + 2 ≤ 36, impossible. Otherwise each must see exactly three doubles.

The sides share c = 1 or 2 doubles by §391. A shared double can meet only the c − 1 doubles on neither side. Deleting the shared doubles leaves at most four edges when c = 1 and two when c = 2. In either case there were at most four edges in all. This gives w ≤ 24 + 8 = 32, a contradiction.

---

# Four inventories at 127 edges

## The remaining possibilities at 39 incidences

### 488   At most one triple

At e = 127 and s = 39, §443 gives t ≤ 4. Since p ≤ 24 and 2t + p ≥ 29 we have t ≥ 3. At t = 4 the bound p ≤ 23 of §§347–348 improves to p ≤ 22 by §§482–487. Thus 2t + p is 29 or 30. After giving two marks to each of the 34 − t − p positive vertices at most one extra mark remains. In particular there is no quad.

| Blanks | Private | Doubles | Triples |
| 3 | 23 | 8 | 0 |
| 3 | 24 | 6 | 1 |
| 4 | 21 | 9 | 0 |
| 4 | 22 | 7 | 1 |

### 489   The four tests

The counts for 126 through 130 edges are now 401, 388, 306, 199 and 93. The total is 1,387 in source or 1,381 with §§263–264. The endpoint lists have 30 and three entries at 131 and 132 edges, or 28 and three with §§192–195. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# A missed triple costs two rows

## Seven triples and at least three doubles at 127 edges

### 490   Two paths outside the missed triple

Take e = 127, s + 2t + p = 75 and t + p ≤ 24. By §396 there are seven triples T, no larger labels and D = 27 − t − p ≥ 3 doubles. Suppose s ≥ 47 and a triple x has no neighbor in T. Write X for its label.

Section 401 supplies two blocks with centers a and b whose partitions cover every label except X. If X fits too, §317 gives s ≤ 44. Hence the blocks are disjoint from x. Each uses at least three triples, so each has just three. Each center sees two leaves with complementary label. Its own label occurs only once.

### 491   A pair in each center label

Write K and J for the labels of a and b. All doubles see x by §396, so their pairs avoid X. Each leaf needs two spare units. At most one of the four units can come from outside the doubles. Hence every leaf sees a double. The two marks of that double lie in the label of the corresponding center.

In particular both K and J contain at least two marks outside X. We show that two rows have length at most seven. Since the other four have length at most eight, this contradicts s ≥ 47.

---

# Where the two short rows occur

## The intersection of the center labels

### 492   At least two common marks

Take a mark r in K ∩ J. If r lies outside X, removing x leaves its row unchanged. The two partitions cover every remaining label. By §317 the length of the row is at most 9 − |K ∩ J|, hence at most seven.

If r lies in X, no double carries it. Neither of the two complementary leaf labels contains r. Only x, a, b and at most four private vertices can carry it. Thus every common mark has a short row in this case.

### 493   At most one common mark

The pair inside K from §491 contains a mark r outside J. Since r also lies outside X, apply §317 to the cell inside K and outside J, which has at least two marks. This gives a row of length at most seven. Interchanging K and J gives another such row for a mark in J outside K. The two marks are distinct.

This proves s ≤ 46 whenever a triple misses T under the hypotheses of §490. The same bound for a missed double follows from §397.

---

# Two disjoint pairs in the fork

## The case of 47 incidences

### 494   One pair crosses the center

With s ≥ 47 as in §490, every vertex carrying at least two marks meets T. By §398 the triples form a path on three vertices and two isolated edges. Write K for the center label. A double seeing a leaf has pair P inside K by §399.

Each end of an isolated edge needs a double neighbor. All doubles meeting the same end have equal pairs, since two pairs inside three marks overlap and §398 applies. Doubles meeting opposite ends have disjoint pairs. Every double sees one end. Thus there are just two pairs P and Q.

The pair Q cannot lie in K. Suppose it lies outside K. On each isolated edge the label containing P avoids Q, so its third mark lies outside K, since that label differs from K. Only one mark lies outside K and Q together. The two labels would agree, contradicting the distinct blocks. Thus Q has one mark on each side of K.

### 495   The remaining multiplicities

By §399 we have s ≤ 47 and by §374 four doubles are impossible in the fork. Thus D = 3, p = 20 and t = 4. Either P or Q occurs twice. With the center fixed and the two isolated edges ordered and oriented, the row checks allow 72 choices for each multiplicity. This restriction leaves the totals in §489 unchanged. At (3,22,47) there are only two doubles and the alternative of §403 remains. Lean is UNVERIFIED. All four formal tests and general Erdős #151 remain open.

---

# Six positive vertices at five blanks

## Degree five and the restoration gain

### 496   Two possible inventories

In the long test take (t,p,s) = (5,23,41) and e = 127 or 128. Let T be the triples, r their number and q the number of vertices carrying four marks. The six positive vertices carry eighteen marks, so r + 2q = 6 and there are q doubles. By §228 the triples and the four-mark vertices with their disjoint neighborhoods require

> 2r + (136 − e)q ≤ 272 − 2e.

Hence q ≤ 1. Use w, R and G as in §358. The blank degree sum inside the blanks is four by the reservation argument of §434. With one more incidence the lower bound there falls by 28. Thus

> 2(R + G) ≤ w + 24.

### 497   Which fives reduce the gain?

Set e = 127. Write f for the number of vertices of degree five, B for those among them carrying at least three marks and b for their number. In the notation of §485 put v = 2(i + 2[blank] + [private]) + 4[i = 4] and a = g + 2[vertex in B]. The fourteen possible pairs of label size i and degree d give

> 20 + v ≤ a + 3d + 6u + 3[d = 5],

> 3[d < 8] + v ≤ a + 3u + 4.

With K the vertices below degree eight these sum to G + 2b ≥ 30 + 4q − 3f and G + 2b ≥ 3|K| + 4q − 6. Use the second for |K| ≥ 11. Otherwise §484 gives f ≤ 1. Either way G + 2b ≥ 27 + 4q.

---

# Spare degrees at 127 edges

## The blanks separate the two weight bounds

### 498   Removing the four-mark vertex

Remove the four-mark vertex if present, leaving a set V of r triples and q doubles. The removed vertex can see only the double in V. This costs at most 6q in w. Since at most one double remains, the contribution inside V is four times the sum l of degrees in V over T.

On a triple edge the endpoint degrees in V sum to at most 3 + q by §§359–361, or 2 + q if R < 6. Thus 2l ≤ r(3 + q), or r(2 + q) in the latter case. When q = 0, l is even, so l ≤ 8 or 6 respectively. For q = 1 the same bounds follow from r = 4. Therefore

> w ≤ 32 + 6q,     and if R < 6 then w ≤ 24 + 6q.

### 499   Paying for two neighborhoods

By §306 we have b ≤ 2. If R ≥ 6, §§496–497 require w ≥ 34 + 8q, impossible. Suppose R < 6. Reserve two units of deficit per triple as in §368. The remaining spare totals 18 − 2r = 6 + 4q.

Each member of B needs six units of deficit on its neighbors by §482. It sees at most one triple by §360 or none if it carries four marks. Thus it needs at least four spare units. Two members have disjoint neighborhoods by §391. A four-mark vertex cannot be in either neighborhood, so its own three units remain outside. This would require 8 + 3q ≤ 6 + 4q.

Hence b ≤ 1. Now w ≥ 26 + 8q, again impossible. This excludes (5,23,41) at 127 edges.

---

# A four-mark vertex

## The full private groups at 39 incidences

### 500   Equality after one deletion

Temporarily take (t,p,s) = (4,24,39). The degree budget gives 2e ≤ 263, hence e ≤ 131. Suppose x carries four marks. The remaining positive vertices must be one triple and four doubles. By §309 we have w ≤ 24. Indeed only one double can meet x since its two missing marks have eight private vertices in ten places. Removing x leaves weight six and ordered weight at most eighteen.

Counting all six rows at each blank in §§165–166 as in §308 gives w ≥ 12 + 2G. The gain at x is six. Thus w = 24, x meets one double y, and every other gain vanishes. In particular the triple has degree five, like x, and every vertex outside the six positive vertices has degree eight.

### 501   Removing the neighbor as well

Write S for the sum of degrees on the neighbors of x. We have S ≤ 131 − 93 = 38. The private count at this center is at most twenty. As in §482, if f vertices are beyond distance two then 61 ≤ S + 20 + 2f, so f ≥ 2.

These distant vertices have degree at most seven and must be among the four positive vertices other than x and y. Neither meets y. Also y cannot meet the triple, since two vertices of degree five have no common neighbor. Thus y sees weight at most two among the four.

Deleting x then y costs at most six then four in w. The remaining weight is five, giving ordered weight at most twelve. Thus w ≤ 22, a contradiction. At (4,24,39) only three triples and three doubles remain. The external endpoint search of §§192–195 still applies to that inventory.

---

# One possible center at 128 edges

## Returning to five blanks and 41 incidences

### 502   Three contacts in one block

Resume §496 with e = 128. A center is a triple with at least two neighbors in T. Its label and the complementary label together occur at least three times. By §318 a block of k copies with both labels present needs at least 33 + 4k − 42 contacts from blanks to that block. Section 359 allows just three such contacts altogether.

Consequently the block has exactly three copies, one at the center and two on the other side. No second center lies in this block or in another one. Thus the internal degree sum M of T is at most r + 1. Since r and M are even we have M ≤ r.

### 503   A five cannot exhaust the spare

Let z denote the spare of §368, reserving two units of deficit per triple. A vertex x of degree five needs at least five units of deficit on its neighbors by §229. If n(x) counts its triple neighbors, the neighbors need at least 5 − 2n(x) spare units.

If all spare lies at x and its neighbors, every vertex y beyond distance two has zero spare and so do its neighbors. Yet y has degree at most seven. Thus y is a triple. Its neighbors owe at least three units of deficit by §368, so at least two must be triples. This makes y a center.

As in §501 the sum S is now at most 128 − 93 = 35, so at least three vertices lie beyond distance two. This contradicts §502. Hence some spare must remain outside the closed neighborhood of every five.

---

# Six triples form a matching

## The cost of the last possible center

### 504   The gain at 128 edges

A four-mark vertex has degree five, contributes three spare units and sees no triple. Its closed neighborhood needs at least eight units. But q = 1 would give r = 4 and total spare 16 − 2r = 8, contrary to §503.

Thus all six positive vertices are triples. The spare total is four. A triple of degree five pays one itself, so by §503 it must see at least two triples. Write b for the number of these fives. They are centers, hence b ≤ 1.

The triples spend 12 + b units of deficit. Summing their gains and charging at least three per missing degree elsewhere gives

> G ≥ 2(6 − b) + 3(4 − b) = 24 − 5b.

### 505   Restore every pair

Now w = 4M ≤ 24 by §502. Thus §496 requires R + G ≤ 24, so R ≤ 5b ≤ 5. A center costs at least six in R, since three contacts to triples are necessary. Hence b = 0 and there is no center.

This forces G ≥ 24, w = 24 and M = 6. The six triples have degree at most one in T, so they form three disjoint edges. Each row is independent. It takes at most three triples and at most four private vertices, giving length at most seven. As in §436 all fifteen pairs now permit restoration without the possible loss of one edge. This replaces 24 by 22 on the right in §496, a contradiction.

---

# Five blanks through 128 edges

## Two exclusions and the remaining tests

### 506   At most 22 private vertices

In the long test take five blanks, at most 128 edges and at most 41 incidences. There are at least 126 edges and at least forty incidences by the earlier bounds. At forty the private count is at most 22 by §§289, 367 and 436. At 41 the same conclusion follows from §§367, 499 and 505.

### 507   Remaining combinations

Sections 499 and 505 each remove (5,23,41). Section 501 restricts an inventory without changing the scalar lists. The counts below include the external exclusions of §§263–264 only in the last column.

| Edges | Source | With external exclusions |
| 126 | 401 | 400 |
| 127 | 387 | 385 |
| 128 | 305 | 303 |
| 129 | 199 | 198 |
| 130 | 93 | 93 |
| Total | 1,385 | 1,379 |

The endpoints retain 30 and three entries, or 28 and three with §§192–195. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# The cost of one double

## Five blanks and 23 private vertices

### 508   Two contacts suffice to force a matching

Let T consist of the triples, c count their contacts from blanks and n(x) count the neighbors of x in T. Suppose there is a double. If it meets a blank, §359 leaves c ≤ 2.

Otherwise let g be the combined size of its two private groups. The other four groups have at most sixteen vertices, so g ≥ 7. By §60 the internal degree sum of the blanks and their contacts with the two groups total at least 5(g − 4). The remaining groups cost at least 3(23 − g) − 24 by §320. Thus

> c ≤ 40 − 5(g − 4) − 3(23 − g) + 24 = 15 − 2g ≤ 1.

In either case §360 gives 33 + 4(n(x) + n(y)) ≤ 44 on every edge xy in T. Both ends have degree one in T.

### 509   One possible four-mark vertex

Take e = 129 and s = 40 in the long test. The six positive vertices have total weight eleven. If q carry four marks, then r = 5 − 2q are triples and 1 + q are doubles. Thus §508 applies. As in §496, 2r + 7q ≤ 14, giving q ≤ 1. By §434 the ordered weight satisfies

> w ≥ 4 + 2(R + G).

Suppose q = 1. The four-mark vertex sees at most one positive vertex by §365. Its five neighbors have total deficit at least four by §228. Summing the prices in §435 with at most two vertices of degree five gives G + 4 + 7 ≥ 2(5 + 2) + 12. Hence G ≥ 15.

---

# A bound after one deletion

## Weights and low degrees at 129 edges

### 510   Each double misses an end

Write M for the degree sum inside T. Each double sees at most one end of each matching edge. If it has j neighbors in T then M + 2j ≤ 2r.

In §509 with q = 1, deleting the four-mark vertex costs at most six in w. Three triples and two doubles remain. For their two contact counts j and k we have M + j + k ≤ 6. Thus w ≤ 6 + 4(M + j + k) + 2 ≤ 32. Section 509 requires at least 34.

Consequently there are five triples and a single double u. Now M is even and at most five, so M ≤ 4. Combining this with M + 2j ≤ 10 gives

> w = 4(M + j) ≤ 28,     G ≤ 12.

### 511   The low neighbors of a five

Call a vertex low if it has degree below eight. Write K for the set of low vertices and k(y) for the number of low neighbors of y. If x has degree five, its neighbors have degree sum S ≤ 129 − 93 = 36, hence total deficit at least four. Each contributes at most three, so k(x) ≥ 2.

By §469 at least three vertices lie beyond distance two from x, since 61 ≤ S + 20 + 2f. Each is low. For any neighbor y of x these vertices miss both open neighborhoods, which are disjoint. Therefore

> |K| ≥ 3 + k(x) + k(y) ≥ 5 + k(y).

---

# Two fives spend all the spare

## Why the other three triples cannot pair up

### 512   The two vertices would be adjacent

As in §368 put z(v) = 8 − d(v) − 2[v in T]. The five triples reserve ten of the fourteen units of deficit, leaving four spare units.

Suppose two triples x and y have degree five. Each contributes one spare unit. By §§508 and 511 the neighbors of each require at least four units of deficit and include at most one triple. They therefore need at least two spare units.

The open neighborhoods of x and y are disjoint by §306. Hence all spare lies in their union. In particular x lies in the neighborhood of y.

### 513   All five would have degree one in T

A vertex beyond distance two from x lies outside both neighborhoods. It is low with zero spare and must therefore be a triple. It differs from x and y. Since at least three such vertices exist, they are exactly the remaining triples. Interchanging x and y shows that these same three are beyond distance two from both.

None of their neighbors lies in either open neighborhood. Thus for each remaining triple v, §368 gives

> 2n(v) ≥ 128 + 3 − 129 = 2.

By §508 each has degree one in T. So do x and y. This gives odd degree sum five in T, a contradiction. At most one triple has degree five.

---

# The double must meet a five

## Two estimates for the same gain

### 514   Counting the low vertices

Let b count the triples of degree five and let δ = 8 − d(u) be the deficit of the double. By §513 we have b ≤ 1. The other triples have degree six, so the five triples contribute 2(5 − b) to the gain. The double contributes zero.

The deficit outside the six positive vertices is 4 − b − δ. All six are low, so this deficit is also at least |K| − 6. Each missing degree outside costs at least three by §238. Thus

> G ≥ 22 − 5b − 3δ,     G ≥ 3|K| − 8 − 2b.

Since G ≤ 12 and δ ≤ 3, we obtain b = 1, δ ≥ 2 and |K| ≤ 7.

### 515   At most two triple neighbors

Let x be the unique triple of degree five. Its neighbors spend at least two spare units and x spends one. If u missed x, its δ units would bring the total to at least five. Hence x and u are adjacent.

Now j ≤ k(u) ≤ |K| − 5 ≤ 2 by §511. If δ = 2 the first inequality of §514 gives G ≥ 11. If δ = 3 then u also has degree five, so k(u) ≥ 2 and |K| ≥ 7. The second inequality again gives G ≥ 11. This contradicts

> 26 ≤ 4 + 2G ≤ w = 4(M + j) ≤ 24.

Thus with five blanks and at most forty incidences, p ≤ 22 through 129 edges. Use §506 through 128 edges and the 39-incidence bound of §§232–235 at 129 edges.

---

# The surviving inventories

## Returning to 41 incidences

### 516   No four-mark vertex at the upper boundary

More generally let p ≥ 23 and e + s + t ≥ 175. A four-mark vertex sees at most one positive neighbor by §365. If it sees h, all h are doubles. Its neighbors need deficit at least 133 − e by §228. The remaining vertices need at least their total positive weight s + t − 34 − h. Thus e + s + t ≤ 173 + h, impossible.

### 517   The possible center at 41 incidences

At (t,p,s) = (5,23,41) and either 129 or 130 edges all six positive vertices are triples. At 129 edges there are just two spare units. Any vertex of degree five must be a triple, since otherwise it would spend three spare units. It spends one itself and its neighbors need four units of deficit. At most one of these units can be spare. Thus at least two neighbors are triples, making this vertex the unique center by §502.

At 130 edges the six triples exhaust the twelve units of deficit. All other vertices have degree eight. Section 368 forces a triple neighbor at each triple, and §502 bounds the degree sum in T by six. The triples form three disjoint edges.

---

# Where the last missing degree goes

## Five blanks and 23 private vertices at 130 edges

### 518   Forty incidences

By §516 the six positive vertices consist of five triples and one double. Their total weight eleven leaves one of the twelve units of deficit unassigned. Suppose a blank or private vertex takes it. Then all five triples have degree six. By §238 they contribute ten to G, and the missing degree outside the support costs at least three more.

Section 434 would require w ≥ 30. But §§508 and 510 give w ≤ 28. Thus every blank and every private vertex has degree eight. Either all six positive vertices have degree six or one triple has degree five, the double degree seven and the other triples degree six.

### 519   Remaining combinations

Section 515 removes (5,23,40) at 129 edges. The last column also uses §§263–264.

| Edges | Source | With external exclusions |
| 126 | 401 | 400 |
| 127 | 387 | 385 |
| 128 | 305 | 303 |
| 129 | 198 | 197 |
| 130 | 93 | 93 |
| Total | 1,384 | 1,378 |

The endpoints retain 30 and three entries, or 28 and three with §§192–195. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Five blanks in the long test

## At most twenty-two private vertices from 126 to 130 edges

### 520   Three cases to exclude

By §231 it suffices to exclude p = 23. Then §228 has A = s − 41. If s ≥ 42, its inequality gives

> 132 − e + s − 41 ≤ 301 − 2e − s,     e + 2s ≤ 210.

Only e = 126 and s = 42 could work. But the excess s + 2t + p − 68 would be seven, contrary to §346. Sections 506 and 515 and the 39-incidence bound of §§232–235 leave just (e,s) = (129,41), (130,40) and (130,41). By §516 every positive label is a double or a triple.

### 521   The row to reserve

One mark a has three private vertices. The other five private groups have four each. Each full group costs at least six contacts with the blanks D by §35. Reserve five contacts for the entire row of a, one from each blank. As in §434 the blanks have internal degree sum four. Their two edges are disjoint since an independent four is impossible.

Call a positive vertex silent if it misses D. A silent double omitting a would require at least twenty incidences at D within the graph on D and its two full groups by §60. The other three full groups and the reserved row leave at most 40 − 18 − 5 = 17.

A silent triple omitting a would give a graph on D and three full groups with independence cap five. Indeed, adjoining the triple to any independent set there uses only its three marks, so §35 applies. Those groups have at most 40 − 4 − 12 − 5 = 19 contacts with D.

---

# Three full private groups

## A finite obstruction on seventeen vertices

### 522   Encoding one group

Number the blank edges 01 and 23, leaving 4 isolated. Each private vertex sees an independent subset of D by triangle freedom. There are eighteen choices, including the empty set. Encode each subset by the sum of 2 to the power i over its members i.

Sort the four codes for a group, allowing equality. For each independent subset U of D require at least |U| codes meeting U, counted with multiplicity. Otherwise U together with all the missed private vertices contradicts §35. The contact count is the sum of the four subset sizes.

Under the budget of §521 the three groups cost six each with at most one extra contact. Among all nondecreasing quadruples the test leaves six patterns of cost six and sixty of cost seven. Place a group of cost seven last if present. Keep the first two groups ordered.

### 523   Delete one blank

For every ordered pair of distinct nonadjacent blanks x,y delete y and all its neighbors in the graph of order seventeen. Adjoining y shows that the remainder has independence cap four. The neighbors of x there are independent.

The partner of x survives if x has one. A private neighbor of x survives exactly when its code contains x and omits y. Reject a pattern if this count, including the partner, ever exceeds four. There are sixteen ordered pairs to check. This rejects 180 of the 216 patterns at eighteen contacts and 2,088 of the 2,160 at nineteen.

---

# An independent set of six

## Four fixed vertices and a choice among three

### 524   Shared blank neighbors

Write P,Q,S for the three groups. Choose one blank from each edge. In this paragraph use only private vertices missing both chosen blanks. Seek b in P and c in Q sharing a blank neighbor. They are nonadjacent, so they and the chosen blanks are independent.

Seek a further vertex in P sharing a blank neighbor with c, and one in Q sharing a blank neighbor with b. Require a different code from b in P and from c in Q. Finally seek a vertex in S sharing a blank neighbor with each of b and c. The two shared neighbors may differ.

All three further vertices miss the independent four by group independence and triangle freedom. At least two of the three are nonadjacent, giving six independent vertices.

### 525   Exhausting the contact patterns

After §523 try §524 for all four choices of blanks, first in order P,Q,S and then with Q and S interchanged. Each search runs over the four codes of each indicated group. A nonempty intersection tests for a shared neighbor. The table counts the first successful rejection.

| Contacts | Deletion | First order | Swapped |
| 18 | 180 | 32 | 4 |
| 19 | 2,088 | 56 | 16 |

Thus all 2,376 patterns fail. This proves that the silent triple of §521 is impossible. The finite check uses only blank contacts and the independence and triangle restrictions. It needs no enumeration of edges joining different private groups.

---

# One exceptional label

## The positive vertices concentrate in a single row

### 526   Six triples

Every positive vertex outside row a must meet D by §§521–525. The blanks have at most 40 − 4 − 30 − 5 = 1 contact left outside the private groups and row a. Thus at most one positive vertex omits a. The row holds at most eight vertices including three private ones, so exactly one of the six positive vertices omits a. All edges between positive vertices meet that exception.

At s = 41 all six are triples. By §§359–360 their internal degrees are at most two. Hence the degree sum M in T is at most four and some triple is isolated in T. By §368 its neighbors need at least 131 − e spare units out of 260 − 2e. This excludes e = 130. At e = 129 both units lie outside T. The triples have degree six and §238 gives G ≥ 12 + 6 = 18.

Now w = 4M ≤ 16 and §496 gives 2(R + G) ≤ w + 24. Thus R ≤ 2, allowing at most one blank contact with T. By §360 every edge in T has both ends of internal degree one. Hence M ≤ 2 and w ≤ 8, whereas w ≥ 12.

### 527   Five triples and a double

At e = 130 and s = 40 the five triples and the double need eleven of twelve deficit units. At least four triples have degree six, giving G ≥ 8. Section 434 requires w ≥ 20 + 2R.

If the double contains a, it has at most one triple neighbor. By §508 the triples form a matching with isolated vertices. All edges meet the exception, so M ≤ 2. Thus w ≤ 4(2 + 1) = 12. If the double omits a, then M = 0 and w ≤ 4·5 = 20. But the double meets D, giving R ≥ 1. Both cases are impossible.

---

# The five-blank bound

## A separate check by positive labels

### 528   Counting possible labels

At most three contacts join blanks to positive vertices by §359. Two identical triples containing a would need at least 5 + 3 + 4 + 4 − 13 = 3 contacts by §318. The exception needs another. Thus the triples in row a are distinct.

Fix a and keep the other five marks named. Enumerate the exceptional label on those marks and the remaining five labels containing a, ignoring vertex order. Retain row lengths six through eight. Counting every disjoint pair as an edge gives an upper bound on w. At 41 incidences the 1,080 inventories give w ≤ 8. At forty the 3,110 inventories give w ≤ 12.

### 529   Remaining combinations

Five blanks now allow at most 22 private vertices throughout the sparse long test. The last column includes §§263–264.

| Edges | Source | With external exclusions |
| 126 | 401 | 400 |
| 127 | 387 | 385 |
| 128 | 305 | 303 |
| 129 | 197 | 196 |
| 130 | 91 | 91 |
| Total | 1,381 | 1,375 |

The endpoints retain 30 and three entries, or 28 and three with §§192–195. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Deletions at excess seven

## Every triple has degree six

### 530   Accounting for a closed neighborhood

Take the sparse long test with excess E = s + 2t + p − 68 = 7. By §§346 and 370 we have 127 ≤ e ≤ 129, seven triples T and no larger labels. Recall n(v), the number of triple neighbors, and z(v) = 8 − d(v) − 2[v in T] from §368. Write Z(v) for the sum of z on the neighbors of v. Deleting v and those neighbors leaves

> e − 8d(v) + 2n(v) + Z(v) edges.

Indeed the neighbors are independent, so the number of edges removed is the sum of their degrees.

If some positive vertex v misses T then e = 127 by §371. The calculation of §396 needs no lower bound on the number of doubles. For i marks on v it gives z(v) = 3 − i and Z(v) = 1 + i. All spare units lie here, so no triple pays any, including v if it is a triple. Every triple has degree six. A missed double has degree seven and leaves 74 edges on 26 vertices. A missed triple leaves 83 edges on 27 vertices.

### 531   The isolated edges

Otherwise §370 gives a path and two isolated edges on T. At each end of an isolated edge §368 requires Z ≥ 129 − e. The two neighborhoods are disjoint and the total spare is 258 − 2e, so both attain equality.

Every vertex paying spare therefore meets one end of each isolated edge. Its label lies in each opposite label. These are distinct triples since the two edges occupy different blocks. No triple can pay spare. Again every triple has degree six. The deletion in §530 at any of the four ends leaves 27 vertices and e − 48 + 2 + 129 − e = 83 edges. Also z ≤ 129 − e at every vertex. At 128 edges exactly two vertices outside T have degree seven and the others outside T have degree eight.

---

# Two doubles at 128 edges

## A pair of marks needs seven private vertices

### 532   The two rows

Suppose (t,p,s) = (7,18,43) and e = 128. There are two doubles. By §§371–372 and 531 each has degree seven, and the other 25 vertices outside T have degree eight. Write u for the double meeting the two path leaves and {a,b} for its label. The leaves have the same label, complementary to the center label, so the center contains a and b.

On each isolated edge the end missed by u also contains a and b. Four vertices thus lie in both rows, counting u. The four triple neighbors of u and the other double avoid both marks by §372. This accounts for all nine positive vertices. If g and h count the private vertices of a and b, the union U of the two rows has order 4 + g + h.

### 533   Restore the other four marks

Restoration gives a graph of independence number at most seven on 38 − |U| vertices. Thus |U| ≥ 10. At equality, the four shared vertices are isolated in U since each row is independent. The other six span at most nine edges by triangle freedom. Each vertex of U has degree plus label size exactly nine, so the restored graph has at most

> 128 + 43 − 9·10 + 9 = 90 edges.

The minimum at order 28 is 93. Hence g + h ≥ 7. Each group has size at most four. Name the full group a, so b has size at least three.

Every blank sees a positive vertex. Otherwise all eight of its neighbors have degree eight and deletion leaves 128 − 64 = 64 edges at order 25, below 65. We next count the places available to the private groups at the seven blanks.

---

# Seven blanks and eighteen private vertices

## At most seven blank or private neighbors per blank

### 534   Counting contacts by group

Let d and f count a blank's neighbors in D and among private vertices. We have d + f ≤ 7. Write x for the degree sum in D and C for the number of contacts from D to a private group of size g. Then x ≥ 12 by §320 and x + ΣC ≤ 49. The full group a costs at least ten by §55. The other five sizes sum to fourteen, so at least one is at most two.

As in §351, 1 ≤ d ≤ 3. A leaf (d = 1) misses at most two members of each group by §332. It therefore needs at least 18 − 12 = 6 private neighbors. Equality holds, and the leaf misses exactly two in each group. Thus in the presence of a leaf every group has size at least two. A group of two costs at least three. Otherwise it misses at least five blanks including the leaf. These blanks have independence number at most two by §35, so there are exactly five and each has internal degree at least two, impossible for the leaf.

### 535   If the blanks span at least eight edges

Suppose x ≥ 16. Each group costs at least 3g − 4. For sizes two and three at most five and two blanks respectively can miss the group by §55. For size four use the bound ten. The five groups outside a thus cost at least 42 − 20 = 22. Since 16 + 10 + 22 = 48, at most one unit beyond their lower bounds is available. No second group is full.

Call a blank repeated if it meets a at least twice. A blank has at most 4 − d contacts with any group by §35. A leaf meets a exactly twice by §534. Thus no blank meets a more than twice. The ten contacts require at least three repeated blanks.

---

# Where the repeated contacts occur

## One unit beyond the group bounds

### 536   The repeated blanks cannot coexist at x ≥ 16

A repeated leaf forces the group of size at most two to have size two and cost at least three. It uses the extra unit of §535. A repeated blank with d ≥ 2 has d = 2 and at most three private neighbors outside a. If it missed at most two members of each of those five groups, their total size would be at most 3 + 10 = 13. So it misses an entire group of three. Such a group costs at least 14 − d − 6 = 6 by §55, again using the extra unit.

Consequently all repeated blanks are leaves or they all miss the same group of three. Two leaves are adjacent by §351. Two blanks missing the same group of three are adjacent by §35. In either case three repeated blanks would form a triangle.

### 537   All seven places are used

Now x < 16. By §320 each group costs at least 4g − 6. Thus ΣC ≥ 36 and x ≤ 13. By parity x = 12, so some blank is a leaf. By §534 one group has size two and costs at least three, one more than its lower bound.

It follows that ΣC = 37 and d + f = 7 at every blank. Exactly one group has size two. The full group a costs ten and the remaining four groups have size three and cost six each, since their sizes sum to twelve. In particular b has size three.

Let a blank meet u. Its only positive neighbor is u, so it needs private neighbors in all four groups outside a and b to see the other marks. A leaf misses the group of two, so d ≥ 2. Every blank meets the full group by §35. Thus d = 2 and the blank misses b.

---

# The last blank contact

## Six vertices need twenty-four degrees

### 538   Delete the blank meeting the double

The blank neighbors of u are independent and miss b, so at most one exists by §35. The blanks missing u together with the two private groups a and b have independence number at most four. Indeed an independent five there could be extended by u, and every label in the six would lie in {a,b}, contrary to §35. Thus there are at most thirteen vertices. Since 7 + 4 + 3 = 14, exactly one blank meets u.

The thirteen remaining vertices have minimum degree four since the other nonneighbors of any vertex have independence number at most three and order at most eight. The six remaining blanks therefore need degree sum at least 24. Before removing the blank meeting u the sum was 12 + 10 + 6. Removing it costs four internal incidences and at least one contact with a by §537. Only 23 remain. This excludes (7,18,43) at 128 edges.

### 539   Remaining combinations

The check seven_room.py counts three arrangements after fixing the center and the pair. Of 84 lists of blank degrees, group sizes and costs, two pass the individual contact bounds. Both give §537 and fail §538. The last column includes §§263–264.

| Edges | Source | With external exclusions |
| 126 | 401 | 400 |
| 127 | 387 | 385 |
| 128 | 304 | 302 |
| 129 | 197 | 196 |
| 130 | 91 | 91 |
| Total | 1,380 | 1,374 |

At 131 and 132 edges the counts remain 30 and three, or 28 and three with §§192–195. Both searches of §255 remain external. All four tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Six triples at 126 edges

## Tight degree counts at six units of excess

### 540   The fourteen positive vertices

Take e = 126, s + t = 54 and s + 2t + p = 74. A vertex with i marks has degree at most 9 − max(1,i). These bounds sum to 306 − s − t = 252, so every degree attains its bound. The minimum degree is five. A four-mark vertex would have five neighbors of degree at least seven, since adjacent labels are disjoint. Deleting its closed neighborhood would leave at most 126 − 35 = 91 edges on 28 vertices, below 93.

Counting vertices and marks now gives six triples T and eight doubles D. Their degrees are six and seven respectively. The other twenty vertices have degree eight. Write n and j for the numbers of neighbors in T and D. The sum of the degrees of the neighbors of a vertex of degree d is 8d − 2n − j. Subtracting it from 126 gives at least 83, 74 or 65 as d is six, seven or eight, by §§155–163. Thus 2n + j is at least five on T, four on D and three elsewhere.

### 541   Internal degree sums

Let M and N be the internal degree sums of T and D, and h the number of edges joining them. Summing on T gives 2M + h ≥ 30. The other twenty vertices outside T and D require

> 60 ≤ 2(36 − M − h) + 56 − N − h.

Eliminating h gives 22 + N ≤ 4M. In particular M ≥ 6. If M = 6 then N ≤ 2, so every double sees at least two triples.

---

# How many doubles fit a block

## The restrictions from two and three copies

### 542   Full rows

Assume now (t,p,s) = (6,14,48). Each of the six rows has length eight. A block consists of the triples labelled by a three-set K or its complement. A label fits that partition if it lies in one side. If b triples and f doubles fit, §317 gives 14 + 3b + 2f ≤ 36. For any two partitions at least two vertices fit neither. Otherwise omitting one vertex would leave at least 45 incidences fitting the partitions, above 44.

Suppose a side has r copies. Write o for the number of opposite triples and q for the number of doubles contained in the opposite side. These are the only possible neighbors in T and D. Two distinct triples have at most two common neighbors by §189. Adding their demands from §540 gives 10 ≤ 2o + q + 4 when r ≥ 2. Also if o = 3 and r ≥ 2 then q ≥ 1, since otherwise both copies need all three opposite triples.

### 543   A third copy

For three copies, let n₁,n₂,n₃ count their triple neighbors. Two copies with counts u and v share at least u + v − o triple neighbors, so they share at most 2 + o − u − v double neighbors. Subtract these three upper bounds from the sum of their double demands 15 − 2(n₁ + n₂ + n₃). The union needs at least 9 − 3o doubles.

For b ≥ 4 the two sides are now very restricted. At b = 4 the split must be 2 + 2, with at least two doubles on each side. At b = 5 even 3 + 2 needs four doubles, above the limit of three. At b = 6 the split 4 + 2 needs at least three, above two. A side opposite at most one copy needs at least six doubles when r ≥ 3. Only 3 + 3 with one double on each side remains at b = 6.

---

# Edges across the partition

## Why a block of four is necessary

### 544   Six triples in one block

In the last case of §543 the six doubles crossing the partition cannot see any triple. Each needs four double neighbors. The six have at most nine internal edges by triangle-freeness, so they need at least six edges to the two fitting doubles.

Each row contains at most six fitting vertices by §317. There are just twelve crossing incidences, hence exactly two per row. In the side containing a fitting double, a crossing neighbor must use the unique mark outside that double. Only two such neighbors are available. The two fitting doubles can therefore receive at most four of the six edges required.

### 545   Blocks of size at most three

Suppose every block has size at most three. Each contributes at most four to M. If M ≥ 8, some triple has two triple neighbors. Its block has size three. The other three vertices contribute at least four and so also occupy a single block. Then M = 8. Two doubles fit neither partition by §542. Both miss T, so both have at least four double neighbors. Counting a possible edge between them once gives N ≥ 14, whereas §541 gives N ≤ 10.

Since M is even, M = 6. By §541 each double sees two or more triples. No two blocks cover five or more triples, since a double missing both could see at most one. Here §542 supplies a vertex fitting neither partition even after allowing one omitted triple. Thus a block of three would leave only singleton blocks and M ≤ 4. All blocks have size at most two, forcing three isolated edges on T. Each triple label occurs just once.

---

# The matching and the private rows

## Thirty-nine entries in thirty-eight places

### 546   A double seeing at least three triples

For the matching of §545 we have h ≥ 18. Some double with label P therefore sees at least three triples. For each mark of P exactly three triples omit it, one per edge since adjacent triples are complementary. These three are precisely the neighbors of the chosen double in T. All three omit both marks of P.

If the label of another double meets P in a mark, all its triple neighbors must be among those three. It has at least two such neighbors with distinct triple labels. Their union has at least four marks and misses both double labels. Thus the other double has label P as well. Every double label is P or is contained in the complementary four-set.

### 547   Count the restricted rows

Restrict each row of P to vertices with labels in P. Each restricted row has length at most five by §35. Restrict the other four rows to labels contained in the four-set. Each has length at most seven. The six restricted rows contain all fourteen private entries, sixteen entries of doubles, and at least nine entries of triples by §546. But

> 14 + 16 + 9 = 39 > 2·5 + 4·7 = 38.

This rules out the matching. By §§543–545 we must have a block of size four with at least two doubles on each side of its partition.

---

# Two triples outside the block

## The case of nonadjacent vertices

### 548   Five neighbors apiece

Write K for a side of the block of four, x and y for the remaining triples, and U and V for the complements of their respective labels. Neither vertex sees any triple in the block. If x and y are nonadjacent each needs at least five double neighbors. They share at most two by §189. Their double neighborhoods B and C therefore cover D and share two vertices. The labels in B lie in U and those in C lie in V. In particular U and V share at least two marks.

By §542 some vertex z other than x fits neither the partition of K nor that of V. It must be a double. It belongs to B, misses y and the entire block, and needs at least two double neighbors.

### 549   Two more unavailable doubles

Choose the side H of the block meeting U in at most one mark. The label of z crosses the partition and lies in U, so this one mark exists and belongs to z.

There are at least two doubles contained in H. Neither lies in B, since H contains only one mark of U. Both must therefore lie in C. Since V has at most one mark outside U, both labels use the unique mark in H shared with U. Neither double can see z.

Also no member of B sees z by triangle-freeness. Choosing five members of B, two doubles on H and two double neighbors of z gives nine distinct vertices in D. Hence x and y are adjacent.

---

# Two large cells

## The edge outside the block

### 550   Doubles fitting both partitions

The labels of x and y are now complementary. Orient their partition with side J meeting K in two marks. This is possible because the partitions differ. The two complementary sides also meet in two marks. The remaining two cells each have one mark.

Each of x and y sees just one triple, so each needs at least three doubles. These six distinct doubles fit the partition of J. Two vertices fit neither partition by §542. They must be doubles because the two blocks cover T. Thus every double fitting the partition of K also fits that of J. Such a double must be exactly one of the two cells of size two. Each of those labels occurs at least twice by §547.

### 551   A row meeting the opposite cell

Choose a mark a in the intersection of K and J. Its row of length eight must use at least five marks by §35. The union of K and J has only four. Hence some vertex z in this row uses a mark outside that union, in the opposite cell of size two.

This vertex fits neither partition. It is a double and has no triple neighbor. Yet it shares a mark with each of the four or more doubles identified in §550. Excluding those and z leaves at most three double neighbors, below the four required by §540. This excludes (6,14,48) at 126 edges.

---

# An independent label enumeration

## The remaining long rows

### 552   Tests on the fourteen labels

The check high_six.py enumerates all 177,100 multisets of six triples up to permutations of the marks. Of the 410 representatives, 36 allow at least three edges. Trying every multiset of eight doubles for each gives 11,511,720 lists. The demand at each triple leaves 686,396. Filling every row to eight with private vertices and testing §35 on entries contained in each set of marks leaves 1,380 lists.

These allow 390,425 choices of at least three edges between complementary triples. None passes the individual neighbor bounds, the common neighbor bound and the bound on N together. This check uses no block classification.

### 553   Remaining combinations

At 126 edges §540 still applies to (7,13,47) and (8,12,46). The long-row counts are now

| Edges | In source | With §§263–264 |
| 126 | 400 | 399 |
| 127 | 387 | 385 |
| 128 | 304 | 302 |
| 129 | 197 | 196 |
| 130 | 91 | 91 |
| Total | 1,379 | 1,373 |

At 131 and 132 edges the counts remain 30 and three, or 28 and three with §§192–195. Both searches of §255 remain external. All four tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Five entries in common

## Tight excess six at 126 edges

### 554   Restore the other four marks

Keep the hypotheses of §540. Since t ≤ 8 and s ≤ 48, §551 leaves (t,p,s) = (7,13,47) or (8,12,46). We use T, D, M, N and h as in §§540–541.

Suppose two rows share at least five entries. Their union has size u ≤ 11. Each exclusive part has at most three vertices, so there are at most nine edges in the union. Restoring four marks as in §345 gives order 38 − u ≤ 28 and at most

> 126 + s − 9u + 9 edges.

For u = 10 this gives at most 92, below 93. For u = 11 the floor of 83 forces s = 47. Thus sharing five entries requires two rows of length eight at 47 incidences.

### 555   The least number of fitting doubles

For a block of b triples let f count the doubles fitting its partition. The private vertices all fit, so §317 gives p + 3b + 2f ≤ 36. For a side with r copies and opposite counts o and q of triples and doubles, §§540–543 give

> 2o + q ≥ 5 for r ≥ 1, ≥ 6 for r ≥ 2. For r ≥ 3, 3o + q ≥ 9.

Also r ≥ 2 and o = 3 require q ≥ 1. Applying these bounds on both sides gives f ≥ 5 at b = 3 and f ≥ 4 at b = 4. A block of four uses both sides. A block of five splits 3 + 2 with exactly four fitting doubles, one on the side with three copies and three on the other. A block of six uses each side at least twice and has 2 ≤ f ≤ 3.

---

# Two partitions cover the triples

## At most nine fits counted with multiplicity

### 556   Crossing the two large cells

Suppose two distinct blocks cover T. Orient their sides K and J as in §550. A full row on either cell of size two requires a double joining the two large cells by §551. There are four such marks and at most two short rows. Thus at least one double fits neither partition. At s = 47 at least two such doubles join the cells.

At s = 46 each large cell belongs to at most four labels by §554. Together they count the six triples and every double fitting both partitions. At s = 47 each of the two joining doubles misses T and all common fits. If three doubles fit both, the joining doubles need four neighbors apiece among five vertices including themselves. Nonadjacent vertices have at most three choices each, and adjacent vertices need disjoint neighborhoods. Thus at most two fit both in either case. The two fit counts sum to at most 8 − 1 + 2 = 9, with equality only at s = 46.

### 557   Small blocks

If all blocks have size at most two, M ≥ 6 forces a matching. As in §546 three triples omit a fixed pair P and the others contain P. Any two of the first three need at least four distinct doubles in all. Each such double shares a mark with P since both pairs lie in the same three-set. The other three triples need nine contacts from at most four doubles. Each double can supply at most two, since their distinct third marks must avoid both pairs.

A block of three leaves an edge by M ≥ 6. Two blocks of three require ten fits. If the edge forms a block of two, the isolated triple needs five doubles. It must share one with each end, since the ends need three apiece and share none, and any two triples share at most two. These shared doubles have disjoint labels inside a three-set, impossible.

---

# Six or four triples in a block

## Counting the available neighbors

### 558   A single block

If one block covers T, the 8 − f crossing doubles miss T and need four double neighbors each. Five or six such doubles span at most six or nine edges respectively. Thus N ≥ 28 and M ≥ 14 by parity and §541.

On each side keep the nontriples of §318, with labels contained in the side and missing every copy. Let c count both lists with multiplicity. For each nontriple, 2n + j plus the number of lists containing it is at least four, and at least five for a fitting double. Indeed a private vertex or fitting double is kept, and a blank kept nowhere sees both sides. Summing over 28 vertices gives

> 112 + f ≤ 2(36 − M) + 56 − h + c.

For 3 + 3, c ≤ 16 so 2M + h ≤ 30. Yet M ≥ 14 forces some triple to see at least three triples, making §541 strict. For 4 + 2, c ≤ 18. The four copies need twenty units and the other two contribute at least M, above the available 34 − f.

### 559   Two outside triples

For a block of four, adjacent outside triples need six fits by §550, contradicting §§555–556. If nonadjacent, a split 3 + 1 forces a star with M = 6. Then §541 gives h = 18, impossible since the center exceeds its demand.

For 2 + 2 use B, C, U, V and H of §§548–549. Each of the three doubles in B outside C lies in the complement of H, since crossing is impossible by §549. Their common label is the pair there in U. Together with two triple copies it occurs in five labels. But V contains two marks of H, so the label of y shares at least one mark of this pair. Omitting x leaves that row intact. Every remaining label fits H or the partition of y, so §317 bounds this row by seven, contrary to §554.

---

# A block of five and a lone triple

## Equality in the count for two partitions

### 560   The forced placement

Let J be the complement of the lone triple label. Choose the side K of the block meeting J in two marks. The lone triple needs five doubles in J. By §§555–556 the fit counts must be four and five. We have s = 46, two doubles fitting both and one fitting neither. Every double fitting the partition of J lies in J.

Both common fits therefore have label K ∩ J. This forces three doubles in K and one in its complement, with two and three triple copies respectively. The opposite large cell already lies in four triple labels, including the lone triple. By §554 the sole double d in the complement of K must use the unique mark of J outside K.

### 561   The double with one choice

Take the third double in K. It misses the list of five doubles in J, but uses a mark a of K ∩ J. Set aside the double fitting neither partition. The remaining labels have 44 incidences. By §317 the four rows on the large cells have at most seven entries each, and the other two at most eight. Equality holds throughout.

The seven entries at a must use at least four marks by §35. Hence some entry crosses the partition of K. It cannot be the lone triple since that triple omits a. It is a double in J using a and the unique mark of J outside K.

This double misses the entire list of five since pairs in J intersect. It also misses d and the third double in K. That leaves at most one double neighbor. Only the lone triple is available in T, so §540 requires at least two double neighbors. This excludes both remaining cases.

---

# The remaining sparse combinations

## An independent check at 46 and 47 incidences

### 562   Choose the triple edges first

The program six_tight.py starts with the 410 orbits of §552. For each graph on the triples it bounds h below by the sum of the six individual double demands. Common neighbors and 2M + 3h + N ≤ 68 leave 778 graphs on 25 representatives. Bounding each double demand by half the largest allowed N for its orbit gives 4,186,921 lists. Possible contacts and the sum of the double demands leave 30,740.

Restricted row lengths as in §552 leave 21 lists at 47 incidences and 936 at 46. Among 105 and 37,372 choices of triple edges respectively, zero and eight pass the neighbor bounds. All eight have two rows sharing five entries and fail §554.

### 563   Scope of the reduction

At 126 edges the long test now excludes s + 2t + p = 74 whenever s + t = 54.

| Edges | In source | With §§263–264 |
| 126 | 398 | 397 |
| 127 | 387 | 385 |
| 128 | 304 | 302 |
| 129 | 197 | 196 |
| 130 | 91 | 91 |
| Total | 1,377 | 1,371 |

The endpoint counts remain as in §553. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Two vertices of degree six

## The four exclusive neighbors on each side

### 564   The private groups revisited

Here is another derivation of §386. In the configuration of §385 the two marks in P have four common entries and two copies apiece in B. The rows have lengths seven and eight, so their private groups have sizes at most one and two.

Of the three marks carried by the two leaves, two lie together on one side of B. The union of that side and the leaf label has at most four marks. At either of the two marks the private group, both leaves and two copies in B are independent. By §35 these four entries leave at most three private places. The two remaining groups have at most four places each. These six bounds sum to seventeen. Thus every bound is attained.

### 565   Deleting a pair

In a triangle-free graph Q on 34 vertices with independence cap eight, take two nonadjacent vertices y,z of degree six with two common neighbors. Write Y and Z for their respective sets of four exclusive neighbors. Deleting both closed neighborhoods leaves a graph H on 22 vertices of cap six, since y and z can be adjoined to any independent set left.

For each w in Y take its neighbors in H as a row. These four rows are independent sets. Every independent six in H meets at least three of the four rows, counting equal rows separately. Otherwise the six, two vertices of Y and z give an independent nine. The same holds with Y and Z interchanged.

---

# A restriction on the remaining degrees

## The missed double would violate the four-row test

### 566   A necessary condition on H

Every vertex x of H has degree at least four there. A smaller degree would leave at least eighteen vertices of cap five by §22. We prove in §§568–571 that if x has degree four in H, at least two of the four rows in §565 contain x.

Apply this conclusion to Y and Z separately. Since the degree in Q is at most eight, x has degree eight in Q and sees exactly two vertices on each side. In particular, every vertex of H with degree at most seven in Q retains at least five neighbors in H.

### 567   The leaves of the smaller block

Take (t,p,s) = (6,17,46) at 127 edges. Use y and z for the two leaves in §381 and x for the missed double. Each leaf has just one triple neighbor, the center, and needs at least two of the three other doubles by §373. The two leaves therefore share the center and at least one double. By §189 these are their only common neighbors. Thus the leaves together see all three other doubles.

The vertex x survives in H. It has degree seven and sees all three of those doubles by §374. It therefore retains at most four neighbors in H, contrary to §566. This excludes the last four-double case of §380. The six group sizes in §564 are unnecessary for the contradiction.

---

# Seven cores at order seventeen

## Extending each core by a vertex and its four neighbors

### 568   The small graphs

Delete x of degree four and its neighbors in H. The remaining core has order 17 and cap five. Its edge count c is at least 38 by §22 and at most 42 since every degree is at most five. For these five values of c, use the slopes of §94 below. The cuts list the order and edge count after one more deletion.

| Edges | Slope | Cuts | Cores |
| 38 | 5 | (12,20) | 0 |
| 39 | 7 | (12,20), (11,15) | 0 |
| 40 | 12 | (11,15), (11,16) | 2 |
| 41 | 10 | (12,20), (11,15), (11,16) | 3 |
| 42 | 13 | (11,15), (11,16), (11,17) | 2 |

For (11,17) at cap four, slope four gives (8,10), (7,6), (7,7). The extension test of §92 numbers 281 surviving lists by 19 graphs there. The five lines above use 73 numberings in all.

### 569   Reconstruct H

The four neighbors of x form an independent set. Each sees an independent set of at most five core vertices. List the four sets by increasing size, breaking ties by mask and permitting repetitions. For each independent set I in the core, its size plus the number of rows missing it is at most six. First test this on all five-sets and then on every independent set.

Using the seven numberings of §568, the first test leaves 71 lists. Six survive the second, all from one core with forty edges. Two have 63 edges in H and four have 64. The search splits the first mask into intervals, with 43 intervals across the seven cores.

---

# Four rows at a vertex of degree four

## A bit for the vertex and one for each independent six

### 570   Preserving membership

For each numbering of H test every vertex x of degree four. Enlarge each of the four rows from Y in §565 to a maximal independent set. If this adds x, remove x again. No row loses an original entry. Thus every independent six still misses at most one row and membership of x stays unchanged.

Give each resulting row one bit for membership of x and one bit for each independent six it misses. If at most one row contains x, the four bit sets are pairwise disjoint. The computation first checks that no available bit set is empty. Equal bit sets therefore cannot both be chosen. Searching successive suffixes for four disjoint choices finds none.

### 571   Two checks of the obstruction

There are ten positions of degree four across the six numberings. The program missed_leaves.py tests them all. A separate search takes x to be the vertex used in the extension. It first chooses three rows avoiding x, allowing every maximal set with x removed. It then tries every maximal set for the fourth row.

| Edges | Graphs | Maximal sets, sixes | Triples |
| 63 | 2 | 246, 242 | 428 |
| 64 | 2 | 225, 221 | 178 |
| 64 | 2 | 232, 230 | 261 |

The counts in the last two columns are per numbering. No triple extends. This proves the assertion in §566, subject to checking the finite calculations.

---

# Nine edges between the two sides

## A restriction at 128 edges and a smaller long test

### 572   The two doubles at 128 edges

At excess seven with two doubles and 128 edges, use the leaves of §372 as y and z. Their common neighbors are the center and one double. Their eight exclusive neighbors have degree eight by §531. The analogous pair on either side of B in §384 has two common neighbors of degree six and again eight exclusive neighbors of degree eight.

Write M for the edges from Y to Z. The neighbors of either leaf are independent, so the only edges counted twice in the sum of degrees of all ten neighbors are these M edges. Thus H has 128 − 13 − 64 + M or 127 − 12 − 64 + M edges. Both expressions equal 51 + M. Sections 243–244 give M ≥ 9. Adjoin the common pair to any independent set in Y and Z. Its labels use only the three marks outside the repeated triple, so §35 bounds the original set by four.

### 573   Scope of the exclusion

Section 567 removes (6,17,46) at 127 edges. The long counts from 126 through 130 edges are now 398, 386, 304, 197 and 91. They total 1,376 in Lean source and 1,370 with §§263–264. The endpoints are unchanged. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Deleting a vertex at 83 edges

## Five families at independence cap six

### 574   One more edge

Let H be triangle-free on 27 vertices with independence cap seven and 83 edges. At a vertex of degree d let c count the edges after deleting the vertex and its neighbors. The remaining graph has cap six and order 26 − d, so 4 ≤ d ≤ 7. We claim that the lower bounds for c at degrees 4, 5, 6 and 7 are respectively 61, 53, 46 and 38.

By §§143 and 243–244 it suffices to exclude the five lines below and (d,c) = (6,44). The latter is §147. The budget for edges from the d neighbors to the remaining graph is 83 − c − d.

| d | c | Order, budget | Graphs |
| 4 | 60 | 22, 19 | 1 |
| 5 | 51 | 21, 27 | 4 |
| 5 | 52 | 21, 26 | 70 |
| 6 | 45 | 20, 32 | 479 |
| 7 | 37 | 19, 39 | 11 |

### 575   Reusing the tests on maximal rows

Apply §153. The d independent rows must miss each independent set I at most 7 − |I| times. Enlarging rows preserves this condition. In that test row lengths cost zero, so a failure persists at every budget. This reuses 490 tests from §154. Of the 70 graphs at (21,52), 66 also fail with maximal rows.

For the remaining nine graphs test all rows with the stated budget. Splitting by the first mask takes 37 intervals at order 22, 321 at order 21 and 795 at order 20. Subdividing 91 of the latter by the second mask gives 1,272 tests in all. No list passes. The program cut83.py checks the five families and reproduces the source for the finite proof. Its Lean verification is pending.

---

# Fourteen units above the line

## A constraint on the nonneighbors of a vertex of degree four

### 576   Spending the entire allowance

With H as in §574, subtract 10d + 104 from 2c + 2d² at each vertex. The differences sum to 17 × 166 − 27 × 104 = 14. Indeed 83 − c is the sum of the degrees of the neighbors, so summing 83 − c gives the sum of the squared degrees.

Section 574 charges at least 10, 2, 0 and 0 respectively at degrees 4 through 7. Take a vertex of degree four. Its four neighbors have degree sum at most 83 − 61 = 22. Each neighbor of degree j costs at least 12 − 2j, so together they cost at least four more.

> Every vertex outside this closed neighborhood has degree at least six.

### 577   Three vertices in Q

Return to the graph Q of order 34 in the long test. Call a vertex tight here if it has degree six and deleting its closed neighborhood leaves 83 edges. This deletion gives precisely the setting of §576.

Let u,v,w be pairwise nonadjacent, with u tight and v of degree six. If u and v share two neighbors, v retains at most four. Hence w must retain at least six. When w has degree six it cannot share even one neighbor with u. At degree seven it can share at most one. We also use §189 in degree form. Vertices of degrees i and j have at most i + j − 10 common neighbors.

---

# A path and two isolated edges

## Every vertex paying spare meets a leaf

### 578   A shared payment

Use §531 with path center a and leaves y,z. Put h = 129 − e. The total spare is 2h. Each leaf needs at least h on its neighbors, with equality exactly when tight. Each vertex paying spare meets one end of each isolated edge and pays at most h.

If a payer meets both leaves then neither leaf is tight. For if y were tight, z would share a and the payer with y, and an end of an isolated edge would also share the payer with y, contrary to §577. The same holds with the leaves exchanged.

Suppose some payer meets neither leaf. The leaves must then share a payer. By §189 they can share only one besides a. They now need at least 2h + 2 in total, with at most h counted twice. Since h ≤ 2 this uses at least 2h on their union, leaving nothing for the omitted payer.

### 579   Two doubles cannot fit

Every double pays spare, so its label fits inside the center label, opposite the leaves. Any two such pairs intersect. They cannot see different ends of an isolated edge, since the ends have complementary labels.

Thus two doubles would meet the same two ends u and v, one on each edge. The end u is tight. The end v shares both doubles with u, and a leaf shares at least one with u. These three triples are pairwise nonadjacent, contradicting §577. This proves D ≤ 1 whenever every positive vertex sees T. It covers the entire case e ≥ 128 at excess seven.

---

# A positive vertex missing the triples

## The two leaves of a block of size three

### 580   Finding the path

It remains to consider e = 127, s ≥ 40 and D ≥ 2. Let x have at least two marks and miss T. By §§396 and 530 all triples have degree six, all spare outside x is on its neighbors, and a leaf needs at least two units. A leaf receiving exactly two is tight.

If T has no isolated edge and each positive vertex other than x sees a triple different from x, the argument of §376 applies. Every label except possibly that of x fits one of the center partitions. One partition would give s ≤ 36 + 3. Each center block uses at least three places, so there are two, and at least one is a path of order three.

For a missed double the hypotheses follow from §397. For a missed triple and D ≥ 3, each leaf sees a double since at most one spare unit is outside the doubles. An isolated edge would need two disjoint double labels, both inside the three marks opposite x. Every double sees x and another triple by §396. A second missed triple would share at least three doubles with x, contrary to §189.

### 581   A missed triple with three or more doubles

Let y,z be the path leaves. Each sees a payer adjacent to x. As x is tight, §577 applied at x says neither leaf shares two neighbors with x. Each therefore sees just one payer, a double paying two. There is room for only one such double among at least three. But y is tight, z shares the center and that double with y, and x shares the double with y. Section 577 again gives a contradiction.

---

# Two separate squares

## Excluding a missed double at 127 edges

### 582   One leaf is tight

Now x is a missed double. It pays one, leaving three for the leaves y,z of §580. They share a payer d besides their center a. By §189 there is only one such payer, and d has degree at least six because it shares both leaves with a. Hence d pays at most two and the two leaf sums add to at most five. Say y receives two.

Then y is tight and z shares a and d with y. The degree-seven x can share at most one neighbor with y by §577. Every payer seen by y is adjacent to x, so d pays both units. The vertices a,y,z,d form a square of degree-six vertices. The other four triples B miss a,y,z by the path description. They also miss d by §577 applied at y with z and any member of B.

### 583   Twenty-eight exterior neighbors

Only one unit remains outside x and d. Each vertex of B needs at least two triple neighbors by §396. Thus B is another square. Any exterior vertex sees at most one vertex of either square, since an opposite pair already shares two neighbors. In particular at least three vertices of B see no spare. By §530 all three are tight.

Each of these three has four neighbors outside the squares. None can be adjacent to a vertex of the first square, by §577 at the tight vertex with its opposite and that vertex of the first square. Thus the three vertices of B and the four vertices of the first square need 7 × 4 = 28 distinct exterior neighbors. Only 26 places remain. This excludes a missed double.

---

# A missed triple with two doubles

## Every other triple shares at most one neighbor with x

### 584   A block receiving no spare

Suppose a triple y different from the missed triple x shares two neighbors with x. Every double sees x. Hence some block lies outside the blocks of x and y, since otherwise all labels would fit one or two partitions, contrary to §§317 and 369. Let B be such a block. Every member of B misses x and y. A payer meeting B would also meet x, contradicting §577 at x.

By §396 the minimum degree within B is at least two. Its two complementary classes have at least two members each. There are at most five places. A split into two and three would give three common neighbors to the smaller pair. Therefore B is a square, and §530 makes all four vertices tight.

### 585   Thirty-five places

The three remaining triples have degree six. Their closed neighborhoods each have size seven, with intersections of size at most two. For adjacent triples only the two ends lie in the intersection. For nonadjacent triples use §189. Thus the union has size at least 21 − 6 = 15.

This union misses B. It also misses all exterior neighbors of B, by §577 applied to a tight vertex in B, its opposite and any of the three remaining triples. Each exterior neighbor sees only one vertex of B. Thus B and its exterior neighbors require 4 + 16 further places. This gives at least 35 vertices, a contradiction.

---

# Two paths and a repeated pair

## The private count and the restored graph give opposite bounds

### 586   Both doubles pay two

No second triple can miss T, since it would share both doubles with x. On an isolated edge in T, the ends would need all four units between them. Both doubles must meet the same end since their labels overlap. This also contradicts §§584–585. Section 580 gives two center blocks. By §369 neither contains x, so both are paths on three vertices.

Each leaf sees just one payer by §§584–585. Siblings cannot share it. A common payer has degree at least six by §189, so would pay exactly two. A tight leaf, its sibling and x would then violate §577. Thus each path uses two different payers of two units each. These must be the doubles. Their labels fit both centers and hence equal the same pair P, the intersection of the center labels.

### 587   Six private vertices and thirteen more

On P the two doubles leave at most 2 × 5 − 4 = 6 private places by §35. On its complement the four leaves and x leave at most 4 × 7 − 15 = 13. Thus p ≤ 19 and s = 25 + p ≤ 44.

The rows on P miss x and have length at most seven by §317. They share both centers and both doubles. As in §369 their union U has size ten and at most nine edges. Each vertex of U has d + i + z ≥ 9, with at least ten for each double. There are only four spare units. Restoration gives

> 93 ≤ 127 + s − (90 + 2 − 4) + 9, hence s ≥ 45.

This contradiction finishes the two-double case.

---

# Thirteen fewer combinations

## Excess seven in the long test

### 588   At most one double

From 127 edges on, excess seven requires t + p ≥ 26. Indeed t + p ≤ 25 would give s + t ≥ 50. With t ≤ 8 and 2e + s + t ≤ 306 this gives s ≥ 42 and e ≤ 128, so the preceding arguments apply. At 127 edges the nine removed combinations consist of two families.

| Doubles | Range of t | (t,p,s) |
| 3 | 4 through 7 | (t,24 − t,51 − t) |
| 2 | 3 through 7 | (t,25 − t,50 − t) |

At 128 edges the second family loses its four remaining members, for t from 3 through 6. Section 539 had removed the case t = 7. The replay cut_limits.py checks the local counts and compares the lists with §573.

### 589   Scope of the reduction

The long counts from 126 through 130 edges are 398, 377, 300, 197 and 91. The total is 1,363 in source or 1,357 with §§263–264. These are necessary conditions. The endpoints are unchanged. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Keeping track of enlarged rows

## A cut of degree seven at 83 edges

### 590   Which entries must remain?

Return to H in §574. If a vertex of degree seven leaves c = 38 edges after deletion of its closed neighborhood, the graph left has order 19 and independence cap six. The seven neighbors of the deleted vertex have independent rows in this graph, with total size 83 − 7 − 38 = 38.

Enlarge the rows to maximal independent sets. Keep separate positions even for equal rows. For an independent set I of size j in the graph left, let r count the enlarged rows disjoint from I. As in §153, j + r ≤ 7, since the corresponding neighbors can join I. This holds also for the original rows.

> When j + r = 7, every row meeting I must already have met I before enlargement.

Thus if such a row meets I in a single point, that point is forced in its original row. Count the union of the forced points within each row, then add the seven counts.

### 591   A row meeting every six

Use the 417 graphs of §152. For each maximal row record the independent sixes it misses. Rows chosen together must have disjoint records. An empty record permits repetition in this test. On fifteen graphs there is one such row R. On all other graphs there are none.

If R occurs, set aside one copy. Add to the tests every independent five missed by R. At most one of the six remaining rows can miss each added test. For each of the fifteen graphs the extended records are all nonempty, even for R, and no six are pairwise disjoint. This excludes R in every case.

---

# The last cut at degree seven

## Seven rows need at least forty entries

### 592   Testing the enlarged rows

After §591 all records on sixes are nonempty. In increasing mask order, extend a list by each row whose record misses the union of previous records. Across all graphs 16,709 lists reach length seven. Checking j + r ≤ 7 on every independent set leaves just 74 lists on ten graphs.

The table uses indices starting at zero in the order of the family in §152. Each triple of counts gives the number of lists forcing 40, 41 and 42 entries, respectively.

| Index | Counts | Index and counts |
| 0 | 0, 0, 4 | 9     (5, 8, 0) |
| 2 | 1, 4, 2 | 10    (8, 8, 0) |
| 5 | 2, 8, 0 | 314   (0, 0, 1) |
| 6 | 4, 4, 2 | 319   (0, 0, 2) |
| 8 | 2, 8, 0 | 328   (0, 0, 1) |

### 593   Recovering the budget

The totals are 22, 40 and 12. Even the minimum of 40 exceeds 38. This raises the last lower bound of §574 to 39.

The calculation in forced83.py splits the lists by successive masks and reproduces the Lean source. As a separate check, forced83_direct.py tests each individual entry by deleting it. For each subset of the seven positions, add its size to the independence number on the vertices missed by those rows. If any sum exceeds seven the deletion is impossible. The counts agree. Lean verification is pending.

---

# Six units above a steeper line

## Degree five occurs at most once

### 594   Summing the new bounds

For H of order 27 and size 83, the four lower bounds on c at degrees 4 through 7 are now 61, 53, 46 and 39. Subtract 12d + 92 from 2c + 2d². The differences are at least 14, 4, 0 and 0, respectively. As in §576, their sum is

> 15 × 166 − 27 × 92 = 6.

Thus the minimum degree is at least five and there is at most one vertex of degree five. The degree counts in order from four to seven are either (0,0,23,4) or (0,1,21,5).

### 595   A unique walk if one exists

In the triangle-free residual Q of order 34 with independence cap eight, call a vertex tight if it has degree six and its closed neighborhood deletion leaves 83 edges. The graph left satisfies §594.

Suppose a walk of length two goes from a tight u to another vertex v of degree six. By triangle freedom v survives the deletion. It loses at least the middle vertex of the walk, so it must have degree five in the graph left. There is at most one such v, and it loses just one neighbor. This proves uniqueness of both the destination and the middle vertex.

In particular, no vertex sees three distinct degree-six vertices including a tight one. Also, among seven degree-six vertices there cannot be six tight ones. Keep all neighbors of the seventh and, at each of the six, only neighbors not shared with any of the other six vertices. These seven disjoint sets need at least 6 + 6 × 5 = 36 places in Q.

---

# Seven triples with no missed vertex

## The leaves cannot receive spare

### 596   The reduced question

Suppose the long test at 126 through 130 edges has excess E = s + 2t + p − 68 equal to seven. By §§346 and 370 we have 127 ≤ e ≤ 129 and seven triples T, with no larger labels. Even with all eight blanks allowed, s ≥ 34 − 8 + 14 = 40. Recall that a positive vertex carries at least two marks. All seven triples have degree six by §§530–531.

If each positive vertex sees T, then T induces a path on three vertices and two isolated edges by §370. This includes every case with e ≥ 128 by §371. The four ends of the isolated edges are tight. Every vertex paying spare sees one end of each edge by §531.

### 597   Six tight vertices

A payer adjacent to either leaf of the path would see three distinct triples including a tight end. This contradicts §595. Thus neither leaf receives any spare. Each has one triple neighbor and needs at least 129 − e units by §368. Hence e = 129.

By §530 deleting either leaf and its neighbors leaves 129 − 48 + 2 = 83 edges. Both leaves are tight, as are the four ends. This contradicts §595 on the seven triples. Thus some positive vertex x misses T, and e = 127.

---

# When a positive vertex misses T

## A small block must supply two leaves

### 598   A missed triple

At e = 127 write n for the number of triple neighbors and Z for the sum of spare on the neighbors. A triple needs 2n + Z ≥ 4. By §530 all spare outside x is on its neighbors.

If x is a triple, it is tight. Any other triple with n ≤ 1 needs a payer. This gives a walk of length two from x. By §595 there is at most one such triple, with just one paying neighbor. A payer supplies at most three units since the minimum degree in Q is five. Thus n = 1. There is no second isolated triple and no isolated edge in T.

Every double sees another triple besides x by §396. Hence every triple other than x lies in a block with a center, and every double fits a side of such a block. One block would give s ≤ 36 + 3 by §580, impossible. Two distinct center blocks each use at least three of the seven triples, so one is a path of order three. Its two leaves contradict uniqueness above.

### 599   A missed double

If x is a double then x pays one. By §397 every other positive vertex sees T and there is no isolated edge. Once again there are two center blocks and one is a path of order three. This reasoning includes the case where x is the only double.

Each leaf needs two of the remaining three units. By §582 they share a payer besides their center, and at least one leaf is tight. From that leaf there are two walks of length two to its sibling, one through the center and one through the payer. This contradicts §595 and finishes the exclusion.

---

# Excess at most six

## Eighteen fewer combinations in the long test

### 600   The two families

Sections 596–599 remove excess seven. Together with the higher exclusions this yields s + 2t + p ≤ 74 throughout the sparse long test. The last eighteen combinations of §589 at excess seven are as follows.

| Edges | Doubles | (t,p,s) | Range of t |
| 127 | 1 | (t,26 − t,49 − t) | 2 to 6 |
| 128 | 1 | (t,26 − t,49 − t) | 3 to 6 |
| 127 to 129 | 0 | (t,27 − t,48 − t) | 3 to 5 |

The replay rare_limits.py checks the local counts and all eighteen differences. None was excluded separately by §§263–264.

### 601   Scope of the result

The counts at 126 through 130 edges are 398, 369, 293, 194 and 91. They total 1,345 in source or 1,339 with §§263–264. These count necessary conditions on the parameters. Section 594 also restricts the graph after each tight deletion.

---

# Weighting the last vertex of a walk

## A sharper restriction at a deletion leaving 83 edges

### 602   The middle vertex

In the sparse residual Q write d for degree, e for the edge count and c for the number of sevens, that is, vertices of degree seven. Define the loss at z by w(z) = 8 − d(z). A six x is tight when deleting it and its neighbors leaves 83 edges. Put b(y) = 1 on fives and on sixes that are not tight, and zero elsewhere.

The sum W(y) of the losses of the neighbors of y satisfies

> W(y) ≥ 137 − e − d(y) + b(y).

Indeed, by triangle freedom the deletion at y removes the sum of the degrees of its neighbors. The four floors in §246 give the bound, including the extra unit for a five. At a non-tight six use 84 in place of 83.

Start at a tight six x. Give each walk x,y,z with z distinct from x weight w(z). Its middle vertex y contributes W(y) − 2. The six middle vertices have degree sum e − 83, so the total is at least 893 − 7e plus the sum of b over the neighbors of x.

### 603   The last vertex

Every last vertex z survives the deletion at x. If its remaining degree is r, it occurs d(z) − r times. By §594, r ≥ 5 with equality at most once. For 5 ≤ r ≤ d ≤ 8,

> (d − r)(8 − d) ≤ [d = 7] + 2[r = 5].

Let j count the neighbors of x of degree seven. None can be a last vertex. Thus the total is at most c − j + 2. In particular

> c ≥ 891 − 7e + j + the sum of b over the neighbors of x.

---

# Five vertices of degree at most six

## The rest of the argument concerns 126 edges

### 604   No tight six

Let a,b,c count fives, sixes and sevens respectively, using b without an argument for a count. We have 3a + 2b + c = 20. Suppose a + b ≥ 5, so c ≤ 10. At a tight six x the neighbor losses sum to 48 − (126 − 83) = 5. Section 603 requires at least nine sevens and allows at most one neighbor of x that is a seven, a five or a non-tight six.

If c ≤ 9, no such neighbor is allowed. Tight sixes and eights alone cannot give the odd sum five. If c = 10 then a = 0. The only possibility is two tight sixes, one seven and three eights.

In particular each of two tight neighbors of x has another tight neighbor besides x. This gives two walks of length two from x to other sixes, with distinct middle vertices even if the ends agree. Section 595 forbids this.

### 605   The two distributions

Write W for the neighbor loss sum of §602. At every vertex,

> d + W ≥ 11 + [d ≤ 6].

The left side sums to 252 plus the sum of d(8 − d), or 392 − 6a − 2b. The right side sums to 374 + a + b. Hence 7a + 3b ≤ 18. With a + b ≥ 5 we obtain just two possibilities.

| Sixes | Sevens | Eights | Slack |
| 5 | 10 | 19 | 3 |
| 6 | 8 | 20 | 0 |

There are no fives. Slack denotes the sum of the differences in the displayed inequality. In the second case every local inequality is an equality.

---

# From excess to degree counts

## Accounting for labels of size four before using the distributions

### 606   Excess cannot exceed a + b

Let E = s + 2t + p − 68 and let B count four-mark labels. For a vertex with i marks use the local inequality

> 2 max(2,i) + f ≤ 4 + 2[d ≤ 6] + 2[i = 4],

where f is the positive part of 7 − d for i ≤ 2 and zero for larger labels. This follows from d ≥ 5 and d + i ≤ 9. The sum of f is at least 2B. Indeed, a four-mark vertex has degree five, its neighbors have at most two marks and their degrees sum to at most 126 − 93 = 33. Their deficit below seven is at least 35 − 33. Two fives have disjoint neighborhoods by §189.

Summing cancels the term 2B and gives E ≤ a + b. Thus at E ≥ 5, §§604–605 apply. All labels have size at most three and exactly E vertices are triples. Each triple has degree six.

### 607   Six sixes

Suppose the second distribution in §605 holds. Write T for the sixes and R for the sevens. Let M,N be their internal degree sums and h the number of edges between them. Write n,j for the numbers of neighbors in T,R. The quantity W = 2n + j is 6 on T, 4 on R and 3 elsewhere. Summing on T and R gives

> 2M + h = 36,     2h + N = 32,     N + 40 = 4M.

Thus M ≥ 10. Equality makes R an independent eight. The sixes then send 36 − M − h = 10 edges to eights. Each eight sees at most one six, and if it does it sees just one seven. Two of these ten eights share that unique seven. They are nonadjacent and can replace it in R, giving an independent nine. Since M is even, M ≥ 12.

---

# The sixes span six or seven edges

## The upper bound uses walks inside T

### 608   At most two sevens miss T

For x in T let n be its degree inside T and let F be the sum of the internal degrees of its neighbors there. We have n ≤ 3 by §607, hence F ≤ 3n. Among the walks counted by F there are n returns. Each of the 5 − n possible other ends admits at most two walks by §189. Thus F ≤ 10 − n.

For n from zero to three these bounds imply F + 4n ≤ n² + 10. Summing cancels the sums of F and n². Thus 4M ≤ 60. By parity M ≤ 14, so N ≤ 16. Three sevens missing T would each see four sevens. At most two edges can lie within the three. They would account for at least ten distinct edges in R, more than N/2.

### 609   Excluding six units of excess

At E = 6 the triples are exactly T by §606. Adjacent triples have complementary labels. If one complementary block and its remainder are both nonempty, each has size at most five. There are no edges between them. Adding the bounds of §326 gives 3M + 16 ≤ 48, contradicting M ≥ 12.

Thus all triples use one partition of the marks into two threes. A label fitting neither side is a double and cannot see a triple. Its degree is at most seven and it is outside T, so it is a seven. Section 608 allows at most two exceptions. The labels fitting the partition contribute at most 36 incidences by §317. Hence s ≤ 40.

Section 272 requires s ≥ 40. At equality §278 gives 2t + p ≤ 32, whereas E = 6 requires 34. With §601 this proves E ≤ 5 at 126 edges.

---

# Five triples and ten remaining units

## A sixth six can carry two of the units

### 610   The remaining weight

Now let E = 5. In §§610–615 use T for the five triples and M for their internal degree sum. Remove their weight from w, writing u = 0 on T and u = w elsewhere. The total of u is ten. Write j(x) for the sum of u on the neighbors of x and n(x) for the number of its neighbors in T. Thus W = 2n + j.

Let h be the sum of j on T and N the sum of u times j over all vertices. Each edge contributes twice the product of the remaining weights to N. Since W ≥ 6 on T we have 2M + h ≥ 30. Reversing the incidences gives

> 2h + N = the sum of uW over all vertices.

### 611   What the remaining units can pay

With b the number of sixes, we claim

> 2h + N ≤ 38 + b,     hence N + 22 ≤ 4M + b.

For b = 5 the ten remaining units are on the sevens. Each needs W ≥ 4. The total slack in §605 is three, giving at most 43. For b = 6 the eight sevens have W = 4 and the sixth six outside T has W = 6 with weight two. This gives 44.

Thus M ≥ 6 when b = 5, using parity. When b = 6, deleting one six from §607 removes at most three edges, again giving M ≥ 6. Section 280 bounds M by ten. As in §326, three nonempty parts with no edges between parts would give 3M + 24 ≤ 40. Thus at most two complementary blocks occur.

---

# Doubles missing the five triples

## The internal weights count each edge twice

### 612   A charge for missed doubles

A double x with no neighbor in T has u(x) ≥ 1 and j(x) = W(x) ≥ 4. Let C be any k such doubles and P their internal degree sum. We have

> 8k ≤ N + P.

Indeed the sum of j on C is at least 4k. On an edge with just one end in C, twice its contribution to that sum is at most twice the product of the weights. With both ends in C and weights r,s ≥ 1, use r + s ≤ rs + 1. This proves the claim, since P counts each internal edge twice.

By §611, N ≤ 24. For five missed doubles the triangle-free product bound gives P ≤ 12, too little. If all triples use one block, any label fitting neither side must be a missed double. Section 317 now gives s ≤ 36 + 2 × 4 = 44.

### 613   A miss requires four edges in T

Suppose M = 6. Then N ≤ 7 at b = 5, already too small for one miss. At b = 6 we have N ≤ 8. But each neighbor of a missed double x with positive remaining weight has positive j, since it sees x. It also has even j, since W is four or six there and j = W − 2n. These neighbors thus contribute at least 2j(x) to N. Adding x itself gives N ≥ 3j(x) ≥ 12.

Consequently any missed double forces M ≥ 8. For two nonempty blocks §326 gives 3M + 16 ≤ 40. Equality holds and each block of size l has internal degree sum m with 3m + 8 = 8l. Hence the sizes are one and four, the latter spanning four edges.

---

# The four triples on a square

## The common neighbor bound prevents repeated payments

### 614   At most four units outside the partition

The four triples of §613 induce a square. Indeed removing any vertex leaves at most two edges, so each internal degree is at least two. A vertex off the square sees at most one of its vertices. Adjacent vertices cannot share a neighbor. Opposite vertices already have the two allowed by §189.

Sum W over the square. At least 24 units are needed. Each of its four vertices contributes twice its loss of two, or sixteen units in all. Outside the square, at least eight units must be supplied and none can be counted twice. The square and its neighbors therefore carry at least 8 + 8 of the twenty units of loss in Q.

Every label there fits the partition of the square, since adjacent labels are disjoint. A label fitting neither side has size i ≥ 2, hence i ≤ 2(i − 1) ≤ 2w. Such labels contribute at most eight incidences. With §317 this gives s ≤ 44.

### 615   All possibilities at excess five

One block was handled in §612. With two blocks, if each double sees a triple then every label fits a side of at least one of the two partitions. Section 317 gives s ≤ 44 directly. If a double misses all triples, §§613–614 give the same result. This proves

> At 126 edges, E ≤ 5 throughout and E ≤ 4 for s ≥ 45.

The argument used the degree distribution on the entire residual. In particular the proof at five triples allows a sixth six with an empty, singleton or double label.

---

# Sixty-four fewer combinations

## The sparse test at 126 edges

### 616   The exact differences from §601

For each number t of blanks the table gives the removed incidence counts s. The singleton count is p = 68 + E − 2t − s.

| Blanks | At E = 6 | At E = 5 |
| 1 | 48 | 47 to 48 |
| 2 | 46 to 48 | 45 to 48 |
| 3 | 44 to 48 | 45 to 48 |
| 4 or 5 | 42 to 48 | 45 to 48 |
| 6 | 42 to 47 | 45 to 48 |
| 7 | 42 to 46 | 45 to 47 |
| 8 | 43 to 45 | 45 to 46 |

The replay walk_limits.py checks the local arithmetic and enumerates the small induced graphs. It finds all 37 and 27 differences. None was removed separately by §§263–264.

### 617   Scope of the result

At 126 through 130 edges the long test retains 334, 369, 293, 194 and 91 combinations. These necessary conditions leave 1,281 in source or 1,275 with §§263–264. The endpoint counts remain 30 and three, or 28 and three with §§192–195.

Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---

# Two sides of a triple block

## Counting the places left for smaller labels

### 618   Neighbors on both sides

Continue at 126 edges and E = 5 with the notation of §§610–613. A complementary block consists of all copies of a three-mark label K and its complement. Write a and c for the two multiplicities, l = a + c for the order, m for the internal degree sum and q for the number of vertices whose labels fit neither side.

For either side count the vertices with at most two marks contained in that side and with no neighbor among its copies. Any independent set of these vertices can be extended by all copies on that side. Its extended size is at most six, since the labels use at most three marks. Thus on the side with a copies the count is below the Ramsey cutoff for independence cap 6 − a. Write r(a) for that cutoff. For a = 1,2,3,4 the values are 18,14,9,6.

A nonempty smaller label fitting a side is counted there by disjointness of adjacent labels. A blank omitted by both counts has neighbors on both sides. These form one of the ac − m/2 missing opposite pairs. Each pair has at most two common neighbors by §189.

### 619   The cost of a large block

For l = 4 or 5 and m positive we have a,c ≥ 1 and

> 34 ≤ q + l + r(a) + r(c) − 2 + 2ac − m.

For l = 4 the maximum of r(a) + r(c) + 2ac is 36. For l = 5 it is 35. Both cases give m ≤ q + 4. Counting the two sides separately is important here. A blank may fail to fit the extension on one side and still count on the other.

---

# Two trees on five triples

## The degree-eight vertices limit the multiplicities

### 620   Exactly three edges

Suppose one block contains T. Every vertex counted by q is then a missed double. By §612, q ≤ 4, so M ≤ 8. Now §611 gives N ≤ 16. Three misses would require 24 ≤ N + 4 by §612 and triangle-freeness. Hence q ≤ 2 and M ≤ 6. Since M ≥ 6, §619 forces at least two misses, contradicting §613.

There are at most two blocks by §611 and the small-block bound. A square block would have q ≥ 4. The fifth triple is among those q vertices. Its loss is two and each of the others costs at least one. Only four units are available by §614. This excludes the square. Each of the two blocks now has at most its order minus one edges. Together they need three, so both are trees, M = 6 and every double sees T by §613.

### 621   No independent four in T

Write b for the number of sixes. If b = 6 the extra six sees three members of T. Indeed §607 requires at least six edges among the sixes and limits each internal degree to three. These six edges include the three on T.

Each triple sees at most as many eights as sixes, since its six neighbors supply W ≥ 6. There are 14 + b eights. Four independent triples see at most three of them for b = 5 and at most six for b = 6, by counting edges among the sixes. At least fourteen eights remain. They contain an independent five, giving nine with the four triples.

Consequently no label has three copies. They could be joined by a triple in the other block. The trees are a path of order four and an isolated vertex, or paths of orders three and two.

---

# Contacts with the five triples

## A single contact costs at least two units

### 622   An independent pair spends the budget

Call a double with exactly one neighbor in T a single-contact double. It has u ≥ 1 and W ≥ 4, hence j ≥ 2. By §611, N ≤ 2 + b. There are at most three such doubles for b = 5 and four for b = 6.

For any k of them with internal degree sum P, the edge count of §612 gives 4k ≤ N + P. Thus an independent set of them has size at most two. An independent pair requires b = 6. Every further single-contact double must meet both, since taking the three requires P ≥ 4.

### 623   Two copies and one more place

Two equal triples are on the same side of a path of order three or four. They have a common opposite neighbor. By §189 at most one further vertex sees both. In particular each repeated label accounts for at most one double seeing both copies.

A double meeting only one block sees only one side of it, because its label is nonempty. Thus if it has two or more contacts, it sees precisely two identical copies. There are at most two repeated labels altogether.

In the split of orders three and two only the two leaves of the longer path repeat. If b = 6, the extra six sees an independent three in T. It must see both leaves and one end of the isolated edge. This uses the remaining common neighbor of the leaves. Even if the extra six is a double, it meets both blocks.

---

# The two intersections of size two

## Where a double can meet both blocks

### 624   Counting the shared labels

Orient the two partitions by choosing sides K,J with intersection of size two. This is possible since they are distinct. Their complements also meet in two marks. Call the two intersections of size two the large cells. Each of the other two intersections has size one. Every label fits at least one partition by §620, so each row at a mark of a large cell has length at most seven by §317.

Let H count doubles fitting both partitions. Such labels are exactly the two large cells. Each triple contains exactly one large cell. If the two rows at each large cell have at most three common entries, the five triples leave room for H ≤ 1.

### 625   The two smaller paths

Write D for the number of doubles. Counting vertices and incidences gives D = s + t − 44. In the split of orders three and two,

> D ≤ 4 + H.

Indeed, a double meeting both blocks fits both partitions. The remaining doubles either have one contact or use the repeated pair. For b = 5 there are at most three of the first kind and one of the second. For b = 6 there are at most four of the first kind and none of the second by §623.

For orders four and one the same count initially gives D ≤ 6 + H. We will improve it at s ≥ 42. First we estimate H from the restoration of four marks.

---

# Transferring the charge between cells

## Four common entries force doubles on the opposite side

### 626   Restoring four marks

Take two rows of length at most seven with at least four common entries. Their union U has order at most ten. Delete U and restore the four other marks. The resulting graph of independence cap seven has order 38 − |U|, hence at most 28. Thus |U| = 10, exactly four entries are common and only the six exclusive entries can support edges in U. They span at most nine edges.

Let h sum degree plus label size over U. The restoration has at least 93 edges, so 93 ≤ 126 + s − h + 9. Each vertex of U carries a mark. Its degree plus label size plus u is at least nine, or ten for a double. Outside U each double still consumes at least one unit of u. For any set S disjoint from U, writing D(S) for its doubles, we get

> 90 + D + u(S) − D(S) ≤ h + 10,     t + u(S) ≤ 6 + D(S).

Here u(S) sums u over S. Taking S empty excludes four common entries for t ≥ 7.

### 627   Six blanks and the smaller paths

Suppose t ≥ 6 in the split of orders three and two. Each large cell belongs to one endpoint of the isolated edge. If four entries share the cell, take S to be the neighborhood of that endpoint. It misses U and has u(S) ≥ 4 since the endpoint has one triple neighbor. Thus at least four doubles see the endpoint. At most two have just one contact by §622. The others meet both blocks and must carry the opposite cell.

That cell already has at least two triples. Hence it too has four entries and forces two doubles back in the first cell. This would require at least nine places for the five triples and four doubles. Only eight exist. Thus H ≤ 1 and D ≤ 5 in this split.

---

# The isolated triple

## Two crossing doubles determine three marks

### 628   The labels outside the larger block

Suppose the block for K has order four, with isolated triple z in the other block. Let C consist of doubles fitting neither side of K. Every member sees z and no other triple. Thus C is independent and has at most two members. All labels apart from z and C fit the partition for K. By §317,

> s ≤ 36 + 3 + 2|C| ≤ 43.

Suppose s ≥ 42. Then C contains two doubles. Their labels lie in the complement of the label of z. If the labels were identical, delete z and examine the six rows. At each mark outside the repeated double, the row uses marks of just one side of K. Its length is at most six. At each of the two exceptional marks the repeated label adds at most one mark to this side. Each such row has length at most seven. Restoring z gives at most 4 × 6 + 2 × 7 + 3 = 41 incidences.

### 629   The second bound on doubles

The labels on C therefore cover all three marks outside the label of z. Every other single-contact double sees both members of C by §622. Its label lies inside the label of z. Since it also fits the partition for K, it contributes to H.

Count the two members of C first. Of the remaining doubles, those meeting both blocks and those having one contact all contribute to H. The others use the two repeated pairs of the longer path, at most one double each by §623. Thus D ≤ 4 + H also in this split whenever s ≥ 42.

---

# Six more exclusions at 126 edges

## Fifteen combinations remain at excess five

### 630   The new bounds

At E = 5 and t ≥ 6 the isolated triple gives s ≤ 43. In the other split §627 gives D ≤ 5 and hence s ≤ 49 − t ≤ 43. For t ≥ 7 we have H ≤ 1 by §§624 and 626. Then D ≤ 5 by §§625 and 629 if s ≥ 42, and directly from t ≤ 8 if s ≤ 41.

> At E = 5,     t ≥ 6 implies s ≤ 43,     t ≥ 7 implies t + s ≤ 49.

With p = 73 − 2t − s the exact differences from §617 are

| Blanks t | Removed s | Removed p in the same order |
| 6 | 44 | 17 |
| 7 | 43, 44 | 16, 15 |
| 8 | 42, 43, 44 | 15, 14, 13 |

### 631   Remaining scope

The replay opposite_limits.py checks the small graphs, the label counts and the differences. The long test at 126 through 130 edges retains 328, 369, 293, 194 and 91 combinations, giving 1,275 in source or 1,269 with §§263–264. These are necessary conditions. The endpoint counts are unchanged.

Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Tranche 87 is partial. Lean is UNVERIFIED.

---

# Three independent sixes

## A second use of the four-row test

### 632   Fifteen distinct neighbors

In a triangle-free graph Q of order 34 and independence cap eight, let x,y,z be independent vertices of degree six. Each pair has at most two common neighbors by §189. If each pair has at most one, the union of the three neighborhoods has size at least 18 − 3.

Otherwise suppose x and y share two neighbors. Delete x,y and their neighborhoods. The vertex z survives. By §566 it retains at least five neighbors, since retaining four would require original degree eight. Thus z adds at least five vertices to the ten in the union for x and y.

> Three independent sixes in Q have at least fifteen distinct neighbors.

This bound needs neither labels nor the edge count of Q.

### 633   Separating the sevens

Now take 126 edges and excess five. Let S be the set of all sixes, R the set of sevens and B = |S|. By §§605–606, B is five or six, |R| = 20 − 2B, and the five triples T lie in S. For v in S write k(v) for its number of neighbors in S, R(v) for its neighbors in R, r(v) = |R(v)| and h(v) for its number of neighbors of degree eight. Then

> k(v) + r(v) + h(v) = 6,     2k(v) + r(v) ≥ 6.

The inequality follows from §605. It gives h(v) ≤ k(v) and is an equality when B = 6.

---

# How many sevens can be shared?

## The split into paths of orders three and two

### 634   Two inequalities for a union

For I ⊆ S, write K(I) and r(I) for the sums of k and r on I. Let U(I) be the union of R(v) over I. When I is an independent three, count its neighbors by degree. At most B − 3 are sixes, exactly |U(I)| are sevens, and the eights number at most the sum of h on I. By §632 this gives

> 18 ≤ B + |U(I)| + K(I),     r(I) + K(I) ≤ B + |U(I)|.

For the first inequality use h ≤ k. For the second use the exact sum 18 − K(I) − r(I). Thus there are at most B − K(I) repeated contacts with the sevens.

### 635   An edge missed by a pair

Suppose independent triples x,y miss both ends a,d of an edge in T. Apply the second inequality to xya and xyd, writing a list of letters for a set. The two unions have intersection R(x) ∪ R(y), since a,d have no common neighbor. Their sizes sum to at most |R| + r(x) + r(y). Canceling one copy each of r(x),r(y) gives

> r(xyad) + 2K(xy) + K(ad) ≤ 2B + |R| = 20.

But r(xyad) ≥ 24 − 2K(xyad), so K(ad) ≥ 4. In the smaller paths of §621 take x,y to be the two leaves and a,d the isolated edge. Each end has just one neighbor in T. At most one can meet the extra six, so K(ad) ≤ 3. This excludes that split.

---

# The path and the isolated triple

## Counting three unions together

### 636   The extra six is necessary

The only remaining shape from §621 is a path x,b,c,y in that order and an isolated triple z. Orient the path so that k(x) ≤ k(y). For xyz the first inequality of §634 gives K(xyz) ≥ B − 2. If B = 5 we would have K(xyz) = 2. Hence B = 6, K(xyz) ≥ 4 and |R| = 8.

The sixth six v meets three triples by §621. Therefore K(T) = 6 + 3 = 9 and r(T) = 30 − 2K(T) = 12. Along any edge at most one end meets v.

### 637   The three independent sets

Apply §634 to xcz, byz and xyz. The intersection of the first two unions lies in R(z) ∪ (R(x) ∩ R(y)). Indeed, away from R(z) a member of both unions must meet one of x,c and one of b,y. Three of these four pairs are edges.

Add the size of U(xyz), at most r(x) + r(y) − |R(x) ∩ R(y)| + r(z). The three union sizes therefore sum to at most

> 8 + r(x) + r(y) + 2r(z).

Summing the second inequality of §634 and canceling the extra copies of r gives

> 12 + 9 + k(x) + k(y) + 2k(z) ≤ 18 + 8.

---

# Where the sixth six attaches

## Two uses of equality

### 638   The five internal degrees

We have K(xb) ≤ 4 and K(cy) ≤ 4, since at most one end of each edge meets v. As K(T) = 9, the isolated z meets v. The bounds K(xyz) ≥ 4 and k(x) + k(y) + 2k(z) ≤ 5 now force k(x) + k(y) = 3. Each endpoint has at most two neighbors in S. The orientation fixes k(x) = 1 and k(y) = 2. Both edge bounds must be equalities.

| Vertex | k | r |
| x | 1 | 4 |
| b | 3 | 0 |
| c | 2 | 2 |
| y | 2 | 2 |
| z | 1 | 4 |

Thus v meets b,y,z and misses x,c. In the last column use r = 6 − 2k.

### 639   The two sevens at c

The independent set xcv has K = 6. By the second inequality of §634 no seven is counted twice. In particular R(x) and R(c) are disjoint. For xyz we have K = 4. By the first inequality its union contains all eight sevens.

A member of R(c) misses y by triangle freedom. It misses x by the disjointness just proved. Thus it meets z. Having two neighbors of degree six, it sees no seven by the equality at sevens in §607.

---

# Excess at most four at 126 edges

## The last fifteen combinations at excess five

### 640   Seven vertices using three marks

Take b, the four members of R(x) and the two of R(c). The sets are disjoint. The first four sevens are independent because they see x. The last two see no sevens. The middle triple b sees none of the six by triangle freedom.

Both x and c have the label complementary to that of b. Every neighbor of either has a label contained in the label of b. Hence the seven independent vertices use only three marks, contradicting §35. Together with §609 this proves

> At 126 edges in the long test, s + 2t + p ≤ 72.

### 641   The remaining scope

Here are the differences from §631, with p = 73 − 2t − s.

| Blanks t | Removed s | Removed p in the same order |
| 3 | 43, 44 | 24, 23 |
| 4 | 41 to 44 | 24 to 21 descending |
| 5 | 41 to 44 | 22 to 19 descending |
| 6 | 41 to 43 | 20 to 18 descending |
| 7 | 41, 42 | 18, 17 |

The replay leaf_five.py checks 37,224 multisets of contacts from sevens to sixes. Only two pass the test of fifteen neighbors, and both force the independent set of §640. The long test retains 313, 369, 293, 194 and 91 combinations at 126 through 130 edges, totaling 1,260 or 1,254 with §§263–264. Both searches of §255 remain external. The endpoint counts are unchanged. All four formal tests and general Erdős #151 remain open. Lean is UNVERIFIED.

---
# A floor independent of the marks

## Two exceptional deletions at 126 edges

### 642   A line of slope ten

Let Q be any triangle-free graph of order 34 with independence number at most eight. Delete a vertex of degree d and all its neighbors. Write c for the number of edges left. By §246 the following table gives the floors and the least possible surplus 2c + 2d² − 10d − 178. The degree is at most eight by triangle freedom and at least five by the order bound of 28 for cap seven.

| Degree | Edges left | Surplus at the floor |
| 5 | 93 | 8 |
| 6 | 83 | 0 |
| 7 | 74 | −2 |
| 8 | 65 | 0 |

At 126 edges the sum of the surpluses is (34 − 10) · 252 − 34 · 178 = −4 by §22. Only a seven leaving exactly 74 edges gives a negative term. There must be at least two such vertices.

### 643   The extension question

Consider just one of those vertices. Its deletion leaves a graph H on 26 vertices with 74 edges and cap seven. Each neighbor of the vertex gives an independent row in H. Any two rows must together meet every independent seven in H. Otherwise the seven and the two neighbors form an independent nine in Q.

We shall exclude even six rows with this property. The calculation needs no information on the intersections of the rows with the marks. The distinction between the graph H itself and its possible extensions is essential here, as it was at 73 edges in §161.

---
# Two smaller deletion problems

## One new family supplies the middle branch

### 644   Choosing the roots

At order n with e edges choose a line ad + b with (n − a) · 2e < nb. By §22 some root has 2c + 2d² < ad + b. Write q = n − d − 1. At (n,e) = (26,74) take (a,b) = (6,114), giving 2,960 < 2,964. The cap after deletion is six. For q from 18 to 23 the lower bounds are 30, 37, 44, 51, 57, 66 by §§22 and 143. Larger q are excluded. The strict inequality leaves

> (q,c) = (21,51–52), (20,44–46) or (19,37–38).

Only (20,46) requires a new family. For this graph take (a,b) = (7,60), giving 1,196 < 1,200. The cap after deletion is five. For q from 13 to 17 use the floors 15, 20, 25, 32, 38 of §§22–23 and 137. This leaves (15,25–27) and (14,20–22).

### 645   Restoring the neighbors

Start with each smaller graph in the indicated families. Restore d independent neighbors of the root. Their rows in the smaller graph are independent sets with total size e − c − d. Order them by size and then by mask, permitting equal rows. For the original cap k, every independent j-set in the smaller graph must be missed by at most k − j rows. This is sufficient too. An independent set avoiding the root consists of such a set together with some of the rows missing it, viewed as vertices. A set containing the root cannot use a neighbor.

The replay computes independence numbers for all induced subsets by omitting or taking one vertex. For every subset of restored neighbors it adds their number to the independence number on the vertices they all miss. This checks the same condition as §142.

---
# Numbering the graphs of order twenty

## Local lists keep the target index small

### 646   The family at 46 edges

Here and in §648, the first two columns specify a smaller graph family. The next two count the input numberings and those admitting a restoration. Lists count all surviving row tuples. Images count different output adjacency tables after renumbering, within that branch.

| Vertices | Edges | Inputs | Used | Lists | Images |
| 15 | 25 | 1 | 1 | 2,060 | 206 |
| 15 | 26 | 7 | 7 | 16,820 | 5,820 |
| 15 | 27 | 101 | 100 | 72,097 | 9,936 |
| 14 | 20 | 1 | 1 | 12,064 | 1,431 |
| 14 | 21 | 16 | 14 | 76,758 | 7,873 |
| 14 | 22 | 177 | 156 | 67,604 | 9,997 |

The 247,403 lists give 10,119 tables in the union. Each table must support a further check, now with five rows of total size 74 − 46 − 5 = 23.

### 647   What the numbering certifies

Partition the search by intervals of the first mask. For each interval supply its own list of numbered targets. The low ten bits of a code index that list. Successive five-bit fields give the source position of each target vertex. Check the order, distinct positions and adjacency on all ordered pairs. Match exactly one code to each returned tuple, in search order.

The Lean source joins adjacent intervals, starting at zero and ending with no upper bound. Each target carries the required property, here the next search on that very numbering. The argument needs coverage only. It makes no assumption about uniqueness of representatives or the correctness of a canonical labeling algorithm.

---
# Six rows cannot be restored

## The obstruction on 26 vertices

### 648   The family at 74 edges

Use the same convention as in §646. The 20-vertex family with 46 edges now appears as an input. Its 358 productive members give 4,967 lists.

| Vertices | Edges | Inputs | Used | Lists | Images |
| 21 | 51 | 4 | 4 | 1,153 | 659 |
| 21 | 52 | 70 | 66 | 1,108 | 909 |
| 20 | 44 | 15 | 12 | 3,403 | 1,452 |
| 20 | 45 | 479 | 262 | 5,531 | 1,618 |
| 20 | 46 | 10,119 | 358 | 4,967 | 1,330 |
| 19 | 37 | 11 | 0 | 0 | 0 |
| 19 | 38 | 417 | 28 | 5,951 | 1,545 |

There are 22,113 lists and 1,625 different tables in the union.

### 649   Disjoint signatures

Enlarge each row of §643 to a maximal independent set in H. This preserves the pair condition. Record for each enlarged row the independent sevens it misses. Every such signature is nonempty in the replay, so no enlarged row may repeat. The required signatures must be pairwise disjoint.

The replay finds maximum size four for a disjoint family on 1,382 tables and five on the other 243. The Lean source asks only for the exclusion of six. Together with §161 this raises the cut floor to 75 whenever at least six neighbors were deleted. Hence every surplus in §642 is nonnegative and 24 · 2e ≥ 34 · 178.

> Every triangle-free graph of order 34 and cap eight has at least 127 edges.

---
# Restrictions on the other tests

## A smaller part of the pocket and a pointwise degree equality

### 650   Fifteen outsiders

In the short test the whole graph Q now has at least 127 edges. The small cut in §255 needs between 75 and 79 edges inclusive. In the special case with 80 edges, the four independent centers of §250 have seven neighbors each, leaving 52 edges among the 22 outsiders.

Take the independent seven I containing all six pair vertices and write D for the other fifteen outsiders. Each member of D sees I by the cap of seven. Two meeting I just once at the same vertex would be nonadjacent by triangle freedom and could replace that vertex in I. Thus at most seven have a single contact. At least 2 · 15 − 7 = 23 edges join D to I, leaving at most 29 inside D.

The seventh member of I sees a center and has degree at most seven in the cut. It sends at most six edges to D. Thus the six pair vertices send at least seventeen edges to D.

### 651   Saturation at the endpoints

For a vertex of degree d carrying i marks put u = d + max(1,i). The degree bounds d ≤ 8 and d + i ≤ 9 give u ≤ 9. Since t counts blanks and s counts incidences, the sum of 9 − u over Q is 306 − 2e − s − t. Thus every u equals nine when s + t = 44 at 131 edges or 42 at 132 edges.

All three entries at 132 edges have this equality. The excess E counts the marks beyond two on each label. It is 0, 0 and 1 in the order below, so the last entry alone has a triple. Blanks and singletons have degree eight, doubles seven and triples six.

| Blanks | Singles | Incidences and counts of sixes, sevens, eights |
| 2 | 24 | 40 gives (0, 8, 26) |
| 3 | 23 | 39 gives (0, 8, 26) |
| 3 | 24 | 39 gives (1, 6, 27) |

---
# The sparse interval starts at 127

## What remains conditional

### 652   The difference from §641

At 126 edges the numbers removed at excess 0 through 4 are 70, 67, 64, 59 and 53. All 313 disappear. Of these, 312 passed §§263–264. No further numerical exclusion is counted from the new conditions on individual graphs.

| Edges | In source | With the external exclusions |
| 126 | 0 | 0 |
| 127 | 369 | 367 |
| 128 | 293 | 291 |
| 129 | 194 | 193 |
| 130 | 91 | 91 |
| Sparse | 947 | 942 |
| 131 | 30 | 28 |
| 132 | 3 | 3 |

The last column uses §§263–264 through 130 edges and §§192–195 at 131 edges. These are necessary conditions only.

### 653   Verification scope

The replay cut74.py uses replay74.cpp for the two searches and the signature test. The check floor127.py reproduces the arithmetic and the change in the parameter sets. Both searches of §255 remain external. All four formal tests and general Erdős #151 remain open. Tranche 89 is partial. Lean is UNVERIFIED.

---
# Two uses of the same deletion

## A common family on nineteen vertices

### 654   Looking below a line

Write d for a vertex degree, c for the edges left after deleting its closed neighborhood, and q for the order left. In a triangle-free graph of order n and size e, the sum of 2c + 2d² over the vertices is 2ne by §22. If (n − a)2e < nb, some vertex satisfies 2c + 2d² < ad + b.

First take n = 19, e = 39 and cap six. Use a = 4 and b = 62, giving 1,170 < 1,178. The order and edge floors at cap five leave the seven branches below. As in §646, restore d = 18 − q rows with 39 − c − d entries in total.

| Vertices | Edges | Inputs | Used | Lists | Images |
| 15 | 25 | 1 | 1 | 6,680 | 669 |
| 15 | 26 | 7 | 7 | 14,847 | 5,958 |
| 15 | 27 | 101 | 101 | 27,226 | 9,506 |
| 14 | 20 | 1 | 1 | 22,108 | 2,442 |
| 14 | 21 | 16 | 15 | 97,480 | 9,643 |
| 14 | 22 | 177 | 166 | 78,105 | 10,341 |
| 13 | 15 | 1 | 1 | 32,020 | 383 |

### 655   Two further tests on every image

The 278,466 lists give 10,447 different numbered tables in the union. Keep on each table both the test of five rows totaling 21 for §656 and the test of seven enlarged rows for §658. This permits using the same numbering certificates for both conclusions. Neither use needs a claim that the tables are pairwise nonisomorphic.

---
# The smaller cut at degree eight

## Seven neighbors cannot be restored

### 656   A second use of the line test

At n = 25, e = 65 and cap seven use a = 7 and b = 94. Here 2,340 < 2,350. The improved cap-six floors at orders nineteen and twenty remove the branches (19,36), (20,42) and (20,43). In the branch (19,39) the degree is five and there are 65 − 39 − 5 = 21 row entries. Use §655.

| Vertices | Edges | Inputs | Used | Lists | Images |
| 20 | 44 | 15 | 15 | 1,126 | 280 |
| 19 | 37 | 11 | 10 | 809 | 360 |
| 19 | 38 | 417 | 77 | 2,664 | 393 |
| 19 | 39 | 10,447 | 143 | 2,655 | 390 |
| 18 | 30 | 1 | 0 | 0 | 0 |
| 18 | 31 | 15 | 6 | 612 | 146 |

### 657   The extension condition matters

The 7,866 lists give 396 numbered tables. As in §649 enlarge each neighbor row to a maximal independent set. Two rows missing the same independent seven would give an independent nine after adjoining the two neighbors. The replay gives maximum compatible family sizes four, five and six on 5, 339 and 52 tables respectively. The Lean source tests the exclusion of seven.

Consequently a vertex of degree at least seven in a triangle-free graph of cap eight cannot leave a 25-vertex cut with 65 edges. Combining this with the old floor gives at least 66 edges. We use this conclusion only for cuts with the stated extension.

---
# An edge gained on twenty-seven vertices

## A bound without any extension assumption

### 658   A seven leaving 39 edges

Suppose a triangle-free graph on 27 vertices has cap seven and at most 85 edges. If a degree-seven vertex leaves 39 edges, it leaves a table from §655. Its seven rows have at most 85 − 39 − 7 = 39 entries.

Enlarge the rows and apply §590. For each independent j-set missed by 7 − j enlarged rows, any row meeting the set just once must retain that entry. Take the union of the forced entries separately in each row. Only 224 of the 10,447 tables admit any surviving lists of seven maximal rows. The forced totals are 40 on 200 lists, 41 on 450 and 42 on 150. This rules out the proposed cut.

### 659   The floor of 84

At exactly 83 edges, §594 and §658 give cut floors 61, 53, 46 and 40 for degrees four through seven. All satisfy

> 2c + 2d² ≥ 14d + 80.

But (27 − 14) · 166 = 2,158 < 2,160 = 27 · 80. This contradiction raises the floor from 83 to 84 for every triangle-free graph of order 27 and cap seven.

The replay cut65.py reconstructs the Lean files of §§654–658. A separate decoder checks 286,332 numberings across 11,210 input tables. The 695 split searches have 4,736 intervals. The decoder checks the endpoints of these intervals, the tuples, their sizes and order, and the adjacency tables under the recorded permutations. Coverage of all possible tuples still depends on the search.

---
# Degrees at 127 edges

## Three vertices of degree six at most

### 660   A line with twelve units left

For Q of order 34 and cap eight, the possible degrees run from five to eight. Sections 649, 657 and 659 give the following table with the order-28 floor.

| Degree | Cut floor | Minimum of 2c + 2d² − 12d − 164 |
| 5 | 93 | 12 |
| 6 | 84 | 4 |
| 7 | 75 | 0 |
| 8 | 66 | 0 |

At e = 127 the last column has only (34 − 12) · 254 − 34 · 164 = 12 units available. Write L = 8 − d and u for the sum of L over the neighbors. The deletion identity gives u = 8d + c − 127 ≥ 11 − d. A five would use the entire allowance, so every neighbor would have degree at least seven. They would supply at most five units against a demand of six.

### 661   Consequences for marks

Thus there are b ≤ 3 sixes and 18 − 2b sevens. Also Σu = ΣdL = 126 − 2b. If i counts marks on a vertex, d + i ≤ 9 gives i ≤ 3. Only a six can carry three, so

> E = s + 2t + p − 68 = number of triples ≤ b ≤ 3.

Here t counts blanks, p counts singletons and s counts all marks with multiplicity. This removes 124 of the 369 combinations at 127 edges in §652 before we use the individual row lengths.

---
# Counting the gains on fifteen pairs

## A bonus on a row of length six

### 662   Restoring four marks

In the notation of §164 let n be the restored order, at most 28. Compare the edge floor with 9n − 160. At orders 22, 23, 24, 25, 26, 27 and 28 use 42, 49, 56, 65, 74, 84 and 93, allowing a loss of one at order 26 if both omitted rows have length eight. In that case the older floor of 73 suffices. At smaller orders use the earlier floors.

When one omitted row has length six, delete its mark first. This leaves 33 vertices. At restored order 25 or 26 the second deleted degree is seven or six. Sections 657 and 649 give 66 or 75 edges, respectively. Write B for the total nonnegative bonus over 9n − 160 before the allowed losses and C for their number.

### 663   How many pairs can miss?

Write s = 36 + j with j ≤ 5. Let a count rows of length at least seven and v rows of length eight. We have a + v ≤ j and 2v ≤ j. A pair with a six can miss its bonus only at order at most 24. Since the order is 38 minus the size of the row union, the other row must have length eight and miss that six. An independent eight sees at least five marks by §35. Hence each eight accounts for at most one such miss.

There are at most a(a − 1)/2 further misses and at most v(v − 1)/2 losses. For 0 ≤ j ≤ 5 the sum of these two bounds and v is at most j(j − 1)/2. Thus B − C is at least 12, 9 and 5 at 39, 40 and 41 incidences.

---
# Combining the two sums

## A constraint on blanks and triples

### 664   A mixed product

Put q = max(i − 1,0), W = Σq = s + t − 34, and write z for the sum of q over the neighbors. Write w = Σqz, R for the sum of z on blanks, and P for all contacts from blanks to the six rows, counted with multiplicity. Use the gain

> g = (9 − i)C(i) + da(i) + 14i − 70 − 9[i = 0] − 7d,

where C(i) and a(i) are as in §165. Write G = Σg. The sum over restored pairs, with the blank contacts retained as in §103, gives

> 1040 + 10t + P + R + 2G + 2(B − C) ≤ 28s + w.

At 127 edges we have 0 ≤ z ≤ u since q ≤ L. Check the following for 6 ≤ d ≤ 8 and 0 ≤ i ≤ 9 − d.

> 108 + 4[d=7] + 13[i=3] + 2qz + qu ≤ Lz + 4u + 20q + 4g + [d=6] + 12d.

It suffices to take z = 0 or u and then u = 11 − d, since the left slope in u is at most the right slope. Reverse the edges to cancel Σqu with ΣLz. By §§660–661 this gives 2w + 13E + 192 ≤ 20W + 4G + b.

### 665   Eliminate the mixed product

Double the first bound, use P ≥ 6t and apply §663. For j = s − 36 from three to five,

> 12t + 2R + 13E ≤ 76j + 2j(j − 1) − 273.

The right sides are −33, 55 and 147. Hence s ≥ 40. At 41, sum u ≥ 3 over the blanks. Each vertex sees at most three blanks, so 3t ≤ R + 3(18 − W). Substitution gives 24t + 13E ≤ 213.

---
# A second weight at a six

## The two borderline cases at forty incidences

### 666   Move one unit across each edge

Let r indicate a double at degree six, D = Σr and V count ordered edges between such vertices. Then D + E ≤ b, 2V ≤ D², r ≤ q and q + r ≤ L. Sum (q − r) at one end times (q + r) at the other over ordered edges. The cross terms cancel, so w − V ≤ Σ(q − r)u.

Take k = 2, or k = 1 when E = 0. In each allowed pair (i,d), direct substitution gives

> (q − r)(11 − d) + 48 + 2[i = 3] ≤ 10q + 6d + 2g + 2r.

Replacing 11 − d by u on the left costs at most k(u + d − 11). This expression sums to k(6 − 2b). Consequently

> w + 108 + 2E + 2kb ≤ 10W + 2G + 2D + V + 6k.

For the blanks use the exact count of §192, writing m for twice the edges among blanks. It gives 1040 + 18t + 2(G + B − C + R) ≤ 28s + w + m.

### 667   Three blanks and one triple

Take s = 40, t = 3 and E = 1. Then W = 9, w ≤ 40 and m ≤ 4 by the triangle-free bounds. Section 666 gives 2G ≤ w + 12 and 4b ≤ 4 + 2D + V. Also g + 3[d = 6] + 3q + 3d ≥ 24 + 5[i = 3] by the same small table. Hence G + 3b + 27 ≥ 59, forcing b ≥ 2.

For b = 2 we have D ≤ 1 and V = 0. For b = 3 we have D ≤ 2 and V ≤ 2. Both violate the bound on 4b.

---
# The last four-blank case at 127 edges

## Forty incidences and no triples

### 668   Four edges would be necessary

Now s = 40, t = 4, E = 0 and W = 10. With k = 1 the two bounds in §666 imply

> 12 + 2b + 2R ≤ 2D + V + m.

Since D ≤ b ≤ 3, V ≤ 4 and m ≤ 8, this forces D = b = 3, V = 4, m = 8 and R = 0. A triangle-free graph on four vertices with four edges has no independent three. Each vertex of Q therefore sees at most two blanks.

The blanks require total neighbor loss at least twelve. Split L into q + r and the remainder. The first two terms contribute at most 2R since r ≤ q. The remainder contributes at most 2(18 − W − D). Thus twelve is at most ten, a contradiction.

### 669   The reduction at 127 edges

Apply the bounds in order. Section 661 removes 124 combinations. Section 665 removes four at s = 39, twenty at s = 40 and two at s = 41. Sections 667–668 remove (3,23,40) and (4,20,40) in the order (t,p,s).

This leaves 217 of 369. At s = 40 only (2,24,40) and (3,22,40) remain. At s = 41 the inequality of §665 matters when t = 8. The replay joint_limits.py checks these counts against §652.

---
# Thirty-nine incidences at any edge count

## Why at most three blanks remain

### 670   Four blanks would need weight 36

Let F count triples at degree six plus three times the number of four-mark labels. For 5 ≤ d ≤ 8 we have G ≥ 2F by §166. At s = 39, §§663–664 and P ≥ 6t give

> 16t + 4F + R ≤ 28 + w.

Since 2w ≤ (5 + t)² and t ≤ 8, this rules out t ≥ 5. If t = 4 we need w ≥ 36 + 4F + R. The singleton count gives 21 ≤ p ≤ 24. At p = 23 the earlier bound is w ≤ 32. At p = 24 the three units of excess give w ≤ 28 + 4F.

### 671   Nine doubles or seven

If p = 21, all nine positive labels are doubles. Let a be the maximum degree on them. For a ≤ 4 we have w ≤ 36. For a ≥ 5 split off a neighborhood of that size. The other vertices outside this neighborhood each see at most four inside by §189, apart from its center. Thus w ≤ (9 − a)a + a + 4(8 − a) ≤ 37. Evenness gives w ≤ 36. Equality requires R = 0. A repeated double would leave cap three on four blanks and at least five private vertices, impossible. Distinctness gives w ≤ 30 by §301.

If p = 22 the one triple has degree 5 + i, i = 0 or 1. It sees a ≤ 4 of the seven doubles since its opposite three marks have at least ten private entries and only eighteen slots including these contacts. Among the doubles let l count edges across this split and c twice the edges outside the a neighbors. Then l ≤ (7 − a)(2 + i) by §189, 2c ≤ (7 − a)² and 2(c + 2l) ≤ 49. To have 4a + c + 2l ≥ 36 + 4i requires (a,i,l,c) = (3,0,8,8). Each outside vertex sees two of three, so any two share a neighbor, forcing c = 0.

---
# Three blanks at thirty-nine incidences

## An external search on the positive labels

### 672   Two possible inventories

By §671 and the singleton count, t = 3 and p = 23 or 24. Hence there are eight doubles or one triple and six doubles. At 131 edges §671 removes six entries of the previous list, leaving 24 in source. At 132 edges all three entries remain in source.

For each of 128 through 132 edges use §§192–195 externally. The private groups have sizes 3,4,4,4,4,4 or all four. Apply the enumeration of §183 to the 31 − p positive labels, identifying copies under permutations preserving the group sizes. This gives 20 or 38 orbits respectively. Write H = w/2 and J = m/2. The exact inequality of §666 requires

> H + J − R ≥ 1 + B + G.

Here C = 0. Enumerate triangle-free positive graphs with disjoint labels on edges, the common-neighbor bounds and H ≥ B − 1 since J ≤ 2. This leaves 261 or 45 graphs, all with H + 2 − (1 + B) ≤ 1.

### 673   Placing the missing degrees

Losing a degree at a blank or singleton would cost at least three in G. Thus the 264 − 2e units missing from the degree caps all occur on positive labels. Place them as a multiset, keeping degrees at least five and charging two for a triple still of degree six. For U the union of two rows and b the pair bonus, the lower bound on M in §192 becomes

> 143 − e + b − (missing degrees on U).

Test §189 again with actual degrees. At a five use 2f ≥ 41 − S from §469. A distant vertex must share a mark by coverage and have degree at most seven. Count possible distant vertices among the positive labels, and bound S above by taking all other neighbors at degree eight.

---
# Private rows and short rows

## The remaining graph searches

### 674   Matching private contacts

Use h for the vector of blank contacts of positive vertices. Its scalar product with their weights is R. Let c give the blank contacts of each private group. Their sum is 24 − 2J − Σh. Each full private group must meet each blank, and each row must have at least three contacts. Apply the incident surplus bounds and match the private rows by §§193–195.

In the following table the first pair counts choices of degrees, h and J after the preliminary tests. The second counts the assignments of c sent to the matching test. Within each pair p = 23 precedes p = 24.

| Edges | Choices | Assignments |
| 128 | 110, 0 | 0, 0 |
| 129 | 5,940, 0 | 322, 0 |
| 130 | 19,898, 7 | 7,472, 0 |
| 131 | 9,240, 11 | 10,668, 35 |
| 132 | 342, 0 | 1,512, 0 |

No match exists in endpoint_gain_three.py. This excludes the remaining cases at s = 39 externally. At 132 edges only (2,24,40) remains after this search.

### 675   The pocket budget in source

Return to §§254–255. The new source counts edges by the labels of their ends. Among outsiders an edge between pockets enters two triples, a contact with a pair vertex enters one with coefficient two, and an edge between pair vertices enters none. Thus the four nonnegative gaps sum to 2(e(H) − 76 − k). This rules out 75 edges. The least gap is at most one through 79 edges and at most two at 80. If the first three in increasing order are a,b,c then a + b + 2c is at most six or eight respectively. The two lists of nine and fifteen triples now appear in the formal hypothesis. Both graph searches of §255 remain external.

---
# The remaining tests

## What changed after Section 653

### 676   Counts by edge number

The sparse long test loses 152 combinations at 127 edges and three, six and six at 128, 129 and 130 respectively. The first count uses §§660–669. The others use §§670–671. The external column additionally uses §§263–264 and §§672–674. These are necessary conditions only.

| Edges | In source | With the external exclusions |
| 127 | 217 | 217 |
| 128 | 290 | 286 |
| 129 | 188 | 185 |
| 130 | 85 | 83 |
| Sparse | 780 | 771 |
| 131 | 24 | 22 |
| 132 | 3 | 1 |

### 677   Verification scope

The theorem bound_from_joint_limits assumes the short test, the sparse long test and the two endpoint tests. All four and general Erdős #151 remain open. Tranche 90 is partial. Lean is UNVERIFIED.

---
# A floor without marks

## Two frequent deletions

### 678   The minimum scores

Let Q be triangle-free on 34 vertices with independence number at most eight. Suppose it has 127 edges. At a vertex of degree d let c count the edges remaining after deletion of the vertex and its neighbors. The degree lies between five and eight. The floors from §§22, 649 and 654–659 give the following bounds.

| Degree | Least c allowed | Least score 2c + 2d² |
| 5 | 93 | 236 |
| 6 | 84 | 240 |
| 7 | 75 | 248 |
| 8 | 66 | 260 |

The score is at least 10d + 180 except at (7,75), where it falls short by two. It is at least 14d + 150 except at (8,66), again with shortfall two.

### 679   Twelve sevens and ten eights

By §22 the scores sum to 34 · 254. Subtracting ad at every vertex leaves (34 − a) · 254. For the first line this is 24 short of 34 · 180. For the second it is 20 short of 34 · 150. Hence at least twelve sevens leave 75 edges each, and at least ten eights leave 66 each.

It suffices to exclude a single seven leaving 75 edges. We do this without the marks, so the same conclusion will apply to both sparse tests.

---
# Seven rows on 26 vertices

## Deleting a second vertex

### 680   Eight cases

The 26 vertices left by a seven have independence cap seven. Suppose there are 75 edges. Now d and c refer to a deletion inside this graph. Since (26 − 8) · 150 = 2,700 < 2,704 = 26 · 104, some vertex has

> 2c + 2d² < 8d + 104.

The remaining q = 25 − d vertices have cap six. As in §644 the floors at orders 18 through 23 are 30, 37, 44, 51, 57 and 66. Larger orders are impossible. This leaves the following eight cases, with t = 75 − c − d edges to the d neighbors being restored.

| Order q | Degree d | Edges c | Required t |
| 21 | 4 | 51 | 20 |
| 20 | 5 | 44, 45, 46 | 26, 25, 24 |
| 19 | 6 | 37, 38, 39 | 32, 31, 30 |
| 18 | 7 | 30 | 38 |

### 681   Reusing the two large families

For each input take d independent rows of total size t in the order of §645, allowing repetitions. For every independent set U in the input, require that its size plus the number of rows missing U be at most seven. Restore the row vertices and their common center.

The 10,119 tables at (20,46) already serve §648. The 10,447 at (19,39) serve two earlier deletions in §§654–659. Add one conclusion to each numbered table in those proofs. This keeps the old conclusions and supplies the restorations with t = 24 and 30.

---
# Seven rows on 26 vertices

## Checking the restorations

### 682   Two masks per interval

Some first masks occur too often for small lists of witnesses. Put b = 2²¹. For first and second masks x,y use the key bx + min(y,b − 1). A key in the interval from l inclusive to h exclusive has first mask at least ⌊l/b⌋ and less than ⌈h/b⌉. Search these first masks and test the exact interval on the completed tuples. For h = 0 omit both upper tests. Thus adjacent intervals join even when they split a single first mask. The low ten bits of a witness select a local table. The remaining five-bit fields give its numbering as in §646.

### 683   Counts for the eight cases

As in §646, used inputs admit at least one row list. Images count distinct numbered outputs within each case.

| Vertices | Edges | Inputs | Used | Lists | Images |
| 21 | 51 | 4 | 4 | 5,014 | 3,074 |
| 20 | 44 | 15 | 12 | 15,081 | 9,788 |
| 20 | 45 | 479 | 299 | 52,652 | 21,980 |
| 20 | 46 | 10,119 | 2,939 | 74,414 | 22,638 |
| 19 | 37 | 11 | 4 | 36 | 24 |
| 19 | 38 | 417 | 67 | 33,030 | 13,746 |
| 19 | 39 | 10,447 | 833 | 117,151 | 23,247 |
| 18 | 30 | 1 | 0 | 0 | 0 |

The 21,493 inputs give 297,378 lists. Equal output tables need only one compatibility check, even across different cases.

---
# The floor of 128 edges

## Testing the seven original neighbors

### 684   A missing independent set

Return to the first deleted vertex in §679. Its seven neighbors are independent. Enlarge their neighborhoods on the 26 vertices to maximal independent sets. Two enlarged rows cannot both miss an independent seven. Otherwise that seven and the two corresponding neighbors would give an independent nine in Q.

The replay checks each row against itself too. A row meeting every independent seven could be repeated without limit in this compatibility test. No such row occurs. Among the 23,409 different tables the maximum number of compatible rows is four on 17,484 tables, five on 5,924 and six on just one.

### 685   Consequences of the search

Thus no output admits seven rows. A seven in Q must leave at least 76 edges, using §649 for the earlier floor of 75. This contradicts §679 at 127 edges. Together with §649 this gives

> Every triangle-free graph of order 34 and cap eight has at least 128 edges.

The computational argument has a separate replay and Lean source awaiting verification. It removes all 217 entries at 127 edges in §676. The stronger bound on what a seven leaves applies at the higher edge counts as well.

---
# Thirty-nine incidences

## A bound of 24 for the weighted sum

### 686   Eight doubles

Take s = 39 in the long test. By §§670–671 and the singleton count, t = 3 and p = 23 or 24. For p = 23 there are eight doubles and no larger label. A repeated pair together with a full private group at one of its marks would give six independent vertices on two marks. Section 35 forbids this, and at most one private group is short.

Let f count occurrences of a mark on the doubles. Write N for the number of ordered disjoint pairs of double labels. Then Σf = 16 and

> N = 8² + 8 − Σf² ≤ 28,

since f² ≥ 5f − 6 for integer f. For twice the edge count m on the doubles, §301 gives 3m ≤ N + 48 ≤ 76. Evenness gives w = m ≤ 24 in §664. This argument applies also to (t,p,s) = (2,24,40).

As a check, among all 6,435 choices of eight distinct labels, subtract from the number of disjoint pairs one for each triangle of disjoint labels. Different triangles share no edge since a disjoint pair determines its complement. The resulting bounds 9, 10, 11 and 12 occur 1,380, 2,880, 1,980 and 195 times.

### 687   Six doubles and a triple

For p = 24 all private groups are full. There are six distinct doubles and one triple x. Divide the doubles into its a neighbors B and the rest C. The pairs in B lie on the three marks outside the triple, so a ≤ 3. A vertex of C seeing two of B must have both marks inside the triple since those two neighbors use all three outside marks. At most one such vertex exists. Two pairs inside the triple share a mark. With the triple and that mark's four private vertices they give seven independent vertices on three marks.

---
# Thirty-nine incidences

## Two blank deletions

### 688   Five edges across the split

Here w = 4a plus twice the edge count on the six doubles. If w > 24, the triangle-free bound of nine edges forces a = 2 or 3. There are at most four edges in C for a = 2 and at most two for a = 3. In either case at least five edges must cross from B to C since B is independent.

By §687 at most a + |C| − 1 = 5 edges cross. Equality forces one vertex of C to see all of B and the rest to see one each. That first vertex is isolated in C by triangle freedom. Hence w ≤ 4a + 10 + ⌊(5 − a)²/2⌋ ≤ 24 after all.

### 689   At most one unit

Sections 663 and 666 give B − C ≥ 12 in the bonus notation, and twice the blank edge count is at most four. Substituting either weight bound yields

> 1040 + 54 + 2(G + 12 + R) ≤ 28 · 39 + 24 + 4.

Thus G + R ≤ 1. Each blank and singleton has degree eight, since losing even one degree there costs at least three. A triple must have degree five since degree six costs two. At least two blanks have no positive neighbor since each contact with a positive label costs at least one in R.

Each such blank has eight neighbors of degree eight. Deleting it and its neighbors leaves e − 64 edges, at least 66 by §657. Thus e ≥ 130, excluding both cases at each of 128 and 129 edges. At 130 and 131 at least two blank deletions leave exactly 66 and 67 edges respectively.

---
# The endpoint at 132 edges

## A six with a full private group

### 690   The five other rows

By §651 the degrees attain their caps. This rules out (3,24,39) by the triple in §689. For (3,23,39) let r(a) be the length of row a and g(a) its private count. Five groups have size four and one has size three. The sorted lengths are 666777 or 666678. Call a six good if its group is full and no eight misses it. By §663 an eight misses at most one other mark. Hence at least two sixes are good.

Take a good a. For every j different from a, the union U of their rows has size at most 13. In §192 the restored order is n = 38 − |U|. Its edge count is 171 − 9|U| + M(a,j) since the degrees are tight. The floor of §662 with the bonus is 9n − 159 or higher. Thus M(a,j) ≥ 12.

### 691   Counting contacts from a

Write ab and ac for the two doubles on row a. Let u count contacts of the private group P(a) with blanks and E its edges to the other private groups. Let h be the total blank contacts of ab and ac and f their total number of neighbors among the doubles, with multiplicity.

Count neighbor label sizes on row a as in §194. The sum of its five values of M is at least 60. The degrees contribute at most 32 + 14. Subtract u + h for blanks. Count an extra unit per double neighbor, giving 32 − u − E on the private vertices and f on the doubles. Thus

> 60 ≤ 32 + 14 − u − h + 32 − u − E + f,

> 2u + E + h ≤ 18 + f.

---
# The endpoint at 132 edges

## The partners of a good six

### 692   Both partners are sixes

For the double ab, §66 gives at least 2 + 2g(b) − u − h₁ edges between P(a) and P(b), where h₁ is the blank degree of ab. Apply the same bound for ac, using h₂ = h − h₁. Each remaining group j contributes at least gⱼ − 1 edges. Otherwise deleting one endpoint of each edge between the groups leaves six independent vertices on two marks. The three remaining groups have total size 19 − g(b) − g(c). Therefore

> 20 + g(b) + g(c) ≤ 2u + E + h ≤ 18 + f.

A double adjacent to ab avoids a and b. Of the eight doubles, two use a and r(b) − g(b) use b, with ab counted twice. Thus at most 7 + g(b) − r(b) can be adjacent to ab. Applying this to both doubles gives

> 2 + g(b) + g(c) ≤ f ≤ 14 + g(b) + g(c) − r(b) − r(c).

Both partners have length six.

### 693   At least nine doubles

Take two good sixes. Their rows share at most one double, so at least three doubles use only marks of length six. Let l count the longer rows, either two or three. They use at least 2l + 3 double incidences because their total length is 6l + 3 and each private group has size at most four. At most l(l − 1)/2 doubles are counted twice. This requires at least six further doubles in either case, a contradiction.

With the short private group fixed, the replay checks 635 assignments with lengths 666678 and 810 with lengths 666777. Only (2,24,40) remains at 132 edges, with at most twelve edges among its doubles.

---
# Two further restrictions

## Saturated degrees and the short test

### 694   Neighbors at 131 edges

Fifteen of the 24 entries at 131 edges have s + t = 44. By §651 the positive labels are exactly the vertices of degree below eight. Each must have a positive neighbor. Otherwise deleting a vertex of degree five, six or seven with all neighbors of degree eight requires at least 40 + 93, 48 + 84 or 56 + 76 edges by §§678 and 685.

A four-mark vertex can have only doubles as positive neighbors. With k of them, the degree shortfall bound gives 262 + 2 · 44 ≤ 346 + 2k, so k ≥ 2. The complementary two marks allow ten slots including their private vertices by §35. The other four groups have at most sixteen private vertices. Thus p + 2k ≤ 26. In particular five saturated profiles with p ≥ 23 and enough excess for a four-mark label cannot use one. This restricts the labels without dropping a scalar entry.

### 695   When 23 contacts are tight

In the short test take any independent seven I among the 22 outsiders of §650 and put D equal to the other fifteen. Every outsider sees at least one center, leaving at most six neighbors among the outsiders. Label each vertex of D by its neighbors in I. By §650 at least 23 edges join D and I. Equality requires seven singleton labels, one owner per member of I, and eight double labels.

Two copies of a double and one of its owners could replace its two marks in I. Thus the doubles are distinct. The owners of a double's two marks must be adjacent, since otherwise these owners and the double could make the same replacement.

---
# The remaining tests

## Eighteen contacts from the pair vertices

### 696   The last owner

In equality in §695 suppose x in I has six contacts. Its owner z sees x and the owners of five other marks b paired with x. These five owners are independent, so the remaining three doubles must pair the last mark p with three distinct b.

For each such b consider z, the owner w of p, and the doubles xb and pb. Shared marks forbid z to xb, w to pb and xb to pb. The six neighbors of z are already known, so only w to xb remains possible. That edge is necessary or these four replace x,p,b. But w now sees p, the three corresponding owners and three doubles xb, exceeding six.

Hence there are at least 24 contacts or every member of I has at most five. In the special 80-edge case the six pair vertices send at least min(24 − 6, 23 − 5) = 18 edges to D. Both searches of §255 remain external.

### 697   The four hypotheses

The last column also uses §§263–264 and 672–674. These counts describe necessary conditions only.

| Edges | In source | With external exclusions |
| 127 | 0 | 0 |
| 128 | 288 | 286 |
| 129 | 186 | 185 |
| 130 | 85 | 83 |
| Sparse | 559 | 554 |
| 131 | 24 | 22 |
| 132 | 1 | 1 |

The result bound_from_floor128 assumes the short test, the sparse long test and both endpoint tests. All four and general Erdős #151 remain open. Tranche 91 is partial. Lean is UNVERIFIED.

---
# Six cuts at 128 edges

## A line of slope twelve

### 698   The remaining shortfall

Let Q be triangle-free on 34 vertices with independence number at most eight. At each vertex write d for its degree and c for the edge count after deleting its closed neighborhood. Section 685 raises the degree-seven entry of §678 by one.

| Degree | Least c allowed | Least score 2c + 2d² |
| 5 | 93 | 236 |
| 6 | 84 | 240 |
| 7 | 76 | 250 |
| 8 | 66 | 260 |

Compare the score with 12d + 166. Only (d,c) = (8,66) falls short, by two. At 128 edges the sum of the scores is 34 · 256 by §22. The sum of the comparison values exceeds this by 34 · 166 − 22 · 256 = 12. Hence at least six vertices of degree eight must each leave 66 edges.

### 699   Seven cases inside the cut

After one such deletion the remaining 25 vertices have independence cap seven. Use §654 with slope eight and intercept 90. Since 17 · 132 = 2,244 < 2,250, some inner deletion has score below 8d + 90. Now d,c refer to this inner deletion. Applying the cap-six floors of §680 gives the following list.

| Order | Degree | Edges left | Row entries |
| 20 | 4 | 44 | 18 |
| 19 | 5 | 37, 38, 39 | 24, 23, 22 |
| 18 | 6 | 30, 31, 32 | 30, 29, 28 |

The entries in the last column sum the row sizes to be restored in each case. The root itself contributes d further edges.

---
# Restoring the cuts

## The new family at order eighteen

### 700   Four smaller cases

The last case of §699 needs the graphs of order 18 with 32 edges and cap six. Here 14 · 64 = 896 < 900, so take a score below 4d + 50. The cap-five floors leave four cases. Use the exact row test of §645. At target cap k, take independent rows in order of size and then mask, allowing repetitions. Require at most k − j misses of every independent j-set. The entry totals in the four cases are 9, 8, 13 and 12.

| Vertices | Edges | Inputs | Used | Lists | Images |
| 14 | 20 | 1 | 1 | 2,522 | 263 |
| 14 | 21 | 16 | 14 | 4,161 | 374 |
| 13 | 15 | 1 | 1 | 5,380 | 87 |
| 13 | 16 | 4 | 4 | 7,030 | 326 |

The 19,093 lists yield 382 numbered tables in the union. As in §683, used inputs have a nonempty list of restorations and images count different tables within a case.

### 701   Restoring the graph of order 25

Add the case with 22 entries to the conclusions carried by the 10,447 tables in §§655 and 681. This gives the fourth line below. The last uses §700.

| Vertices | Edges | Inputs | Used | Lists | Images |
| 20 | 44 | 15 | 15 | 17,462 | 9,414 |
| 19 | 37 | 11 | 10 | 13,064 | 7,724 |
| 19 | 38 | 417 | 374 | 75,180 | 20,193 |
| 19 | 39 | 10,447 | 3,056 | 119,680 | 21,420 |
| 18 | 30 | 1 | 1 | 16 | 2 |
| 18 | 31 | 15 | 12 | 10,774 | 3,451 |
| 18 | 32 | 382 | 236 | 72,779 | 17,593 |

The union of the images of these 308,955 lists has 21,493 tables.

---
# Eight independent neighbors

## When a row meets every seven

### 702   Checking the numberings

In §§700–701, 10,192 inputs use a single search. For the other 1,118 inputs take 11,440 intervals in the first two masks as in §682. Decode the 328,048 witnesses using the local table number and the five-bit fields. The largest list has 195 witnesses. In each case the numbering gives the adjacency table after restoration. Coverage needs no test of whether two different tables are isomorphic.

Return to the original root of degree eight in Q. Each neighbor has an independent row in the graph of order 25. Enlarge each row to a maximal independent set. Its signature consists of the independent sevens it misses. The signatures must be pairwise disjoint, since two neighbors could otherwise join a missed seven.

### 703   A difficulty with repetitions

For the moment take distinct maximal rows. On each table find the largest family with disjoint signatures. For a direct check enumerate independent sets in increasing order, retaining as maximal those whose closed neighborhoods cover all 25 vertices. After choosing a row retain later rows with disjoint signatures and continue recursively.

| Maximum | Tables | Of these, with an empty signature |
| 4 | 60 | 0 |
| 5 | 17,591 | 0 |
| 6 | 3,764 | 0 |
| 7 | 13 | 0 |
| 8 | 65 | 64 |

On 64 tables a row meets every independent seven. Such a row can be repeated arbitrarily often in the signature test. Even forbidding repetitions would leave all 65 cases in the last line.

---
# Unions of two rows

## A bound before enlargement

### 704   Nine positions

Take two different neighbors x,y of the original root. They are nonadjacent. Outside both closed neighborhoods the independence number is at most six, since x and y could join any independent set there. Thus at most 22 vertices remain by R(3,7) ≤ 23.

The deleted vertices are x,y, the root and the union of the two rows. Indeed neither neighbor can see any of the other neighbors of the root. Thus the two rows cover at least 34 − 22 − 3 = 9 positions. This still holds after enlargement. In particular, rows of size at most seven cannot repeat.

Add the union bound to the search in §703. The maximum drops to seven on each of the 64 tables with an empty signature. Just one numbered table remains. Its adjacency masks in order, with bit zero first in the numbering, are

> 17041440, 4227592, 1066000, 2228482, 8454276, 532545, 4229408,

> 535568, 17039944, 8455426, 2228868, 1065153, 33030144, 7356576,

> 25700356, 26476610, 19530256, 13698056, 6848769, 348320, 178180,

> 341000, 405570, 184848, 119041.

### 705   The exceptional table

There are 659 maximal rows and 654 independent sevens on this table. Even using disjoint signatures alone, exactly one increasing list of eight masks survives.

> 4813, 413746, 533593, 2752787, 4229676, 5260344, 8454535, 25430054.

The smallest pair union has size eleven. For each j from one to seven and every independent j-set I, at most 8 − j rows miss I.

---
# The forced subgraph

## Two consequences of the same list

### 706   An unmarked floor

Use §590 with eight neighbors. If exactly 8 − j enlarged rows miss I, none of the other rows could have missed I before enlargement. Thus a singleton intersection with I forces its one entry in the original row.

Taking the union of these requirements in each row forces 55 of the 56 entries in §705. Only bit 12 of the first mask is left undecided. With this bit cleared the first mask is 717 and the list still passes every miss test. Any cut with eight neighbors and 66 edges therefore requires at least 66 + 8 + 55 = 129 edges in Q. This contradicts §698 at 128 edges. Together with §685 it proves the bound

> Every triangle-free graph of order 34 and independence cap eight has at least 129 edges.

### 707   A floor for the three long tests

Number the 25 vertices as above, then the row vertices 25 to 32, then the root 33. With first mask 717 the following images of vertices 0 to 33 of base34 give agreement in all 1,156 ordered entries.

> 28, 8, 7, 0, 20, 10, 2, 13, 29, 30, 22, 6, 3, 11, 27, 25, 21,

> 19, 24, 16, 32, 15, 31, 9, 23, 12, 4, 17, 33, 1, 18, 5, 14, 26.

Even when the undecided edge is present, Q contains this spanning copy. The three long tests exclude such a copy. Thus every deletion at degree eight there leaves at least 67 edges. This extra hypothesis matters. In base34 itself the deletions at vertices 28 and 33 leave 66 edges.

At 39 incidences §689 gives two blank deletions costing 64 edges each. Either one requires at least 64 + 67 = 131 edges. Hence the sparse long test requires at least forty incidences throughout.

---
# Losses at 129 edges

## An allowance of sixteen

### 708   A local minimum

Take the long test at 129 edges and s = 40 incidences. Return to the notation of §664. For each vertex put L = 8 − d and let u be the sum of L over its neighbors. Thus ΣL = 14. For a label of size i put q = max(i − 1,0), so that q ≤ L. Write z for the sum of q over the neighbors. Let W = Σq, w = Σqz and R be the sum of z on blanks. Use g and G as in §664.

At degree d the deletion removes 8d − u edges. The floors 93, 84, 76 and 67 for d from five to eight give respective lower bounds 4, 3, 3 and 2 on u. Hence

> r = u + 46 − d(8 − d) − 6d ≥ 0.

Reversing the edges gives Σu = ΣdL. Thus Σr = 34 · 46 − 6 · 258 = 16.

### 709   Charging a large label

For k = 2, or for k = 1 when i ≤ 2, we have

> qz + 6[i ≥ 3] ≤ 3q + kr + 2g.

For i ≤ 2 use z ≤ u ≤ r + 3. For larger labels substitute (i,d) = (3,5), (3,6) or (4,5). The gains are 0, 2 and 6 respectively. At (4,5) also use u ≤ 3d = 15.

If all labels have size at most two, sum with k = 1. Otherwise use k = 2 and save at least six on the left. In either case

> w − 2G ≤ 3W + 26.

---
# Large blank sets

## Three exclusions at forty incidences

### 710   At most six blanks

Write t for the number of blanks. Since W = 6 + t ≤ 14, at most eight blanks are possible. Each blank has u ≥ 2 and each vertex has at most three blank neighbors by §35. Sum u on the blanks and separate the contributions from q and L − q. This gives

> 2t ≤ R + 3(14 − W).

Write m for twice the edges on blanks. Then m is even and at most 3t. Use the bonus B − C ≥ 9 of §663 in the last inequality of §666.

> 18t − 62 + 2R − m ≤ w − 2G ≤ 3W + 26.

At seven blanks R ≥ 11 and m ≤ 20. The two bounds are 66 and 65. At eight blanks R ≥ 16 and m ≤ 24. The bounds are 90 and 68. This removes the five entries with seven blanks and the four with eight.

### 711   Six blanks

Here W = 12 and R ≥ 6. Write p for the number of private vertices. Each row has at least six contacts with blanks, and a group of four private vertices requires eight by §35. Thus P ≥ 2p in §664. Substituting gives

> 2p + 4 ≤ w − 2G.

By §460 it remains to exclude p = 19 and 20 to obtain p ≤ 18. Let U be the vertices with q positive and put n = 28 − p, their number. Write a,c for the numbers of triples and four-mark labels and b for the number of triples of degree six. Counting W gives a + 2c = p − 16.

---
# The last two private counts

## A second charge and its strict form

### 712   Counting on the positive labels

Put V = Σu and Z = Σz over U, and let k be the total L outside U. For 5 ≤ d ≤ 8 and 0 ≤ i ≤ 9 − d direct substitution gives

> [i ≥ 2]u + L + 2(d − 4)[i = 3] + 14[i = 4] + 5[i < 2]L ≤ r + 4[i ≥ 2] + 2g.

When i ≥ 2 the u terms cancel. Otherwise take u at its minimum in §708. Summing yields

> V + 14 + 2a + 14c + 2b + 5k ≤ 16 + 4n + 2G.

Let l count ordered edges from triples to U and M ordered edges among triples. Triples cannot see four-mark labels and each four-mark label has z ≤ 5. Thus w ≤ Z + l + M + 10c. The walk bound of §233 with charge d − 5 on triples gives l ≤ n + (a − 2)b. Triangle freedom gives 2M ≤ a².

### 713   Reversing the unused loss

Combining gives

> w − 2G ≤ 2 + 5n − 2(p − 16) + (a − 4)b + M − 5k − (V − Z).

For p = 20 this is at most 42, below 44. For p = 19 we need 42 and the bound is at most 41 + M. Thus a = 3, c = 0 and k = 0, since M ≤ 4. The bound is now at most 45 − b − (V − Z).

All loss lies on U. By §708 every vertex sees U and each vertex of degree five sees it at least twice. Reverse the edges in V − Z. Each L − q occurs at least once and each of the a − b triples of degree five contributes a further unit. Thus V − Z ≥ 14 − 12 + 3 − b. The upper bound falls to 40, a contradiction.

---
# Two contacts on every good six

## The remaining case at 132 edges

### 714   The five restored pairs

Return to (t,p,s) = (2,24,40). The private groups all have size four and the eight remaining labels are distinct doubles. The degrees are tight by §651. Each mark occurs on two to four doubles. The number of rows longer than six plus the number of eights is four. Each eight misses at most one mark. Thus at least two rows are good sixes in the sense of §690.

Take any such six a and any other row j. Their union U has size at most thirteen. The restored count of §690 now gives

> 132 + 40 − 9|U| + M(a,j) ≥ 9(38 − |U|) − 159.

Thus M(a,j) ≥ 11. With the notation of §691, u and E count contacts of the private group of a with blanks and other private groups respectively. Write h and f for the contacts of the two doubles on a with blanks and doubles respectively. Summing over j gives

> 55 ≤ 32 + 14 − u − h + 32 − u − E + f.

### 715   The partners give a lower bound

For each double ab on a, §66 with two blanks requires at least eight in the sum of u, the edges from P(a) to P(b) and the blank degree of ab. The two partners are distinct. Each other group contributes at least three edges to E as in §692. Hence

> 25 = 2 · 8 + 3 · 3 ≤ 2u + E + h ≤ 23 + f.

Thus f ≥ 2 for each good six. Its two doubles are independent, so these contacts use at least two different edges. With §686 this gives between two and twelve edges on the doubles. The condition on each row remains even when the edge count is in this interval.

---
# The four remaining tests

## What the new inequalities remove

### 716   A count on the eight doubles

Choose eight distinct pairs of the six marks with frequencies from two through four. The 2,625 choices form ten orbits under mark permutations. For each representative enumerate triangle-free edge sets joining only disjoint labels. Keep all edge sets within that representative, then weight by its orbit size.

On the ten representatives 66,437 of 75,636 graphs pass §715. With labelled marks the count falls from 19,271,400 to 16,939,635. Of the 2,331,765 exclusions, 2,294,400 have between two and twelve edges. For a second count on all labelled choices, each eligible edge lies in at most one triangle. Its two labels determine the third. For each such triangle choose zero, one or two edges, and for every other eligible edge choose whether to take it. Track the number of edges and the marks covered once or at least twice. This reproduces both counts at every size. Extension to the private vertices and blanks remains open.

### 717   The scalar counts

The last column includes §§263–264 and 672–674. As in §697, the entries count necessary conditions.

| Edges | In source | With external exclusions |
| 128 | 0 | 0 |
| 129 | 175 | 175 |
| 130 | 83 | 83 |
| Sparse | 258 | 258 |
| 131 | 24 | 22 |
| 132 | 1 | 1 |

The result bound_from_floor129 assumes the short and long tests at 129–130 edges and both endpoint tests. All four and general Erdős #151 remain open. Tranche 92 is partial. Lean is UNVERIFIED.

---
# One fewer row at 75 edges

## A deletion from order 33

### 718   A unique list of six

Let H be triangle-free with independence number at most eight. Delete a vertex and its neighbors, leaving 26 vertices. When the degree is at least six the earlier floor gives 75 edges. Test equality using the 23,409 numbered tables of §§678–685. Enlarge each neighbor row to a maximal independent set. Its signature lists the independent sevens it misses. Two rows missing the same seven are impossible, even when the rows are equal.

No signature is empty. The maximum number of pairwise compatible rows is four on 17,484 tables and five on 5,924. On the last table there are 726 maximal rows, all of size seven. In its stored numbering there is just one increasing list of six compatible masks.

> 1483, 2759, 303189, 544938, 4538417, 9076786.

### 719   The smaller independent set

In this numbering the positions 12, 14, 16, 20 and 22, counting from zero, are independent. The first, second, third and last rows all miss these five positions. So did the original rows. Adjoining the corresponding four neighbors gives nine independent vertices.

Thus a degree of at least six suffices for 76 edges on the 26 vertices left. The change from seven to six matters when H has order 33.

---
# Seven rows at 66 edges

## Using the edge budget

### 720   Repeating a row

Now let H have 33 vertices and at most 116 edges. At degree seven the deletion leaves 25 vertices with at least 66 edges by §657. For equality use the 21,493 tables of §§701–702. Of these, 21,415 exclude seven compatible rows by signatures alone. Of the other 78, exactly 64 admit a row R with empty signature.

If R occurs, reserve one occurrence. For the six other rows use as tests all independent sevens and all independent sixes missed by R. No two can miss a common test. In each of the 64 cases the new signatures are all nonempty and no six are pairwise disjoint. This excludes even repeated uses of R.

### 721   When seven signatures are disjoint

After this exclusion, the 78 tables give 106,863 lists of seven enlarged rows. For 76 of the tables a total of 78 independent sixes suffices to refute every list. In each list some specified six is missed by at least three rows.

On tables 19166 and 19167 the full test of §590 leaves 72 and 16 lists respectively. The numbers of forced entries are as follows.

> 44 entries on 3 lists, 45 on 65, 46 on 17 and 47 on 3.

Only 116 − 7 − 66 = 43 entries are available. Consequently every deletion at seven leaves at least 67 edges under this size assumption.

---
# A floor at 33 vertices

## Applying the unmarked bound to the long test

### 722   A common line

In §720 let c be the surviving edge count at degree d. The cap-seven cutoff at order 29 gives d ≥ 4. For d from four through eight use the respective floors 93, 84, 76, 67 and 56. Thus

> 2c + 2d² ≥ 8d + 176.

By §654 the sum gives (33 − 8) · 232 ≥ 33 · 176, contrary to 5,800 < 5,808. Every such graph on 33 vertices therefore needs at least 117 edges, without any hypothesis on marks.

### 723   Charging every blank

In a long test let row a have six entries U. Delete its mark and U from the 40 vertices formed by restoring all six marks to Q. The other five marks and the 28 vertices C outside U have independence cap eight. Their edge count is

> e(C) + Σ over C of i ≥ 117,

where i is label size. The sum of residual degrees over C is e + e(C), since U is independent. Every blank is in C and every vertex satisfies d + i + [i = 0] ≤ 9. Hence

> e + t + 117 ≤ 28 · 9,      e + t ≤ 135.

There is a six whenever s ≤ 41. At 129 edges this removes (7,p,41) for 13 ≤ p ≤ 18. At 130 it removes (6,p,40) for 16 ≤ p ≤ 20.

---
# Six units of excess at 129 edges

## Where the two spare units can go

### 724   The six triples

Suppose s + 2t + p = 74. Write L = 8 − d as in §708. If B labels have size four, the number of triples is 6 − 2B. Each four-mark vertex has degree five and spends three units of L. Its neighbors have labels of size at most two and spend at least four units by §228. The neighborhoods are disjoint. Thus 14 ≥ 2(6 − 2B) + 7B, forcing B = 0.

Let T consist of the six triples. Deduct two from L on T, leaving two spare units in all. By the deletion floors in §708, every vertex needs at least two units on its neighbors, and every degree below eight needs at least three. In particular every double and triple sees T.

### 725   The degrees of the triples

A vertex of degree five must be in T and uses one spare unit there. Its neighbors must supply at least four units, hence include at least two triples. Every vertex sees T since otherwise it misses this spare unit. The six triples send at least seven incidences within T, hence at least eight by parity. The 28 vertices outside need at least 28 more. This exceeds the available 35. Thus every degree is at least six, and all triples have degree six.

---
# Partitions of the six marks

## Two further restrictions in the sparse test

### 726   There is no seventh six

A further six v would use both spare units. Put S = T together with v. Every vertex sees S and every triple sees it at least twice. Group triples by the unordered partition of the marks into their label and its complement. Triple neighbors lie in the same block. One block would put every double and triple on its two sides, giving s ≤ 36 by §317, whereas s ≥ 40.

In any block of size m the internal degree sum plus the contacts to v is at least 2m. There are at least two vertices since every triple sees T. For m = 2 the internal edge would force both ends to see v. Thus there are two blocks of size three. Each has at most two edges, so needs two contacts to v. The degree sum on S is now at least 12 + 4 + 27 > 42. Consequently the sixes are precisely T and the remaining loss gives two sevens.

### 727   A matching on the triples

Suppose s ≥ 45. Two blocks cannot cover T by §317, since all doubles see T. The blocks are therefore three single edges. There are at least two doubles since their number is (s − p − 18)/2 and p ≤ 24. Choose two. They spend all the spare loss. Each triple needs one of them as a neighbor. The ends of each edge see different doubles by triangle freedom. The double labels are disjoint since they lie on opposite sides of a partition.

Each double or triple sees a triple whose partner sees a chosen double. The original label is therefore disjoint from the label of that chosen double. For each mark on one chosen double the entire row avoids the other double's marks, hence has length at most seven by §35. This gives s ≤ 4 · 7 + 2 · 8 = 44 after all, removing (2,24,46) and (3,23,45).

---
# The last profile at 132 edges

## The gains from restoring four marks

### 728   All sixes

Take (t,p,s) = (2,24,40) as in §714. Call a mark a six when its row has length six. Two marks are linked if they label a double. For a six a let f(a) sum the degrees among doubles of its two doubles. By §§714–715, without requiring a to be good,

> Σ over b different from a of M(a,b) ≤ 53 + f(a).

Delete a first. The second deletion leaves n = 38 − |U| vertices with 172 − 9|U| + M(a,b) edges by §192. For n = 24,25,26,27 the respective floors are 56,66,76,84. In the middle two cases the second degree is seven or six in the graph of order 33, so §§657 and 719 apply. Thus M is at least 10,11,12,11 respectively. Using the actual five gains on each six in §716 leaves 2,968,755 labelled graphs.

### 729   An external placement test

In the restoration the four remaining marks are independent. Each has exactly four private neighbors. No vertex sees three marks and no two marks share more than one neighbor. There are n − 22 common neighbors counted once each, and two blanks. To test a numbering, choose the marks in increasing order. After k choices the number of neighbors unique to any chosen mark must be between four and 4 + (4 − k). At k = 4 require exactly n − 22 vertices hit twice.

None of the 21,493 tables at 25 vertices and 66 edges admits this placement. Thus for our pairs the floor at 25 rises to 67. This and the subsequent placement and contact exclusions are external.

---
# Two small windows and one large one

## Forcing twelve contacts except at linked sixes

### 730   Restorations of order 24

Check 56 and 57 edges by §654 at slope four and intercept 94 and 96 respectively. The cap-six floors for orders 16 through 23 used here are 14,24,30,37,44,51,57,66. The first follows already from the Turán bound on the complement. Restore the d = 23 − q rows with exactly e − c − d entries as in §701.

| q,c | Tables | Lists at 56 | Lists at 57 |
| 18,30 | 1 | 0 | 432 |
| 18,31 | 15 | 522 | 13,530 |
| 18,32 | 382 | outside | 32,134 |
| 19,37 | 11 | 302 | 7,502 |
| 19,38 | 417 | 368 | 19,596 |
| 19,39 | 10,447 | outside | 9,358 |
| 20,44 | 15 | outside | 2,033 |

The 1,192 and 84,585 lists give 51 and 3,419 distinct numbered images. None passes §729. Thus the floor at 24 rises to 58. We now need M ≥ 12 except at linked sixes where n = 27. This leaves 141,300 labelled graphs.

### 731   Two linked sixes

Let the sixes a,b share double z. Their other partners cannot be sixes. Indeed if both partners of a were sixes the remaining three marks would need ten incidences but could supply only six among themselves and at most two to the two partners.

Suppose the restoration H has 84 + p edges for p = 0 or 1. Since n = 27 this means M(a,b) = 11 + p. There are five doubles C avoiding a,b, forming five of the six possible labels on the four remaining marks. Those marks have degrees 7,7,6,6 in H.

---
# A deficit on five doubles

## Counting the nine pairs meeting a or b

### 732   An upper bound on the degree sum in C

Write x,y for the other doubles on a,b respectively. Let B count edges from C to the 16 remaining private vertices and two blanks, k edges within C, r edges from C to the private groups of a,b, l edges to x,y and t edges to z. Write g for the edge indicator between x and y. Thus r + B + 2k + l + t = 35.

Let u,v be the blank contacts of the two deleted private groups, E their mutual edges and h the blank degree of z. Summing the nine values of M touching a or b gives

> 107 + p ≤ Σ M ≤ 92 − u − v − E − 2h + r + 2t + l + g.

Indeed start the two row sums at 2(32 + 14), deduct blank contacts and count each double neighbor once more. Subtract M(a,b) once. This cancels the private contacts to the opposite doubles, subtracts E and leaves one copy of g. We dropped the blank costs at x,y.

By §66, u + v + E + h ≥ 10. Thus B + 2k ≤ 10 − p + t + g ≤ 16 − p. The degree sum on C in H is 10 + B + 2k ≤ 26 − p.

### 733   Deletions inside H

At degrees four through seven the respective floors for surviving edges are 61,53,46,40. Here are the extra checks beyond §§574–575. At both sizes replay all exact rows at (19,37), (19,38), (20,44), (20,45), (21,51), (21,52). Only (20,45) and (21,52) yield lists, eight each at 85, with no placement by §729. This includes the check of budget 40 on all 417 inputs at (19,38), where §593 alone would allow equality. At (22,60) no four rows fit even budget 21. Section 658 already excludes (19,39) through 85.

---
# Why the shared pair costs thirteen

## Reversing the neighbor sums

### 734   The loss that cannot be hidden

Put L = 7 − d in H, and write b(L) = L(L − 1)/2. By §732 the loss R on C is at least 9 + p. By §733 the sum of losses at the neighbors of any vertex is c + 7d − 84 − p ≥ 5 − p − L + b(L).

Sum over C and the other 18 unmarked vertices O. Their total loss is 19 − 2p. In reverse the four marks contribute 12. A double contributes (5 − L)L because two neighbors are marks. A vertex of O contributes 6L − 2b(L), less L if private. Hence

> R + Σ over C of (L² + b(L)) + Σ over privates of L + 3 Σ over O of b(L) ≤ 30 + 9p.

Each blank has L − 3b(L) ≤ 1. The last two terms therefore cost at least 17 − 2p − R. But L² + b(L) ≥ 4L − 3 for integer L. This gives 21 + 4p ≤ 4R − 15 ≤ 13 + 11p, impossible for either p.

### 735   The last two label families

Thus M ≥ 13 at linked sixes. Elsewhere at a six we retain 12. By §728 each six needs f ≥ 7 plus its number of linked sixes. Only sixteen representative graphs survive §716, eight on each of two inventories of weight 180, giving 2,880 labelled graphs. Number the doubles from zero in the displayed orders.

> Family 7    01, 02, 03, 12, 13, 24, 35, 45.

> Family 9    01, 02, 03, 12, 14, 34, 35, 45.

---
# Integer certificates for the sixteen graphs

## A small system of edge counts

### 736   Variables and valid inequalities

Let u(a) count edges from private group a to the blanks and h(i) those from double i to the blanks. Write E(a,b) for private edges between groups and X(i,a) for edges from i to group a, zero on its own marks. Impose the following conditions.

All counts are nonnegative integers. Blank contacts total at most 16 and u ≥ 2, h ≤ 2. The degree sums at each private group and double are 32 and seven. Include all fixed double edges.

The independent neighbors of a private vertex use all five other marks by §35. Thus each group has at least four edges to each other row. Likewise a double sees all four other marks. If its double neighbors miss one, the corresponding X is positive.

At a double, h + X(i,a) ≤ 4. Two X values there total at most five, or four if the marks are linked, since the linking double can join those private neighbors. Adjacent doubles have at most four contacts combined to each group.

E ≥ 3 and at a link i = ab both u(a) + E(a,b) + h(i) and the analogous sum at b are at least eight. Impose §735 on M, adding E, both directions of private contacts to opposite doubles and the fixed double edges.

### 737   Independent doubles

Choose k = 3 or 4 marks. Take a nonempty independent set I of doubles supported on these marks. Let j count the other supported doubles missed by I. From these j vertices, two blanks and 4k private vertices retain only nonneighbors of I. Their cap is k + 3 − |I|. For caps zero through seven use the order limits 0,2,5,8,13,17,22,28. Thus the sum of the contacts of I to the blanks and these private groups is at least 4k + 2 + j minus the applicable limit.

---
# Two triangles of labels

## The last certificate in each branch

### 738   Eight contradictions and eight reductions

Use the row order in contacts132.py. Each certificate in contacts132.json gives nonnegative integer multipliers on inequalities oriented with the variable sum on the left and a lower bound on the right. Their sum has no positive coefficient and has positive right side. This disposes of all eight graphs of family 7 directly.

For family 9 the sixes are 2 and 5. First exclude u(2) + u(5) ≥ 5. Next exclude h(i) = 0 for i = 0,5. Then exclude h(i) ≥ 1 for i = 1,3,6,7. Add each consequence before the next test. This leaves two disjoint triangles of labels on 201 and 534. Write X for the six in each triangle and Y,Z for its partners. The doubles XY and XZ miss the blanks and YZ hits at least one. Also u(X) = 2. On both sixes f = 7, so all inequalities of §715 are equalities by §728 and the five lower bounds of twelve. Hence E(X,Y) = E(X,Z) = 6.

### 739   The blank patterns

The cost of a triangle is its blank contacts on the three private groups and three doubles. Each costs at least seven. Adjacent blanks have just fourteen contacts in all, giving equality on each triangle.

Call a group regular if each blank has one neighbor in it. These neighbors are distinct by §35. For independent blanks, cost seven would require all three groups regular with YZ hitting just one blank. The matrix check below gives no triangle-free product. So both costs are eight. Either all groups are regular and YZ hits both blanks, or one of Y,Z has an extra contact and YZ hits one blank. Permute the groups and blanks to put the extra contact in Z at the second blank. Its two neighbors include or avoid the neighbor of the first blank.

For each pair enumerate all four by four binary edge matrices, imposing the two sizes of six from §738 and excluding triangles through blanks. On both groups and the blanks missed by their double exclude independent fives, since adding that double would violate §35. Combine three matrices and exclude triangles across the groups.

Use masks 1,2 for the blank neighborhoods in regular groups. Write h for the mask of blanks adjacent to YZ.

---
# Excluding the last entry at 132 edges

## A test on seventeen vertices

### 740   The private matrices

| Blanks | Z, h | Products | Tests |
| Joined | 1,2 and 1 | 352 | 212,608 |
| Apart | 1,2 and 3 | 400 | 57,600 |
| Apart | 1,3 and 1 | 56 | 33,824 |
| Apart | 1,6 and 1 | 56 | 33,824 |

In the last two rows h = 2 gives zero products. Each double must hit its opposite group, else the three doubles and the whole group are independent. Try all nonempty opposite contacts totaling at most six including the blank contacts of the doubles, avoiding triangles with the blanks. All 337,856 choices give an independent seven among these seventeen vertices. This exceeds the cap six on three marks.

### 741   The four formal tests

Add the two lower bounds of seven from §740 to §737. The last integer certificate for each graph now gives a contradiction. Thus the sole entry at 132 edges is excluded externally. The 72 certificates use at most 39 rows each with multipliers at most thirteen.

| Edges | In source | With external exclusions |
| 129 | 167 | 167 |
| 130 | 78 | 78 |
| Sparse | 245 | 245 |
| 131 | 24 | 22 |
| 132 | 1 | 0 |

All four tests in bound_from_floor117 remain formal hypotheses. External checks exclude the short test and 132. The long tests at 129–130 and 131 and general Erdős #151 remain open. Tranche 93 is partial. Lean is UNVERIFIED.

---
# A second gain on a mixed pair

## Forty incidences without an extra edge hypothesis

### 742   How often can two marks repeat?

In a passing long layer, §166 gives s ≥ 39. At equality §§670–671 and 686 give t = 3 and p = 23 or 24. No exclusion of a spanning copy is needed here. Call a pair of marks repeated if they occur together at two different vertices.

With 23 private vertices all eight doubles are distinct by §686 and there is no repeated pair. With 24 private vertices there are six distinct doubles and one triple. Any repeated pair must be a double inside the triple. Two such doubles would share a mark. Together with the triple and that mark's four private vertices they would give seven independent vertices on three marks. Thus at most one pair repeats. In both cases §§686–688 give w ≤ 24.

### 743   The mixed pairs

There are three rows of length six and three of length seven, or four sixes, a seven and an eight. In the first case §663 gives B − C ≥ 12. Each seven uses at least four marks by §35, hence meets a six. At least two of these distinct pairs meet exactly once by §742. In the second case §663 charges at most one miss between longer rows, one at the eight and no loss. Thus B − C ≥ 13. The seven meets at least two sixes, including one exactly once.

A six and seven meeting once have union size twelve. At order 26 the floor of 76 in §719 adds one to the bonus already counted. The net gain is therefore at least fourteen in both cases. With at most two blank edges, §666 now gives

> 1122 = 1040 + 18 · 3 + 2 · 14 ≤ 28 · 39 + 24 + 4 = 1120.

Thus s ≥ 40. This removes both three-blank entries at 39 from the source list at 131, leaving 22.

---
# Four blanks and large private groups

## At 131 edges and forty incidences

### 744   Placing four marks

Take p = 23 or 24. In the restoration of §192 all private neighbors of each retained mark survive. Any larger label meeting a deleted mark disappears. Thus at order 25 there are four independent marks, four blanks, seventeen vertices hit by the marks and at most two hit more than once. The private counts are 3,4,4,4 or 4,4,4,4 up to permutation.

Try the marks in increasing order, keeping their union of neighbors and the vertices hit at least twice. After k choices the latter count cannot exceed two. Each current private count must be at least three and at most one may be below four, since these counts can only fall. The union must leave room within seventeen for three new private neighbors per remaining mark. At the end require union size seventeen.

None of the 396 tables at 65 edges admits this placement. Thus the floor at order 25 rises to 66 for every pair. This and the following exclusions at 131 are external.

### 745   Deleting a six first

If a deleted mark has six entries, §723 bounds the intermediate edge count from above by 252 − 131 − 4 = 117. The next deletion at order 25 has degree seven. To leave 66 edges its seven rows could use at most 117 − 7 − 66 = 44 entries. By §§720–721 only tables 19166 and 19167 need testing. Neither admits the placement of §744. The floor rises to 67 on these pairs.

At orders 22,23,24,26,27,28 retain 42,49,56,74,84,93 as in §662, using 73 at 26 for two eights and 76 there for a pair touching a six. Exclude orders above 28 as before.

---
# From the floors to the private rows

## Two external exclusions at 131 edges

### 746   The surplus on fifteen pairs

By §§651 and 694 all degrees attain their caps. Every positive vertex sees another and none has four marks. The positive set Z has three triples and four doubles for p = 23, four triples and two doubles for p = 24. Generate labels as in §183. Every row has six to eight entries. For every set K of marks and a in K, at most 3 + |K| row entries at a have labels contained in K.

For a row union of size u put m equal to the floor of §§744–745 at order 38 − u, plus 9u − 171. This bounds M from below by §192. With weights w = i − 1 on Z, let H sum the products of weights over unordered edges of Z. Set

> N = 131 + Σm − 8p − Σ over Z of i(9 − i).

With d blank edges and h counting blank neighbors on Z, §193 gives total surplus R = H + d − Σwh − N. Require H ≥ N − 4 and enumerate triangle-free graphs on disjoint labels with no isolates and at most 6 − w(x) − w(y) common neighbors per pair by §189.

### 747   Matching the contacts

Try h from zero to three and d from one to four with R ≥ 0. For two copies of a triple K at least 4 + Σ over K of |Pₐ| − 13 blank contacts are needed between them. Their private groups and the blanks missed by both have cap four. Match the rows by §§194–195. The successive counts are

| Stage | p = 23 | p = 24 |
| Labels | 5,857 | 2,202 |
| Partners | 3,248 | 394 |
| Graphs | 87 | 1 |
| h and d | 33 | 0 |
| Blank sums | 47 | 0 |
| Matches | 0 | 0 |

The partner test requires a disjoint label for each member of Z. Neither profile survives, leaving twenty at 131.

---
# A tight cut at 129 edges

## Degree loss inside and outside the triples

### 748   Counting cuts left at 67

Work in the long test at 129 edges. A degree-eight deletion leaves at least 67 edges by §707. Let a,b count degrees five and six. For degree d and c edges left after closed deletion, compare 2c + 2d² with 14d + 152. The differences at the floors are

| d | c | Difference |
| 5 | 93 | 14 |
| 6 | 84 | 4 |
| 7 | 76 | 0 |
| 8 | 67 | −2 |

The sum of differences is 20 · 258 − 34 · 152 = −8 by §654. A negative term requires exactly 67 at an eight. At least 4 + 7a + 2b deletions have this form. At each, neighbor degrees sum to 129 − 67 = 62. The loss from eight totals two, so at least six neighbors have degree eight.

### 749   Two shared neighbors

Suppose s + 2t + p = 74. By §§724–726 the six triples T have degree six, two vertices S have degree seven and the remaining 26 vertices V have degree eight. Write M for twice the edge count in T and h for the number of edges between T and S. Each triple sees T and needs at least two neighbors in T together with S. Thus M + h ≥ 12.

Let y count vertices of V missing T. Only 36 − M − h edges go from T to V, so y ≥ M + h − 10 ≥ 2. All y see both sevens by §724. These sevens are therefore nonadjacent. Each now needs at least two triple neighbors. By §189, y plus the number of shared triples is at most four. Thus M ≤ 10 and neither seven sees more than five triples.

---
# Eight vertices below degree eight

## The external count at excess six

### 750   The two sevens and their labels

Write U = T together with S. Sort the six triple labels and their six mark columns as in §183. Generate three to five edges joining complementary triples, with no isolates. Choose two ordered independent subsets of T of sizes two to five for the neighbors of the sevens. Impose §749 with the lower bound M + h − 10 for y, and §189 on every pair in U.

The sevens carry at most two marks each. Sort their labels, avoiding all marks on adjacent triples. If r sevens are doubles then s + t = 46 + r since V consists of blanks and private vertices. Distribute the remaining private vertices over the six groups. Check row lengths and §35 on each row's union of labels and on each individual label containing the row mark.

Use §192 with initial count 129 + s. Add one for each private seven in the row union. Bound M(a,b) from above by counting actual edges within U and all possible edges with an end in V between the exclusive row parts. Compare with 42,49,56,65,73,84,93 at orders 22 through 28.

### 751   Contacts required by an independent set

Take a nonempty independent I in U and let K be its marks. Vertices outside I with labels in K and no neighbor in I have cap min(8,3 + |K|) − |I|. Reject a negative cap. For caps zero through six use order limits 0,2,5,8,13,17,22. Count eligible nonneighbors in U first. Among blanks and private vertices on K in V, all beyond the remaining limit must meet I.

For a mark outside K, suppose all triples outside I carry it and at least one seven is in I or carries it. Every private vertex of V on that mark must meet I to receive two units of loss. Otherwise reserve one edge per member of I still needing that mark after its neighbors in U are counted. These charges concern disjoint groups. Their total cannot exceed the available edges from I to V.

---
# Six exclusions among seven profiles

## The remaining tests after counting contacts

### 752   The assignments

Here are the numbers of assignments to U and the private counts in V at each step. The last column uses §751.

| t,p,s | Initial | After pairs | Contacts |
| 3,24,44 | 8 | 8 | 0 |
| 4,22,44 | 24 | 16 | 0 |
| 4,23,43 | 224 | 224 | 0 |
| 4,24,42 | 2,738 | 2,738 | 974 |
| 5,21,43 | 232 | 96 | 0 |
| 5,22,42 | 2,616 | 1,168 | 0 |
| 6,20,42 | 1,152 | 240 | 0 |

At (4,24,42) neither seven can be blank. It would need six private neighbors by §35 and two triple neighbors by §749. With no doubles, both sevens must therefore be private. This leaves 174 assignments. An assignment does not supply a graph on V.

### 753   The conditional reduction

The new reduction bound_from_sparse94 still assumes the short test, the sparse long test and two endpoints. The scalar counts after the preceding steps are

| Edges | In source | With external exclusions |
| 129 | 167 | 161 |
| 130 | 78 | 78 |
| Sparse | 245 | 239 |
| 131 | 22 | 20 |
| 132 | 1 | 0 |

The short test and 132 are excluded externally. All four formal tests and general Erdős #151 remain open. Tranche 94 is partial. Lean is UNVERIFIED.

---
# Extending a 67-edge cut

## A search independent of the six marks

### 754   Choosing the root

By §748 a remaining graph at 129 edges must have a degree-eight deletion leaving 25 vertices and 67 edges. To enumerate the latter graphs, choose a root minimizing 2c + 2d² − ad with c edges left at degree d. Its score is at most 2e(n − a)/n by §654. For each stage the table gives n,e, the cap before deletion, a and the possible cut orders q with their edge counts.

| n,e | Cap | a and possible cuts |
| 14,23 | 5 | 8 gives 8/4, 9/7–9, 10/10–12 |
| 19,40 | 6 | 5 gives 13/15–16, 14/20–23, 15/25–27 |
| 25,67 | 7 | 6 gives 18/30–32, 19/37–40, 20/44–46 |

Use the earlier floors including 37,44,51 at cap six on 19,20,21 vertices. Restore d = n − 1 − q independent rows with e − c − d entries. Discard a list if another vertex scores lower. Only equal adjacency tables after renumbering are merged. The first two stages give 1,588 and 172,534 tables respectively.

### 755   Eight rows on a cut

A graph of order 34 with such a cut has at least 129 edges by §706, hence at least 54 entries on its eight rows. Each has length at most seven. At least six rows are sevens and none is shorter than five. Enlarge them to maximal independent sets. Their pair unions still have size at least nine by §704, so they are distinct. No two miss a common independent seven.

Try increasing lists satisfying these conditions with at least 54 entries. Allow every deletion of entries down to 54. Reject whenever r rows miss an independent set of size 9 − r. The root itself could join at most seven vertices of the cut. The six cuts of this kind in base34 serve as controls. The counts in §753 precede this search.

---
# The 25-vertex family at 67 edges

## An external count using all ten branches

### 756   Restoring a minimum root

The three stages of §754 give the following counts. A list contributes to the Minimum column if its root attains the minimum score, allowing ties. The last column counts distinct renumbered outputs after pooling all branches at that stage.

| Order | Lists | Minimum | Outputs |
| 14 | 69,467 | 37,432 | 1,588 |
| 19 | 3,308,863 | 964,629 | 172,534 |
| 25 | 8,494,351 | 1,781,901 | 613,285 |

To renumber, refine vertex colors using counts of neighbor colors. A collision in the integer encoding can only delay separation. When refinement stops short of singleton classes, split off each possible member of one tied class in turn and continue. Every resulting table is a permutation of the input. Only equality of the actual tables is used to discard a duplicate.

### 757   The tables with eight rows

Of the 613,285 tables, 1,178 give 181,552 enlarged lists in the pair test of §755. Only five tables admit actual rows. On these five, repeat the search by listing all independent subsets of sizes one to seven. Try all maximal rows with disjoint signatures, without imposing the length or union filters. Every signature here is nonempty. Test §706, then delete optional entries in all ways retaining at least 54 entries and test again.

| Index | Lists | After §706 | Actual |
| 32502 | 4 | 4 | 9 |
| 101906 | 1 | 1 | 2 |
| 144119 | 1 | 1 | 2 |
| 177475 | 2 | 1 | 2 |
| 179356 | 1 | 1 | 2 |

The first column is the zero-based index in the sorted family. Both searches give the same seventeen lists of actual rows.

---
# The graph at 129 edges

## The unmarked test and its consequence for the marks

### 758   A spanning copy in every list

Compare each graph with base34 plus up to two edges. There are thirteen possible edges between sevens with no common neighbor. Any two additions must be disjoint. Check each bijection on all 258 directed edges of base34. All seventeen lists contain a spanning copy, one at 129 edges and eight each at 130 and 131.

Conversely, take all cuts at 67 on these extensions. Up to renumbering they give the same five tables and the same one, three and seven graphs respectively. Thus a degree-eight cut at 67 forces a spanning copy by external enumeration.

A triangle-free graph on 34 vertices with independence number at most eight and 129 edges is therefore isomorphic to base34. Indeed a cut at 66 suffices by §707. In its absence §748 forces a cut at 67, and a spanning copy already uses all 129 edges.

### 759   Returning to the long test

Outside a spanning copy, each deletion at degree eight now leaves at least 68 edges. At 130 edges the neighbor loss u of §708 is at least 3,2,2,2 at degrees 5,6,7,8 respectively. The remaining counts are

| Edges | In source | With external exclusions |
| 129 | 167 | 0 |
| 130 | 78 | 78 |
| Sparse | 245 | 78 |
| 131 | 22 | 20 |
| 132 | 1 | 0 |

The alternative bound_from_copy67 assumes the unmarked copy test to reduce the sparse test to 130. This hypothesis and the four tests of §753 remain open in Lean. General Erdős #151 remains open. Tranche 94 is partial. Lean is UNVERIFIED.

---
# Seven rows at equality

## The last three lists on a cut with 66 edges

### 760   Forced entries exhaust the budget

Take a triangle-free graph on 33 vertices with independence number at most eight and at most 117 edges. Delete the closed neighborhood of a vertex of degree seven. The remaining 25 vertices span at least 66 edges by §657. Suppose there are exactly 66. The seven rows then have at most 117 − 7 − 66 = 44 entries altogether.

By §721 only three lists of enlarged rows can meet this budget. All occur on table 19166. The forced entries of each row belong to its original row. Equality of the sums therefore identifies every original row, even when rows are counted with multiplicity.

For each list take only its forced entries. The three independent witnesses, written as bit masks in the numbering of that table and sorted by mask, are

> 1115136, 2130176, 16787456.

Each is a triple missed by at least six of the corresponding seven shortened rows. Those six neighbors of the deleted vertex and the triple give an independent nine. All three lists fail. Thus every such deletion leaves at least 67 edges.

### 761   A higher floor on two orders

In §723 the intermediate graph has at most 252 − e − t edges. When e + t = 135 it has exactly 117. If the second deletion leaves order 25, its degree is seven and §760 applies. If it leaves order 26, its degree is six and §719 gives 76 edges.

In either case the gain above 9n − 160 at the restored order n is at least two. This applies whenever one deleted mark has six entries. We use it at both (e,t) = (130,5) and (131,4).

---
# Loss at 130 edges

## Consequences of the unmarked test of §758

### 762   Counting the cuts at 68

In the remaining long test, assume that every degree-eight deletion leaves at least 68 edges. This follows externally from §758 and the exclusion of a spanning copy. As in §748 use a,b for the numbers of fives and sixes and c for the edges left at a vertex of degree d.

| d | Floor on c | 2c + 2d² − 16d − 138 at the floor |
| 5 | 93 | 18 |
| 6 | 84 | 6 |
| 7 | 76 | 0 |
| 8 | 68 | −2 |

The differences sum to 34 · 260 − 16 · 260 − 34 · 138 = −12. A negative term occurs exactly at an eight leaving 68 edges. There are at least 6 + 9a + 3b such vertices. At each the eight neighbors have degree sum 130 − 68 = 62, so there is either one six or a pair of sevens among them. All the other neighbors have degree eight.

### 763   Capping the loss

Use L = 8 − d as in §708. Every neighborhood has total loss at least two by §759. This remains true after replacing every L by min(2,L). Reversing the sum over neighborhoods and using

> d min(2,L) + 7d + 11[d = 5] + 2[d = 6] = 56

gives 11a + 2b ≤ 34 · 56 − 7 · 260 − 68 = 16. Since a vertex carrying i marks satisfies i + d ≤ 9, the excess E = s + 2t + p − 68 is at most 2a + b. In particular E ≥ 5 precludes a five.

---
# Choosing a root on 25 vertices

## The 68-edge search before the outer restorations

### 764   Minimum scores

Use §754 with coefficient 10 at order 25. The mean score is 136 · 15/25. The possible cuts before testing their rows are

> 17/24–26, 18/30–34, 19/37–40, 20/44.

The notation q/c gives order and edges. At 17/24 choose a minimum root with coefficient 2. Only degree three leaving 13/15 is possible. On the unique table at 13/15, try independent rows of total length 24 − 15 − 3 = 6. There are 60 independent fives. No list of three rows avoids two rows missing a common five. This proves the floor 25 at order 17 and cap six, leaving twelve outer branches.

### 765   Nine inner stages

The inner stages use the same score and restoration rule, with coefficient in the last column. An output counts a distinct renumbered adjacency table after the minimum test.

| Order | Edges | Outputs | Coefficient |
| 13 | 17 | 45 | 5 |
| 13 | 18 | 375 | 5 |
| 14 | 23 | 1,588 | 8 |
| 17 | 24 | 0 | 2 |
| 17 | 25 | 2 | 2 |
| 17 | 26 | 30 | 2 |
| 18 | 33 | 8,652 | 3 |
| 18 | 34 | 160,573 | 3 |
| 19 | 40 | 172,534 | 5 |

On inputs 17/25 and 17/26 respectively, 48,864 and 2,398,839 lists give 16,112 and 6,796 minimum roots. Renumbering leaves 1,994 and 511 tables. At 130 edges the eight rows need 130 − 68 − 8 = 54 entries. No table admits eight enlarged rows passing the length and pair tests of §755. A second search drops the length test. It bounds the packing size by five, six and seven on 1,494, 979 and 32 tables respectively.

As a control all 120 such cuts on the thirteen one-edge additions to the reference graph recover their original rows. This leaves ten branches at 25/68 to investigate. The profile exclusions below do not depend on completing this search.

---
# Five blanks at forty incidences

## One unit of loss beyond the labels

### 766   A lower bound on the product

Take e = 130, s = 40 and t = 5 under §762. Use q,z,W,w,R,g,G from §664 and u,L from §708. Write m for twice the number of edges among blanks and F for the total gain on restored pairs above 9n − 160, counting the loss on a pair of eights. The exact count of §192 gives

> 1040 + 18t + 2(G + F + R) ≤ 28s + w + m.

Here ΣL = 12 and W = 11. Put δ = L − q. There is just one unit of δ, and each vertex sees at most three blanks. Summing u ≥ 2 over the blanks gives R ≥ 10 − 3 = 7. By §663, F ≥ 9. Triangle freedom gives m ≤ 12, improved to m ≤ 10 at p ≥ 19 by §310. Thus w − 2G is at least 30, or 32 at p ≥ 19.

### 767   The first price

Write j = max(0,i − 2) for the excess at a vertex and D = L(L − 1) + 2g. For 5 ≤ d ≤ 8 and 0 ≤ i ≤ 9 − d one has

> qz + 8j + 4δ ≤ 2q + 2(u − 2) + 2D − 2g.

Indeed z ≤ u and u ≥ 2. For i = 4 use also z ≤ 5 since positive neighbors must be doubles and d = 5. These bounds suffice by substitution in the fourteen cases.

Reversing the neighbor sum gives Σu = ΣdL = 84 − ΣL(L − 1). Summation therefore gives w − 2G ≤ 50 − 8E. Here E = p − 18. Hence 18 ≤ p ≤ 20.

---
# Reversing the positive contacts

## Nine or ten vertices with at least two marks

### 768   The cost on the support

Let Z consist of the positive vertices, those with q > 0. At each vertex write n for its number of neighbors in Z. We have n ≥ 1 since u ≥ 2 and Σδ = 1. A triple of degree five spends the spare unit itself. It has u ≥ 3 by §759 and no positive neighbor larger than a triple, so n ≥ 2 in this case.

Let S be the sum of z over Z. Reversing the sum of u − z over Z and charging two for each vertex outside Z gives

> S − 2G ≤ 84 − 2(34 − |Z|) − Σ(D + nδ).

For 1 ≤ n ≤ 8, excluding (i,d,n) = (3,5,1), substitution in the 111 cases gives D + nδ ≥ 6j + 2δ.

### 769   Two excess marks

At p = 20 we have |Z| = 9 and E = 2, so S − 2G ≤ 84 − 50 − 12 − 2 = 20. To recover w from S, count z once more on each triple or twice more on one four-mark label. The latter adds at most ten by §767.

For two triples count their neighbors in Z, then add two if the triples are adjacent. In that case the two neighborhoods are disjoint. Otherwise they have at most two common neighbors by §189. Either way the additional count is at most eleven. Thus w − 2G ≤ 31, contradicting §766.

---
# The one-triple case

## Equality fixes the spare degree

### 770   Five available contacts

At p = 19 the ten vertices of Z include a single triple v. Its neighbors in Z use only the other three marks. At least seven private vertices use these three marks because each private group has size at most four. By §181 the three marks have at most 3 · 6 − 7 = 11 places for the neighbors in Z, so n(v) ≤ 5.

For i ≤ 3 and 1 ≤ n ≤ 8, with n ≤ 5 at i = 3, the 98 cases give

> D + nδ ≥ 3δ + [i = 3] · (1 + n).

At a triple or a vertex with δ positive, equality requires (i,d,n) equal to (3,6,5) or (2,6,1) respectively. Here w = S + n(v). Section 768 gives w − 2G ≤ 84 − 48 − 3 − 1 = 32. Thus §766 forces equality throughout, including R = 7.

### 771   Seven independent vertices on three marks

Let x be the double with the spare unit. It has loss two. The sum of u on blanks is R plus the number of blank neighbors of x. It lies between ten and 7 + 3, so each blank has u = 2. The three blank neighbors of x are independent and see no other positive vertex.

Remove x if present from the five positive neighbors of v. At least four remain. These are independent and have no edges to the three blanks. Together they use at most the three complementary marks. Section 35 permits only six independent vertices on those marks.

---
# Eleven doubles

## Paying for the mixed row pairs

### 772   An upper bound of 35

At p = 18 the set Z consists of eleven doubles. Thus w = S. Now D + nδ ≥ 3δ by substitution for i ≤ 2 and 1 ≤ n ≤ 8. The bound from §768 gives w − 2G ≤ 84 − 46 − 3 = 35.

For a pair of marks let f be its gain with the floors of §§662 and 761, including any loss. Let h count vertices carrying both marks. Call a row longer if it has at least seven entries. With indicator brackets we have

> 4 ≤ 2f + h + 4[both longer] + 2[both six] + 4[miss] + 2[both eight].

Here a miss means a disjoint six and eight. Two longer rows can lose at most one, and only two eights can lose. Two sixes gain at least one. A mixed pair that meets at most once and is not a miss restores order 25 or 26 and gains two. Other mixed pairs gain at least one and have h ≥ 2.

### 773   The net gain

Let l count longer rows and v count eights. Then l + v = 4, and each eight can miss at most one row by §35. Since Σh = 11,

> 60 ≤ 2F + 11 + 4 C(l,2) + 2 C(6 − l,2) + 4v + 2 C(v,2).

Here C denotes a binomial coefficient. For (l,v) = (4,0), (3,1), (2,2) the respective lower bounds on F are 12, 14, 12. Now §766 requires w − 2G ≥ 36. This excludes p = 18 and completes the five exclusions (5,p,40) at 130 under §762.

---
# Four blanks at 131 edges

## Retaining the private groups on restored cuts

### 774   The placement test

Sections 744–747 leave p = 20,21,22 at t = 4 and s = 40. Saturation in §651 gives L = q. By §759 the floors at degrees 5,6,7,8 are 93,84,76,68. Hence u ≥ 1 everywhere. Each positive vertex has a positive neighbor and the four blanks send at least four units of weight to positive vertices.

Retain the number d of edges on the blanks, between one and four by their independence cap and triangle freedom. When two marks are deleted the other four retain their private groups unchanged, at least p − 8 ≥ 12 vertices in all. In every table try four independent marks leaving four blanks and at least twelve private vertices. Record the four ordered group sizes, the multiset of surviving labels of size at least two, and d. Sort the group sizes and try all orders within ties.

| Order | Edges | Tables | Distinct records |
| 24 | 56 | 51 | 3 |
| 24 | 57 | 3,419 | 391 |
| 25 | 65 | 396 | 90 |

### 775   Prices depending on d

Use §746 with the floors of §745. For each pair at order 24 raise the floor from 56 to 57 and then to 58 whenever its record is absent at the current value. At order 25 use 67 on a pair touching a six by §761, and otherwise raise 65 to 66 if the record is absent. Calculate N(d) as in §746.

The weighted sum H on positive edges must satisfy H ≥ N(d) + 4 − d. First use the minimum of these four bounds. Equality forces every pair to attain its floor and the blank contacts to cost exactly four.

---
# Equality in the placement test

## The remaining doubles at 131 edges

### 776   Enumerating positive edges

Use the labels of §183. Require each positive label to have a disjoint partner. Next require enough total weight even using all disjoint pairs. Branch on triangles and excessive common neighborhoods as in §746, retaining all graphs with no isolates that meet the weight bound. The successive counts are

| p | Labels | Partners and enough weight | Graphs |
| 20 | 4,761 | 4,758 then 953 | 1,200 |
| 21 | 7,603 | 7,263 then 40 | 0 |
| 22 | 11,831 | 9,433 then 0 | 0 |

At p = 20 every positive is a double and all 1,200 graphs attain equality. Each blank therefore sees precisely one double. Trying all d that give equality yields 1,200 choices at d = 4 and eighteen at d = 2. Every choice needs at least three placements at 25/66. Each choice at d = 2 needs one such placement with five surviving doubles.

### 777   A final census on 25 vertices

On the 21,493 tables at 25/66 take independent quadruples leaving four blanks. Retain only labels of size at most two, with at most five doubles since at least twelve vertices are private. Each blank can see at most one surviving double.

For d = 0,1,2,3,4 respectively, the counts are 0,243,70,16,0. None of the seventy at d = 2 has five doubles. Thus both alternatives in §776 fail. This excludes the last three four-blank profiles at 131 externally. The argument uses §758 and needs no enumeration at 25/68.

---
# The saturated cases at high excess

## The graph on triples at 130 edges

### 778   Five triples

Keep §762 and suppose s + t = 46, so L = q everywhere. At E = 5 or 6 there are no fives by §763. Thus the triples T are exactly the sixes. There are 12 − 2E sevens, all doubles, and every other vertex has degree eight.

At E = 5 the triples supply thirty incidences to neighborhoods. Every vertex missing T must see both sevens to receive loss two. Those sevens have at most four common neighbors by §189. Hence exactly four vertices miss T and every other vertex sees a unique triple.

In T every degree is at most one. Since each seven sees a unique triple, at most one triple can miss T. Parity gives two edges and one isolated triple, which sees both sevens. Each edge joins complementary labels. Any complementary pair must be adjacent since otherwise the layer test requires a common neighbor, contradicting uniqueness of a triple neighbor.

### 779   Six triples

Here (t,p,s) = (4,24,42). All vertices see T and the 36 incidences permit only two beyond one per vertex. Thus T has three or four edges, with no isolated vertex. Each triple label occurs at most twice by §35 applied with a full private group on one of its marks.

Four edges would use both extra incidences inside T. They would also require at least two distinct labels occurring twice. Indeed with at most one such label the complementary blocks have at most three edges in total. Each repeated label needs at least three blank contacts by §318 since 4 + 12 − 13 = 3. Only four are available. Thus T is a matching.

---
# The remaining tests

## The separation at 67 edges

### 780   A check at 131 before placement

At (e,t,s) = (131,4,40), suppose all eights leave at least 69 edges. Then u ≥ 2 outside Z. Saturation gives W = 10 and E = p − 20. At most one label has size four by §694 and E ≤ 4. Thus the sum of intersections across pairs joining sixes to longer rows is at most eleven, since a label contributes at most the integer part of i²/4.

Summing the inequality of §772 over all pairs with the intersection term only on mixed pairs gives F ≥ 12. The other terms already suffice on unmixed pairs. By §766 with the new parameters, R ≥ 8, G ≥ 2E and m ≤ 8 give w ≥ 24 + 4E. Yet ΣdL ≤ 70 − 2E and

> w ≤ ΣdL − 2(4 + p) + 8E ≤ 22 + 4E.

Count z once on Z. Each excess mark adds at most eight. For a triple its positive neighbors use at most 18 − (p − 12) ≤ 10 slots by §181 and each contributes at most two thirds of its size. For four marks use §767. This forces a cut at 68 under §759. The placement exclusion works without this extra check.

### 781   Status of the reduction

The alternative theorem bound_from_sparse95 assumes the unmarked copy test of §758. The 130-edge list then drops from 78 to 73. The 131-edge list has 22 entries in source and seventeen after the external tests. The short test and the 129- and 132-edge long tests are excluded externally.

All four formal tests of §753, the copy hypothesis and general Erdős #151 remain open. Tranche 95 is partial. Lean is UNVERIFIED.

---
# Five vertices of degree six

## A second deletion at 130 edges

### 782   Using all thirty contacts

Take a triangle-free graph Q of order 34, cap eight and 130 edges. Assume as in §762 that every eight leaves at least 68 edges. Suppose exactly five vertices have degree six. Their set T accounts for ten of the twelve units of loss. There are two sevens y,z and no five.

Every vertex missing T sees both y and z by §759. The sixes have thirty incidences in all, so at least four vertices miss T. Thus y,z are nonadjacent and by §189 they have at most four common neighbors. It follows that

> Number of sixes adjacent to v + [v sees both y and z] = 1

at every vertex v. In particular y and z each see a unique six. Since the degree sum within T is even, at least one of the five sixes misses T. It must be their shared six a. This argument needs no marks.

### 783   Three neighbors on the second side

Delete y and its neighbors. The remaining graph has 26 vertices and 130 − 6 − 6 · 8 = 76 edges. In it z has just three neighbors, those exclusive to z. Each had degree eight in Q. Each loses at most three neighbors, since it cannot see any of the four common neighbors by triangle freedom.

Delete z and its three neighbors as well. The remaining H has order 22, cap six and at most 76 − 3 · 5 = 61 edges. Its minimum degree is at least four by the order bound 17 at cap five. At a vertex of degree four, §§568–569 give six layouts of sizes 63,63,64,64,64,64. Thus every vertex in H has degree at least five.

---
# Counting the neighbors of the sixes

## The last two contacts and the effect on the marks

### 784   Twenty-four contacts in twenty-two places

The four sixes other than a belong to H since neither y nor z sees a second six. Each has at least five neighbors in H. Also a sends four edges into H. Indeed its neighbors other than y,z cannot meet either of those two vertices by triangle freedom.

Hence there are at least 4 · 5 + 4 = 24 ordered pairs (u,v) with u in T, v in H and u adjacent to v. Section 782 permits only one such pair for each v, giving at most 22. This excludes exactly five vertices of degree six under §762.

### 785   Saturation and excess five

Return to §778. At s + t = 46 equality holds at every vertex in d + max(1,i) ≤ 9. If E = s + 2t + p − 68 is five then §763 excludes a vertex of degree five. All labels have size at most three, the triples are exactly the sixes and each triple accounts for one unit of E. Section 784 applies.

The profiles removed at 130 under the copy test of §758 are

| Blanks | Private | Incidences |
| 3 | 24 | 43 |
| 4 | 23 | 42 |
| 5 | 22 | 41 |

Thus 70 of the 73 profiles of §781 remain. The case (4,24,42) has excess six and is outside this argument.

---
# Four more branches at 25/68

## A separate stream for each minimum

### 786   Numberings and ties

Use the root score of §764. Choose one q/c at a time and restore just the stages needed for its inputs. Require equality to the minimum score, allowing ties with any other branch. Use the numbering and exact comparisons of §756 within each branch. At score 74, 4,441 identical tables occur on both 18/31 and 19/37. Removing this overlap leaves 413,889 different tables across the four streams.

| Order | Inputs | Lists at minimum | Tables |
| 18/30 | 1 | 14,802 of 14,802 | 1,244 |
| 18/31 | 15 | 459,216 of 459,240 | 202,395 |
| 19/37 | 11 | 333,306 of 333,306 | 213,430 |
| 20/44 | 15 | 1,963 of 523,952 | 1,261 |

### 787   Testing the eight rows

Apply §755 with 68 in place of 67. A total of 54 row entries now gives 130 edges. Count enlarged lists after the pair and length tests. Then count actual lists after allowing deletions and testing all subsets.

| Order | Enlarged | Actual at 130, 131, 132 | Total |
| 18/30 | 55 | 10, 30, 27 | 67 |
| 18/31 | 46 | 5, 28, 27 | 60 |
| 19/37 | 858 | 0, 0, 0 | 0 |
| 20/44 | 0 | 0, 0, 0 | 0 |

For each table producing actual rows, repeat §757 with all independent subsets. No signature on a maximal row is empty on these tables. The two searches agree on the exact sets of actual lists.

---
# Keeping the root

## A reverse search and its exceptions

### 788   Identifying a cut as well as a graph

From the thirteen possible additions to the reference graph take all matchings of sizes one, two and three. The counts are 13, 66 and 166. Take every degree-eight cut leaving 68 edges. At 130 edges the 120 cuts of §765 have minimum branches 18/30, 18/31 and 18/32 with counts 60, 30 and 30. Only the first two are in §786.

To compare two rooted graphs add a pendant vertex at the root of each and renumber by refinement and individualization as in §756. The pendant vertex is unique. Check the root image and all 258 directed edges of the reference on every match.

The lists at 130 and 131 in §787 match in both directions, up to isomorphism preserving the root. At 132 the two 18-vertex branches give 24 and 26 matches, exhausting the reverse search there.

### 789   Why the upper limit matters

Three lists on table 300 of 18/30 and one on table 17726 of 18/31 remain at 132, with indices starting at zero. They give two graphs after forgetting the root. For each edge the common nonneighbors of its ends contain an independent seven. Deleting the edge therefore permits an independent nine. These graphs cannot contain the reference as a spanning subgraph.

In each, eight vertices have degree seven and the rest degree eight. The sevens must be the doubles in §714. The sevens induce maximum degree two. Thus even before §735 the profile of §714 fails. A six has f at most four, while §§728–730 require at least 5 · 12 − 2 − 53 = 5, allowing at most two linked sixes.

---
# The two copy tests at 68 edges

## A conditional reduction independent of the marks

### 790   Counting low scores

The test Copy68At asks for a spanning copy at 130 edges when a cut at 68 has a minimum in a specified list. Use the two nonempty branches of §765 together with §786 for the first list. The second list is

> 18/32, 18/33, 18/34, 19/38, 19/39, 19/40.

Outside the first list the minimum score is at least 76. Call a score low if it is at most 80. All scores are even. Their sum is 136 · 15 = 2040, ten below 25 · 82. With lower bound b each low vertex pays at most 82 − b of this deficit. At b = 76, 78 and 80 there must be at least two, three and five low vertices, respectively.

### 791   What remains

Under §758 the theorem bound_from_sparse96 retains 70 marked profiles at 130. The alternative bound_from_windows96 replaces this marked test by the two unmarked tests of §790, using §762. The first has external evidence. The second is open. At 131 there are still 22 profiles in source and seventeen after external exclusions.

All four original tests, the copy hypotheses and general Erdős #151 remain open in Lean. Tranche 96 is partial. Lean is UNVERIFIED.

---
# Partitions of the row search

## Two large inputs of the earlier edge bounds

### 792   Charging the shortest row first

Return to the cap-seven exclusions of §154. The 19/38 input family also occurs in §790. Here the budget is smaller by four. We must rule out the following restorations with an upper bound t on the sum of the row sizes.

| Order | Input | Rows | Budget t |
| 25 | 19/38 | 5 | 21 |
| 25 | 20/45 | 4 | 15 |
| 27 | 20/45 | 6 | 31 |
| 28 | 20/45 | 7 | 40 |

For each independent six in the input, at most one row can miss it. Give a row one bit for each six it misses. A later row must have disjoint bits, and the rows must be nondecreasing by charge and then mask. If d rows remain, the first charge cannot exceed the remaining budget divided by d. At the end an independent set of size j may miss at most 7 − j rows.

### 793   Dividing only the first choice

There are 417 tables at 19/38 and 479 at 20/45. For each decision partition the numerical masks of the first row into consecutive intervals, including the lower endpoint and excluding the upper one. The last interval has no upper bound. Filter the full pool for compatibility with the first row. Restricting this pool to the first interval could incorrectly exclude a second row.

For scheduling, charge one comparison for every entry of the current pool at each permitted choice. This counts even the last filter. The partition also accounts for the number of lists reaching the final test. The proof joins adjacent intervals and checks both extremes. Its validity is independent of the work estimates. This gives 6,175 intervals at 19/38 and 2,728 at 20/45 with the savings of §§794–795.

---
# Dropping one enlarged row

## A shorter test and eight exceptional masks

### 794   Moving from six to seven

In the enlarged search take maximal independent rows and give them charge zero. Some maximal rows have only five entries. Each independent set misses at most as many rows after the first row is dropped as it did before. The remaining rows are still ordered, and removing the first compatibility restriction only enlarges the pool.

Thus failure for six enlarged rows excludes seven at every budget. On 475 of the 479 tables at 20/45 the six-row enlarged search fails. On the other four, numbered 99, 212, 220 and 221 from zero, use the six-row test at budget 31 and a separate enlarged test for seven.

### 795   A row meeting all the sixes

On eight of the 475 tables a maximal row R meets every independent six. Its empty signature admits repetitions in the pair test. If R is chosen, remove one occurrence. Each independent five disjoint from R may now miss at most one of the remaining five rows. The same holds for every independent six.

Give each maximal row a bit for each set it misses in this combined test. On these eight tables all the new signatures are nonzero and no five are pairwise disjoint. Include R itself among the possible remaining rows when checking this. R can therefore be omitted from the six-row search.

The tables are 272, 274, 290, 315, 323, 328, 330 and 447. Their excluded masks in order are 63, 63, 783, 2079, 1055, 2079, 1055 and 63. Neither this omission nor the implication of §794 applies to the four full searches at budget 31.

---
# The two branches at score 76

## Counting distinct tables before testing the spokes

### 796   A shared set of minima

Use the full equality search of §786, now at 18/32 and 19/38. The respective row totals are 68 − 32 − 6 = 30 and 68 − 38 − 5 = 25. The first number in the third column counts lists whose deleted root attains the minimum.

| Order | Inputs | Lists at minimum | Tables |
| 18/32 | 382 | 5,642,541 of 6,012,541 | 2,739,662 |
| 19/38 | 417 | 4,824,662 of 5,051,705 | 3,172,796 |

On 1,479,556 and 1,850,108 tables respectively the minimum occurs at just one vertex. To count the intersection, keep a table if at least two different degrees attain its minimum. Only degrees five and six are possible here, by §764. The two resulting sequences agree entry by entry, with 982,158 terms each.

The union therefore contains 4,930,300 distinct numbered tables. The other six branches tested in §§765–787 have minimum scores different from 76.

### 797   Recovering the order from ranges

Order the inputs numerically by their adjacency masks. Repeat the outer stage separately for the first 128 and for the rest. Merge the two sorted outputs, coalescing identical tables. Earlier stages are complete in both runs.

| Order | First 128 | Remaining inputs | In both |
| 18/32 | 1,716,595 | 1,217,029 | 193,962 |
| 19/38 | 1,814,569 | 1,623,778 | 265,551 |

The numbers count distinct output tables in each part. The list counts add before coalescing. Each merged stream agrees with §796 byte for byte, including the order used for the indices of the eight-row search.

---
# Restoring the eight rows at score 76

## Independent checks on the positive tables

### 798   From enlarged rows to actual lists

Apply §755 to both full streams. At 68 edges there are 54 entries to place for order 34 and size 130. As in §787 keep the two larger sizes as well. In the table, the second column counts input tables admitting enlarged lists. The third counts the lists themselves, before applying the subset conditions.

| Order | Tables | Enlarged lists | Actual |
| 18/32 | 3,277 | 240,052 | 25 |
| 19/38 | 14,562 | 6,352,317 | 0 |

All actual lists come from five tables at 18/32. Table 745401 gives seventeen, and 946043, 1264569, 1396575 and 2205018 each give two, numbering from zero. Direct enumeration of the independent subsets on each of these tables gives exactly the same lists.

### 799   Reverse comparison

The 25 lists have sizes 130, 131 and 132 in counts five, twelve and eight. In each case the comparison in §788 matches the set of rooted classes in both directions. Every match preserves all 258 directed edges of the reference. The five 130-edge lists give four classes after forgetting the root.

Thus the unmarked test at 130 has external evidence on eight of the twelve branches. Of the 120 rooted controls at this size, the thirty in 18/32 account for the last five rooted classes. The ties at 76 do not produce an actual list on either side.

---
# The last four minimum branches

## A degree bound and a rule for ties

### 800   Keeping the surplus

Take a 25-vertex cut with 68 edges and cap seven. Suppose none of its minimum roots belongs to the eight tested branches. The remaining possibilities in §790 are 18/33 and 19/39 at score 78, and 18/34 and 19/40 at score 80.

Write d for the degree of a vertex and s for the sum of the degrees of its neighbors, both inside the cut. Its adjusted score is z = 2(68 − s) + 2d² − 10d. Since z is at least 78 we have

> s + 5d ≤ 29 + d².

Write a,b for the numbers of vertices scoring 78 and 80. Let E be the sum of z − 82 over vertices scoring above 82. Summing the deficits below 82 and using §790 gives the equality

> 4a + 2b = 10 + E.

In particular a + b ≥ 3, with b ≥ 5 if a = 0. The surplus raises these bounds whenever the right side passes the next multiple of four or two, respectively.

### 801   Choosing one branch

Section 764 applies to every minimum root. If one belongs to a tested branch use that test, even if there are ties. Otherwise all minimum roots have degree five or six. Take one of largest degree. The 18-vertex branches can then have ties with degree five. For a 19-vertex branch every minimum must have degree five.

Equivalently, add one bit of value 2 raised to d for each distinct minimizing degree d. At 18/33 or 18/34 retain masks 64 and 96, and at 19/39 or 19/40 retain only 32. The choice uses the table itself, independently of which inputs have been processed.

---
# The reference at high scores

## A converse test at 130 edges

### 802   Excluding a reference extension

Suppose a triangle-free graph of order 34 with 130 edges and cap eight contains a spanning copy of the 129-edge reference. The extra edge must join two nonadjacent sevens with no common neighbor. This gives the thirteen choices of §788. A degree-eight deletion leaving 68 has neighbor degree sum 62.

For each choice and each such deletion, form the 25 remaining vertices S. Compute d at each v in S by counting its neighbors in S. Sum these degrees over the neighbors of v in S to obtain s. In every case some vertex satisfies

> 29 + d² < s + 5d.

This contradicts §800. One can use the table of reference variants directly. Check the implication at each possible deleted vertex by first testing degree eight and degree sum 62. Both counts and the inequality are preserved by the spanning bijection. Consequently a copy conclusion for the four remaining branches is equivalent to their complete exclusion.

### 803   The role of the root

It suffices to find one vertex violating the inequality in §800. One need not identify every minimum for this test. The reverse enumeration in §788 gives an independent check. The 120 one-edge controls have scores 72, 74 and 76 in counts 60, 30 and 30, respectively. None is a high cut.

This direction does not prove that every 130-edge graph contains the reference. It shows why any successful restoration in a remaining branch would require a separate argument.

---
# A bounded search above score 76

## Four samples and the remaining assumptions

### 804   The first 128 inputs

Run §797 on the first 128 inputs from each of the four branches. Apply §801 to each numbered table, then run §755 on the tables retained in that branch. The Inputs column gives the full family size. The Tables column counts only the sample before applying the rule for ties.

| Order | Inputs | Tables | Retained |
| 18/33 | 8,652 | 112,674 | 112,651 |
| 18/34 | 160,573 | 18,537 | 18,347 |
| 19/39 | 10,447 | 1,009,472 | 202,503 |
| 19/40 | 172,534 | 92 | 0 |

The first three retained streams give 8,454, 40 and 61,449 enlarged lists respectively. No actual list survives. At 19/40 one table has an earlier minimum branch and 91 have a minimum at 18/34. Such an assignment can refer to an input outside the other sample. All four branches remain open.

### 805   The conditional bound

Under §758 one can replace the marked 130-edge test by the copy test on the eight branches through §799 and the exclusion of the four branches in §801 subject to §800. They cover every minimum by §764. The eight have external evidence. The alternative marked list has 70 profiles. At 131 there are seventeen after external exclusions.

Sections 828–831 give alternative proofs of both complete families. All four original hypotheses, the copy tests and general Erdős #151 remain open in Lean.

---
# Pricing missed independent sets

## A short certificate for a row budget

### 806   Two bounds on the same price

Return to a cut at cap seven. Its d independent rows have at most t entries altogether. For an independent set A in the cut let m(A) count the rows disjoint from A. Counting the corresponding neighbors of the root together with A gives m(A) ≤ 7 − |A|. This counts the rows with multiplicity.

Choose nonnegative integers C and w(A). For each independent row R set

> p(R) = C |R| + ∑ w(A) over A disjoint from R.

If every row costs at least B, summing first on the rows and then on the sets A gives

> dB ≤ Ct + W,     W = ∑ (7 − |A|) w(A).

Thus a strict reverse inequality excludes every list. This test includes the empty row and all nonmaximal independent rows. It uses the actual row lengths.

### 807   Two orders at once

For the cut of order 20 with 45 edges, orders 27 and 28 give (d,t) = (6,31) and (7,40). A single price works for both whenever B ≥ 9C and W < 23C. Indeed 6 · 9 − 31 and 7 · 9 − 40 both equal 23.

A five has twice the allowance of a six. This distinction matters when a row meets every six. A missed five can still raise its price.

---
# Checking the prices

## The two large families of §793

### 808   An integer calculation

For each table, number the independent sixes by increasing mask. Store C, B and the weight vector in that order. Give the positive weights on fives separately with their masks. Check every listed mask and size, then recompute the price minimum over all independent rows. The first column gives the table and d. The next two count prices on sixes alone and prices also using fives.

| Order | Sixes | Mixed | Decisions |
| 19/38 (5) | 386 | 18 | 404 |
| 20/45 (4) | 444 | 35 | 479 |
| 20/45 (6,7) | 468 | 11 | 958 |

The last line uses §807 for every table. Each strict inequality is checked on integers. The external check has 1,362 certificates for 1,841 decisions.

### 809   Thirteen exceptions to the price list

The thirteen remaining table indices at 19/38, starting at zero, are

> 0, 2, 4, 5, 6, 7, 8, 9, 10, 19, 42, 43, 44.

The earlier external row searches cover them. The price list makes no assertion that prices of this form are impossible for those tables. At 20/45 all 1,437 decisions have price certificates. See §§828–831 for the complete price argument.

---
# A different supporting line at order 25

## Replacing the order-25 use of 20/45

### 810   Slope six

Consider a triangle-free graph with cap seven, order 25 and at most 64 edges. At degree d let c count the edges remaining after deleting the closed neighborhood. Some vertex has 2c + 2d² − 6d < 98 since

> (25 − 6) · 128 = 2,432 < 2,450 = 25 · 98.

The cap-six floors leave exactly (d,c) = (4,44), (5,37), (5,38) and (6,30) below this line. The first three occur also in the previous test. In place of 20/45 the last one needs only the single 18/30 table. Its numbering comes from the eight completions of the 14/20 table with three rows and seven entries.

### 811   Six units of separation

For 18/30 the budget is 64 − 30 − 6 = 28. On its 2,041 independent rows take C = 33 and use 114 weighted sixes. The minimum price is 252 and the total allowance is 582. A restoration would give

> 1,512 = 6 · 252 ≤ 33 · 28 + 582 = 1,506.

By the earlier exclusions at 20/44 and 19/37, every score below 98 is now 96 and comes from 19/38. The sum of the scores is 19 times the degree sum. Hence 63 edges give at most 2,394, below 25 · 96. At 64 edges, the shortfall of 18 from 2,450 requires at least nine different roots leaving 19/38. The uses of 20/45 at orders 27 and 28 are separate.

---
# Five tables at 67 edges

## A spanning copy from indispensable entries

### 812   Preserving only the required edges

Use the five tables obtained by cutting the extensions in §758. Enlarge each spoke to a maximal independent row. If an independent test set A has |A| plus the number of missed enlarged rows equal to eight, every enlarged row meeting A must already have met A before enlargement. A singleton intersection therefore forces its unique entry.

Keep only forced entries between spokes and the cut. Number the 34 positions by the root, the 25 vertices of the table and the eight spoke indices. It suffices to give a permutation carrying every directed reference edge to a link between positions in this smaller graph. The same permutation then works with any additional entries in the original rows.

### 813   The nine lists

Order the five canonical mask tables lexicographically, starting at zero. The external search requires that no two enlarged rows miss a common seven. Repetition fails this test on each table. The counts of eight-row lists are 4, 1, 2, 1 and 1. On table two the independent pair of mask 17825792 misses seven rows in one list, giving nine independent vertices.

The four lists on table zero each force 54 entries. Each of the four other surviving lists forces 55. All eight forced graphs admit the permutations of §812. Thus for the copy implication it suffices to prove coverage by the five layouts and the nine pair lists. Neither coverage assertion follows from checking the permutations.

---
# Parity in the 19/40 branch

## Finding more minimizing vertices

### 814   An even neighbor sum

In a graph of odd order the set E of vertices of even degree has odd size. Some vertex v in E has an even sum of neighbor degrees. Otherwise each vertex in E would have an odd number of neighbors of odd degree, hence also an odd number of neighbors in E. The degree sum in E would be odd.

Now take a 25/68 table assigned to 19/40 by §801. Every minimum has degree five and score 80. The even-degree vertex v just found has score divisible by four, since its degree and its neighbor sum are even. As it cannot be a minimum, its score is at least 84. The surplus above 82 in §800 is therefore at least two.

### 815   An independent triple

There are no scores at 78. By §800 there are at least six vertices at 80. Triangle freedom gives an independent triple among them. In particular we can choose a minimum root leaving two nonadjacent minima outside its closed neighborhood.

In fact every minimum root leaves at least two other minima. Its five neighbors have degree sum 28. If four were minima the sum would be at most 4 · 5 + 7 = 27. Thus at most three of the other minima can be neighbors. These degree and score statements refer to the original 25 vertices.

---
# Two deletions among the thirteen tables

## A separate check at minimum degree five

### 816   Finding a shared six

At order 25 and cap seven assume minimum degree at least five and at most 64 edges. By §811 the degree sum is 128, just three above 125. Each vertex therefore sees a five. A five has neighbor sum at most 26 by the floor at order 19 and the exclusion at 19/37. This rules out degree seven and a five seeing two sixes. There are exactly three sixes.

Choose a five x seeing a six. Its cut has 38 edges, so by §§808–809 it is one of thirteen tables.

Each has minimum degree two. Each two y has neighbors A,B of degree sum six in the cut. If y were a six it would share four neighbors with x. Neither A nor B could see a shared neighbor. Each would retain degree at least four, an impossibility.

Thus y is a five. Write U,V for the neighbors of x alone. Both A,B must have degree five and see both U,V. Both retain degree three. This excludes tables 19,42,43,44. If the six at x is U or V, start again with A,B. They share y,U,V. The cut at A is again among the thirteen and B has degree at most two in it, hence two. We may therefore assume x,y share a six.

### 817   Testing the three common rows

Removing both closed neighborhoods leaves 16 vertices with 32 edges. Here the neighborhoods of A,B have union K of size at most four. Those of U,V have union L of size at most four, disjoint from K. Each union meets every independent five, by adjoining A,B,x or U,V,y.

The common neighbors of x,y have independent rows of lengths 3,3,4 on these 16 vertices. For each pair of rows their union together with K must meet every independent four. Otherwise add the pair and A,B. The same holds with L. Over the nine tables the 41 choices of L admit 8,814 unordered pairs of threes, allowing repetition. No independent row of length four passes the two tests with both threes. This external argument uses the degree restriction throughout.

---
# The minimum at 18/33

## Restoring the other 8,524 inputs

### 818   Joining two ordered ranges

Complete the first row of §804 by taking inputs 128 through 8,651, numbering from zero. All earlier stages are the same. Merge the two lists in numerical order and identify only identical adjacency tables.

| Inputs | Lists | Minimum | Tables |
| 128 | 207,409 | 124,730 | 112,674 |
| 8,524 | 24,911,288 | 12,709,641 | 5,193,995 |
| 8,652 | 25,118,697 | 12,834,371 | 5,224,235 |

The last column has 82,434 repetitions across the ranges. The minimum score is 78 on every table. It occurs at a unique vertex on 317,583 tables.

### 819   Counting ties by degree

Record the set of degrees of the minimizing vertices, irrespective of the number at each degree. The first two lines stay in this branch by §801. A seven on either of the last two lines places the table in an earlier branch.

| Degrees | Tables | Assignment |
| 6 | 755,727 | 18/33 |
| 5,6 | 4,466,645 | 18/33 |
| 6,7 | 71 | 17/25 |
| 5,6,7 | 1,792 | 17/25 |

There are 5,222,372 retained tables. Of these, 257,475 have at most eight vertices with score 78 or 80. They give 6,114 enlarged lists on 219 tables and no actual list. The overlap with the 112,651 retained tables in §804 is 4,190. This leaves 4,856,436 further tables for the spoke test.

---
# A bound on every partial row

## Overlaps at the 19/40 minimum

### 820   Charging the intersections

Write d for a vertex degree on 25/68 and s for its neighbor degree sum. For a table assigned to 19/40 by §801, equality at score 80 requires d = 5. Every other degree scores at least 82, so

> s + 5d ≤ 27 + d² + [d = 5].

Restore the five rows on Q of order 19 and size 40. Write q(u) for the degree of u in Q. For a row R let d = 1 + |R|. Its vertex sees the root of degree five. Each member of R contributes its degree in Q, one for the row R itself and one per other row containing it. Thus for any collection T of the other rows,

> 5 + Σ q(u) + |R| + Σ |R ∩ R′| + 5d ≤ 27 + d² + [d = 5].

The first sum runs over u in R and the second over R′ in T. A violation persists as rows are added. Test the empty collection first and all intersections on the complete list. For five nondecreasing lengths at most six summing to 23, the third is at least four and the last two at least five. Their sum determines the last two lengths.

### 821   An adjacent range

On inputs 128 through 639 of the order-19 family, the original search gives 540,971 lists, of which 12,105 have a minimizing root. The 11,223 numbered tables have minimum 80. Exactly five have only fives at the minimum. None of these five admits an enlarged list.

Among the other tables, 11,171 have minima of degrees five and six. Seven more have a four at the minimum and forty have a seven. The restricted search using §820 gives the same five tables in the same order. The first 128 inputs in §804 had none.

---
# Contacts with an independent six

## The seventh vertex in the special cut at 80

### 822   Counting the missed vertices

Return to the 22 outsiders in §255. Fix the six pair vertices P together with a seventh vertex x forming an independent seven. Let D be the other fifteen vertices. Write C for the number of contacts from D to P. Among the d neighbors of x in D, let z count those missing P. Let E be the total excess over one contact, summing only on those that meet P.

We have z ≤ 1 since two such neighbors together with P would be independent. Among the 15 − d nonneighbors of x the cap drops to six, including P. Hence they send at least 2(15 − d) − 6 contacts to P by the bound into a maximum independent set. The d neighbors send d − z + E. Adding gives

> 24 + E ≤ C + d + z.

### 823   Three possibilities at equality

At C = 18 use d ≤ 6. The possibilities for (d,z,E) are

> (5,1,0),     (6,0,0),     (6,1,E) with E ≤ 1.

In particular, if x is the only outsider off P missing all six, it has degree six and all its neighbors have a single contact each. In every case at most one neighbor has two and none has more. This adds a restriction to the finite test, leaving the cuts below 80 and the larger contact counts unchanged.

---
# Coverage of the unmarked tests

## The remaining work at 130 edges

### 824   Testing the rest of the 18/33 stream

The split in §819 concerns distinct numbered tables. A separate replay recovers every minimum, checks the degree of every tied root and compares the retained subsequences in order. The 4,190 tables common to the first two subsequences have no enlarged list.

Test the remaining 4,856,436 tables in ten consecutive parts, comparing their concatenation with the remaining stream. Over all 5,222,372 assigned tables, 9,068 admit enlarged lists. These give 1,178,858 lists in total. None gives an actual list.

### 825   All roots at 19/40

Continue §821 from input 640 through 172,533, using the restricted test. For pair compatibility include every independent six, even one already discarded as a candidate row. For a set of r spokes require that the complement of the union of their rows have independence number at most 7 − r. Check the scores at all vertices before numbering.

The remaining inputs give 2,029 lists at the required minimum. With both earlier ranges there are 1,756 numbered outputs across 44 ranges and 251 distinct tables after merging. None admits an enlarged eight-row list.

For a reverse check, delete each minimizing root and its neighbors. Keep every numbering giving the chosen order-19 table. The 2,043 roots give 2,034 distinct choices of a table and a sorted row list on 1,591 inputs. They reproduce the outputs of all 44 ranges. A separate search by maximal rows again gives no enlarged list.

Thus ten of the twelve branches at 130 edges have external coverage. The remaining branches are 18/34 and 19/39. As in §820 a single inequality tests every vertex of degree d and neighbor sum s. Given a root of the indicated type, require s + 5d ≤ b + d², with one extra unit allowed at the degrees that may tie. For 18/34 take b = 27 and allow fives and sixes. For 19/39 take b = 28 and allow only fives. Substitution in the score shows that these conditions are also sufficient for the assignment.

---
# Pricing the enlarged rows

## A shorter test on four layouts

### 826   Charging only the missed sevens

In §813 assign a nonnegative integer weight to each independent seven of the table. Let W be the sum of these weights. For a maximal row R let p(R) be the weight of the sevens it misses. Two rows of a pairwise compatible list cannot miss the same seven. Thus the eight prices sum to at most W even before the smaller independent sets are tested.

Write B for the minimum price over all maximal rows. Any row with 7B + p(R) > W is unavailable. In the table below C is the least price among the discarded rows. The last column counts the rows left. Indices start at zero as in §813.

| Index | W | B and C | Left |
| 1 | 99,992 | 12,490 and 12,590 | 8 |
| 2 | 99,995 | 12,489 and 12,594 | 9 |
| 3 | 1,000,003 | 124,987 and 125,236 | 8 |
| 4 | 999,996 | 124,985 and 125,241 | 8 |

### 827   Returning to the pair test

The four gaps 7B + C − W are 28, 22, 142 and 140. On tables one, three and four the eight remaining rows form the unique list. On table two the nine remaining rows give two lists, including the one rejected in §813. These prices give an independent check on the positive side of the search. For layout zero use §834.

---
# Checking all row prices together

## Integer arithmetic for the certificates of §808

### 828   One digit for each possible row

Set F = 2³² and L = 2F. List all independent rows R of the table in increasing order of mask, including the empty row. Write U, X and Y for the integers whose successive base L digits are respectively 1, the mask of R and |R|. The first row uses the least significant digit.

For a test of mask a, form the bitwise intersection of aU and X. Subtract that integer from FU. Every intersection is less than F, so the subtraction needs no borrow from another digit. The bit of value F in a digit stays set just when R misses a. Intersect with FU and divide by F. The resulting integer D(a) has digits zero or one.

### 829   A simultaneous lower bound

After checking the masks and sizes against the list of independent rows, form

> CY + ∑ w(A) D(a) + (F − B) U.

Here a is the mask of A. Check 0 ≤ B ≤ F, all lengths at most seven and 7C + ∑ w(A) < F. The digits are p(R) + F − B and are less than L. Hence intersecting with FU must give FU exactly when every row costs at least B. The same argument works on any sublist.

This checks the lower bounds using only natural numbers. The 404 prices at 19/38 use 865,349 rows in total. The two groups of 479 prices at 20/45 each use 1,157,408 rows. The last group gives two decisions per table by §807.

---
# Changing the prices

## The thirteen tables of §809

### 830   Excluding one row at a time

A list on a 19/38 table must use five rows with at most 21 entries. Start with all independent rows. Choose C and the weights as in §806. Take the minimum B over the current rows and put

> T = max(B, 21C + W + 1 − 4B).

Discard every row of price at least T. Indeed its four companions, counted with multiplicity, cost at least 4B. This would exceed the total budget 21C + W. The argument still applies when a companion repeats the discarded row.

Choose new prices on the smaller pool and repeat. The test sets A may include rows already removed. Only the possible choices of a row in the list have changed. If a list existed, consider the first round to remove any occurrence from it.

### 831   Checking that no row remains

Each record in reprice98.json gives a scale and the positive weights for one round. Compute the discarded blocks in order. Sort their concatenation by mask and compare it with the original list, sizes included. For each block check the bound T on the block and B on the union of all later blocks, using §829 twice. This also allows the rounds to be checked in groups while retaining all later rows.

In the index order of §809 the round counts are

> 27, 60, 110, 109, 100, 68, 81, 135, 205, 215, 166, 83, 144.

The 1,503 rounds account for all 28,792 starting rows. Together with §808 this covers all 417 decisions at 19/38 and 1,437 at 20/45 without the first-row interval searches.

---
# The three vertices of degree six

## A smaller test under a minimum degree assumption

### 832   Counting the roots at equality

Consider the putative graph on 25 vertices at cap seven with 64 edges and minimum degree five. Let H consist of its three vertices of degree six. Each of the 22 fives sees at most one member of H. If H were independent, the six neighbors of any member, together with the other two members, would give an independent eight. Thus H has e = 1 or 2 edges.

Each five adjacent to H has neighbor sum 26, so deleting its closed neighborhood leaves 19/38. The other fives have sum 25. There are 18 − 2e roots of the first kind. An endpoint of degree one in H leaves 18/33. The third vertex, isolated or of degree two in H, leaves 18/34 or 18/32 respectively.

### 833   Twelve cuts of maximum degree five

If a vertex y retains degree six in such a 19/38 cut, it belongs to H and has distance greater than two from the root. The unique neighbor a of the root in H is distinct from y and misses it. For a fixed ordered pair (y,a) at most one root works. Two such roots would be independent as neighbors of a and could be added to the six neighbors of y.

There are 6 − 2e ordered nonedges. At least twelve cuts therefore have maximum degree at most five. Of the 417 numbered tables, 310 meet that degree restriction. The single prices cover 303 of them. The common-neighbor restriction at the first vertex excludes indices 19 and 43, leaving only 0, 4, 5, 7 and 10 for §830. The full proof of the floor uses all tables and needs no minimum degree assumption.

---
# Six witnesses for seven partners

## The five positive layouts of §813

### 834   Removing a maximal row

The signature of a maximal row is the set of independent sevens it misses. Identify each seven by its position in a fixed list. The signature can be computed by intersecting the sets of positions missed by the individual vertices of the row.

In a compatible list of eight, the signatures are pairwise disjoint. To discard a row R, give at most six positions such that every remaining signature meets their union with the signature of R. Include R itself in this check. If R occurred in a list, each of its seven partners would have to use a different one of the six positions. This argument includes a possible repetition of R.

### 835   The complete pair lists

Remove the rows one after another. For each layout compare all removed and retained rows together against the full enumeration. Here the middle columns count maximal rows before and after removal.

| Layout | Start | Left | Lists |
| 0 | 676 | 10 | 4 |
| 1 | 628 | 8 | 1 |
| 2 | 625 | 9 | 2 |
| 3 | 621 | 8 | 1 |
| 4 | 616 | 8 | 1 |

The last column comes from the pair test on the retained rows. The independent pair of §813 rules out one list on layout two. In each of the eight remaining lists the forced entries give a spanning copy by the order specified there. This settles all five positive layouts independently of the prices in §826.

---
# A test outside the five layouts

## Combining the three budgets on a 25/67 cut

### 836   The cost of a short row

A root of degree eight deletes itself and eight independent neighbors. If the cut has 67 edges and the original graph has at least 129, the eight rows have at least 129 − 67 − 8 = 54 entries. Enlarge them to maximal independent rows of the cut. This can only decrease the number of rows missed by each independent set. Each enlarged row has size at most seven.

Charge a row of size s the deficit 7 − s. The total deficit is at most two. Thus at least six rows are sevens. Search in order of increasing deficit, allowing equal rows. Use the disjoint signatures of §834 first. On each surviving list test whether every independent set A misses at most 8 − |A| rows.

If no enlarged list passes, no original list at 54, 55 or 56 entries can pass. This argument also works for a cut at 68 edges in a graph with at least 130 edges. Passing the enlarged test alone does not exhibit an actual list.

### 837   The first branch

On the first 128 numbered tables of the 25/67 search, run the removal test without protecting any row. The certificates use 353,794 witness positions, counted with repetition, and remove 81,567 rows. They exhaust 125 tables. At index 31, for example, all 589 rows are removed using 2,432 positions among 572 sevens.

Indices 28, 86 and 87 give layouts zero, two and one. They retain 10, 9 and 8 rows and give 4, 2 and 1 enlarged lists. Of these lists, 4, 1 and 1 pass all the miss bounds. These counts concern a sample of the full external search. An unconditional copy proof still needs coverage by the numbered tables, the outside exclusions and the 129-edge floor.

---
# Reserving the last spoke

## An exact priority test at 18/34 and 19/39

### 838   Before the last row is chosen

For the two branches of §825 take (D,b) equal to (6,27) and (5,28), respectively. Among the D neighbors of the designated root choose one, w, of largest degree k. Their degree sum is 34 or 29, so 6 ≤ k ≤ 7. Remove w. Write a and s for degree and neighbor degree sum on the remaining 24 vertices. Put

> B(a) = b + a² − 5a + [5 ≤ a ≤ D],     h = B(a) − s.

The neighbor set R of w contains the root and is independent. At w the exact test is k + ∑ a(y) ≤ B(k), summing on R. A member of R needs s + k ≤ B(a + 1), since none of its other neighbors changes degree. A nonmember needs at most h neighbors in R.

Thus every negative h forces membership in R. The member inequality then forces a = 6 and −h ≤ 13 − D − k. In particular there is no negative h on 18/34 when k = 7. At every vertex the number of neighbors in R is bounded by max(h,0).

### 839   Recovering a row

When known members use this last allowance, forbid all other neighbors. Every independent seven on the remaining vertices must meet R, so force its last available point. Iterate these two rules.

Hold back one largest spoke on each of the first 1,024 tables in the two filtered samples of §804. The rules determine the entire row on 795 and 214 tables respectively. Of 489,736 and 574,661 independent replacements of the same length, 7,154 and 5,107 pass the pair test. On all of these the local priority test agrees with rebuilding the graph. After the contact tests and all sevens, 1,211 and 1,993 replacements remain. Neither branch is exhausted by this sample.

---
# Counting failed deletion bounds

## The linked sixes at 132 edges

### 840   Four arbitrary marks

Consider a triangle-free graph on 27 vertices at cap seven with 84 + p edges. Mark four vertices. On the 23 others assume that five have exactly two marked neighbors and at most two have none. Call these doubles and blanks. Suppose the doubles have degree sum at most 26 − p.

Write d for degree, t for the number of marked neighbors, L = 7 − d and e for the number of edges left after closed neighborhood deletion. Take the following targets for e, using zero elsewhere.

| Degree | Marked neighbors | Target |
| 5 | 2 | 53 |
| 6 | any | 46 |
| 7 | 0 | 39 |
| 7 | positive except 2 | 40 |

Write z for the positive part of target minus e. The sum of z on the 23 vertices is at least 8 − 7p. Indeed the sum A of losses at the neighbors is e + 7d − 84 − p. Checking degrees zero through seven gives

> (d − t)L + 4L[t = 2] + 5 ≤ A + p + 6L + 3[t = 2] + [t = 0] + z.

Use e ≥ 59, 51, 37 at d = 4, 5, 7. Sum in reverse. Each unmarked vertex contributes (d − t)L to the sum of A. Each mark contributes at most 6L. Total loss is 21 − 2p and the doubles lose at least 9 + p. Cancelling gives the assertion.

### 841   Locating the failures

The enlarged-row exclusions on all four 21/51 and eleven 19/37 tables apply at any budget. Thus only 21/52 with t = 2, 20/45, 19/38 with t different from two and 19/39 with t different from zero and two can contribute. Each contributes one, with one more on 19/38 if t is positive. At least four roots are needed for p = 0 and one for p = 1. The placement checks of §733 remain separate.

---
# Returning to the transversal

## The role of the two block proofs

### 842   The active inputs

The 19/38 exclusion of §§829–831 gives the 65-edge floor at order 25 together with the single 18/30 table of §§810–811. The shared prices at 20/45 give the floors of 83 and 93 edges at orders 27 and 28. Retain the earlier inputs at orders 23, 26 and 29. These six facts give the independent ten at order 43 and the 125-edge bound at order 34.

For the formal replay, replace the two interval modules of §793 by the four block proofs with exactly the same statements. The separate degree-four proof at 20/45 is included even though the argument at order 25 now uses 18/30. The six-input theorem, all later graph arguments and the 60-vertex witness use their original sources.

### 843   Scope of the conclusion

Section 179 uses the witness to force order at least 61 when H(n) ≥ 13. The active argument then gives a free set of at least thirteen in every K₄-free host. Its complement meets every nonsingleton maximal clique. Section 212 extends the same bound to hosts satisfying the stated condition at each four-clique.

The Lean replay checks the K₄-free conclusion and the two-vertex extension. It uses the price proofs in place of the two interval modules. The audit allows only propositional extensionality, classical choice and soundness of quotients.

These arguments need none of the four tests in §169. Those tests and the full copy hypotheses remain open in Lean. The searches in §839 concern the separate 130-edge test. General Erdős #151 remains open.

---
# A copy without a lower edge bound

## Enlarging every row on a 25/67 cut

### 844   All maximal rows

Let a triangle-free graph of order 34 and independence number at most eight have a vertex of degree eight leaving 67 edges after deletion of its closed neighborhood. The remaining graph C has order 25 and independence number at most seven. Each of the eight neighbors supplies an independent row on C. Enlarge each row separately to a maximal independent set. For any j of the eight positions we must have

> The vertices missed by all j rows contain no independent set of size 9 − j.

Indeed, such a set together with the j neighbors would be independent in the original graph. Enlargement only decreases the missed set. This argument uses neither the 129-edge floor nor a lower bound on row length.

Join two rows when no independent seven misses both. A row may repeat only if it meets every seven. Choose these rows first in a fixed order, allowing multiplicities. Once a row R has been used twice, discard each possible later row S for which the complement of R ∪ S contains an independent six. This also tests a third copy of R.

### 845   Covering part of the candidate set

After fixing the multiplicities, all remaining rows are distinct. Given r chosen positions, cover part of the candidate set by at most 7 − r classes, each containing no joined pair. A completion needs 8 − r rows, hence uses an uncovered row. Branch on its first uncovered row in a fixed order. Retain all joined candidates except the earlier uncovered choices. In particular the covered rows remain available.

At eight positions test every nonempty subset of positions by §844. The pair test and the check on triples containing a repetition can only discard failures. The procedure therefore finds all passing multisets, including any with very short rows.

---
# The five layouts in the full stream

## Checking the forward and reverse counts

### 846   Passing lists

The three stages of §756 again give 1,588, 172,534 and 613,285 numbered tables. On the last family there are 370,518,502 maximal rows, counted separately on each table. On 2,634 tables some row meets every independent seven. The search reaches eight positions on 2,625 tables and checks 19,213,570 lists after the early tests of §§844–845.

| Index | Layout | Maximal rows | Pass |
| 32502 | 0 | 676 | 4 |
| 101906 | 3 | 621 | 1 |
| 144119 | 4 | 616 | 1 |
| 177475 | 2 | 625 | 1 |
| 179356 | 1 | 628 | 1 |

A separate enumeration of all independent subsets on these five tables finds nine pairwise compatible lists. The ninth fails the miss bound on an independent pair in layout two. For each passing list use every independent set tight in §844 to force entries as in §706. The forced rows have 54 entries in layout zero and 55 in the others. In each case a permutation maps all 129 reference edges into the cut, the eight root edges and the forced entries. Thus the external check gives the spanning copy for every cut of the stated kind. It accounts for all 613,280 other tables by exclusion.

### 847   Recovering the input lists

Delete each minimum root from each numbered table and identify its smaller cut. Take every map from this cut to its selected numbering. Sort the projected neighbor rows and count each pair of input and sorted list once per table. This recovers 1,781,901 lists, with agreement separately on all ten branches. Of the 613,285 tables, 343,715 have several minimum roots. Reverse counting checks consistency of the outputs. Coverage still rests on the forward search.

---
# Testing the score before renumbering

## A local test at every restored vertex

### 848   Degrees and overlaps

In a restoration use one position for the root, one for each old vertex and one for each occurrence of a row. The root is adjacent exactly to the row positions. Each row is joined to its entries, and the old adjacencies are unchanged. Thus the degree d and the sum s of neighbor degrees at every vertex are available before choosing any numbering.

For a graph with e edges, deletion at this vertex leaves e − s edges by triangle freedom. With coefficient a and a proposed minimum of degree D leaving c edges, the comparison at this vertex is

> 2c + 2D² + ad + 2s ≤ 2e + 2d² + aD.

Use the comparison at the three stages of §756. For §801 on 18/34 and 19/39 one also has to restrict ties. Here D is six and five, respectively, and the exact test becomes

> s − 5d ≤ 8 − D + (d − 5)² + [5 ≤ d ≤ D].

For a row R the left side is D − 5 plus the sum of q(u) − 4 on R, plus the sizes of intersections with all other rows. Here q is degree in the old graph. Charge each intersection to both rows as soon as it is known. A violation cannot be repaired by adding more rows.

### 849   The inner miss test

Try D rows in order of length, breaking ties by mask and allowing repetitions. The lengths are at most six and sum to 28 or 24 respectively. Reject a pair missing a common independent six. Use every independent six for this test, including ones that cannot be chosen as rows. For each larger subset of j chosen positions, require independence number at most 7 − j on the vertices they all miss. At completion check §848 at every vertex. Renumber the survivors and merge only identical tables.

---
# The minimum at 19/39

## The whole branch at score 78 with only fives minimizing

### 850   Forward and reverse

Use all 10,447 inputs. On the first 128 the rule of §849 gives exactly the 202,503 tables selected in §804 by the earlier restoration followed by the tie test.

| Order | Inputs | After row tests | Assigned lists |
| 19 | 10,447 | 18,462,725 | 2,445,667 |

The twelve consecutive ranges give 2,054,532 tables before merging across ranges. Their union has 1,097,404 distinct tables. Every minimum has degree five. There are 404,831 tables with a unique minimum. Deleting all 2,306,832 minimizing roots and taking every numbering as in §847 reproduces the 2,445,667 assigned lists on 9,828 inputs.

### 851   Two exclusions

At 130 edges there are 54 actual entries on the eight rows of the 25/68 cut. Use the pair unions of §704 and the deficit bound of §836. On the old sample, 1,306 tables reach the test with 61,449 enlarged lists. On the other 894,901 tables, 969 reach it with 395,480 lists. No deletion of optional entries gives a passing list with 54, 55 or 56 entries.

Now drop both restrictions and repeat §§844–845. There are 593,011,457 maximal rows. On 3,638 tables a row meets every seven. The search checks 132,275,837 lists on 3,573 tables after the early tests. None passes. This excludes every assigned 19/39 table externally even without specifying the ambient edge count. With §§798–805 and §§818–825, eleven of the twelve branches at 130 are accounted for.

---
# Subfamilies at 18/34

## Requiring a degree pattern in the smaller cut

### 852   Low and high degrees

The 160,573 inputs have minimum degree at least one and maximum degree at most six. First take the initial 2,048 inputs in the restoration order. Next take every input with a vertex of degree one. Finally take every input with at least three vertices of degree two or at least two vertices of degree six. The latter conditions hold on 1,511 and 1,025 inputs, with overlap 38.

| Order | Inputs | Assigned lists | Tables |
| 18 | 2,048 | 39,514 | 36,008 |
| 18 | 62 | 35,189 | 22,996 |
| 18 | 2,498 | 142,478 | 90,516 |
| Union | 4,573 | 198,066 | 116,804 |

The first two groups share 23 inputs and 18,192 tables. The last group shares twelve inputs and 14,524 tables with their union. Overlap between tables can arise from different inputs as well as from the same input.

### 853   Testing all the ties

The 40,812 tables in the first union give 45,006 lists after the early tests of §§844–845. The last group gives 8,832. None passes. Of the 116,804 tables, nine have only sixes minimizing. The rest have both fives and sixes. Reverse deletion recovers 612,910 minimizing sixes and 645,969 minimizing fives. Restricting the recovered six-root lists to the 4,573 inputs gives back the 198,066 lists in §852.

Every remaining input has minimum degree at least two, at most two vertices of degree two and at most one of degree six. There are 156,000 such inputs outside the initial segment. Testing one root on a given input does not dispose of other restorations on that input.

---
# Two roots of degree eight

## Matching the exclusive neighbors

### 854   The common cut

Let r and x be nonadjacent vertices of degree eight. Put A and B equal to their respective neighborhoods after removing their common neighbors. The vertices left by the two closed neighborhood deletions are independent of deletion order. The two first cuts have the same order, so the degrees at the second deletion are equal as well. The adjusted scores at the second deletion therefore agree.

For every subset U of B, its neighbors in the neighborhood of r lie in A by triangle freedom. Replacing these neighbors by U in the independent neighborhood of r shows that at least |U| vertices must be replaced. Hall’s theorem gives a perfect matching between A and B.

### 855   Scope of the checks

The external tests in §§844–853 do not supply formal certificates of the numbered families or of their row searches. Sections 856–859 complete the external test on 18/34 and apply it to graphs on 34 vertices. The order-free theorem of §843 uses none of these new checks.

---
# The whole branch at 18/34

## Keeping every tie with a five

### 856   The remaining inputs

Remove the 4,573 inputs of §852 from the ordered family, preserving the order of the rest. In 78 consecutive groups of 2,000 use the six-row test of §§848–849. The spoke tests leave 10,778,275 lists. The test at every vertex retains 1,220,776. Together with the 198,066 assigned lists of §852 this gives 1,418,842.

There are 1,124,752 distinct tables counted within groups and then summed. Merge these with the 116,804 tables of §852. Removing 961,907 duplicate occurrences leaves 279,649 tables. Every minimum has score 80. Exactly 47 tables have only sixes at the minimum. All other tables have fives as well as sixes there.

Delete all 1,334,053 minimizing sixes in turn. Recovering the sorted lists as in §847 gives 1,418,842 lists on 60,537 inputs. The counts agree on each of the 78 groups separately. The other 1,571,736 minimizing roots give 19/40 cuts. These are ties in the present branch. They were correctly omitted by the assignment to 19/40 in §801.

### 857   The last row test

Apply the union and deficit bounds of §851. Both the ordered search and the search by independent color classes give 124 enlarged lists on fifteen tables. Enumerate the lists on those tables again by decreasing row size. In each case three rows miss the same independent six. The corresponding three neighbors and these six vertices remain independent after any deletion of optional entries.

Without the union or size bounds there are 146,771,620 maximal rows. On 64 tables some row meets every independent seven. The early tests leave 70,408 lists on 55 tables. None passes. Thus the twelfth branch is excluded externally even without specifying the ambient edge count.

---
# Four graphs at 130 edges

## The consequence for the unmarked census

### 858   From a cut to the whole graph

Consider a triangle-free graph G of order 34 with independence number at most eight and 130 edges. Suppose it contains no spanning copy of the reference. By §§657, 707, 759 and 846 every closed neighborhood deletion at degree eight leaves at least 68 edges. The count in §762 uses only the degree and cut bounds and gives at least six such deletions leaving exactly 68.

Take any one. On the remaining 25 vertices choose a minimum as in §§764 and 801. The eight earlier branches force a spanning copy by §§787–788 and 798–799. The other four admit no restoration at 130 edges by §§824–825, 851 and 857. Both conclusions contradict the assumption. This proves the spanning-copy assertion by external enumeration.

### 859   Separating the models

The reference has 129 edges, with fourteen vertices of degree seven and twenty of degree eight. Both ends of the extra edge must have degree seven in the reference, since each neighborhood in G is independent. They must be nonadjacent and have no common neighbor. These conditions are sufficient as adding an edge cannot increase the independence number. There are thirteen choices.

| Edge | Choices | Cuts at 66, 67, 68, 69, 70 edges |
| 1, 4 | 6 | 0, 4, 9, 8, 1 |
| 1, 7 | 3 | 0, 4, 10, 8, 0 |
| 2, 18 | 3 | 0, 4, 8, 8, 2 |
| 15, 25 | 1 | 2, 0, 12, 8, 0 |

For each choice a permutation identifies its graph with the indicated representative, using the numbering of base34 from zero. Check all ordered pairs. The counts at 68 distinguish the four representatives, since the counts of degree-eight deletions of each size are isomorphism invariants. Counting with the multiplicities in the middle column gives the 120 controls of §788.

---
# Beyond the census

## Critical edges at the next two sizes

### 860   Deleting down to a minimal graph

Let G now have 131 or 132 edges with the same order and independence bound, still triangle-free, and suppose it contains no spanning copy. Choose a spanning subgraph Y minimal subject to having independence number at most eight. By §§706, 758 and 858, Y has at least 131 edges. It too has no spanning copy.

Every edge of Y is the only edge on some nine vertices. Indeed, its deletion permits an independent nine, which must contain both ends. At 131 edges this holds for every edge of G. At 132 edges either G itself has this property or one edge can be deleted to obtain such a graph. These are necessary conditions on the two remaining sizes.

### 861   Recognizing a copy at 131

At 131 edges a spanning copy exists exactly when some degree-eight deletion leaves 68 edges, by external enumeration. For the forward direction add two edges to the reference. They must form a matching among the thirteen choices of §859. Of the 66 choices, the numbers giving 4, 6, 7 and 8 such deletions are 12, 24, 12 and 18 respectively.

In the other direction the eight rows now have 55 entries. The search in §755 at a threshold of 54 still covers every list. The tests in §§765, 787–788 and 798–799 account for the eight earlier branches. Their 30, 28 and 12 lists on 18/30, 18/31 and 18/32 all contain a copy. The other four branches give no list by §§824–825, 851 and 857. The exceptions of §789 concern 132 edges.

---
# At least twelve cuts at 69

## Counting neighbors below degree eight

### 862   A parity constraint

Assume 131 edges and no spanning copy. By §§657, 707, 846 and 861 each eight leaves at least 69 edges. For degrees 5, 6 and 7 the floors are 93, 84 and 76 by §§678 and 685. Write T for the vertices of degree below eight, with a fives and b sixes. The total degree deficit from eight is ten, so |T| = 10 − 2a − b.

Give a vertex of degree d weight min(2,8 − d). Write u for the weight of its neighbors. Before capping, their weight is c + 8d − 131 when the cut leaves c edges. Thus u is at least one everywhere and at least two outside T. Summing u over the graph gives 70 − 11a − 2b by reversing the count.

Let m count the edges within T twice. Each vertex has a neighbor in T. Thus m ≥ |T| and the sum of u on T is at least m + b, counting the contribution of each six a second time. Consequently

> 70 − 11a − 2b ≥ m + b + 2(34 − |T|).

This gives 13a + 4b ≤ 12. Hence a = 0. At b = 3 equality forces m = |T| = 7, impossible by parity. Thus b ≤ 2.

### 863   The remaining labels

The cap on weights is now redundant. An eight leaves 67 + u edges. Each such vertex costs at least three units except when it leaves 69. Hence the number leaving 69 is at least 3(34 − |T|) + m + b − (70 − 2b). Taking the least even m ≥ |T| gives 12, 18 and 22 at b = 0, 1 and 2 respectively.

At a vertex with i marks we have d + i ≤ 9. There are no fives, so every excess mark beyond two needs a six. In §651 this gives s + 2t + p ≤ 70. Of the 22 profiles it removes (3,24,41), (4,23,40) and (4,24,40). The last two already failed externally. With §§744–747 and 774–777 sixteen remain.

The census through 130 bypasses the short-layer obstruction. The stronger standalone contact test still needs proof. The new enumerations are external and the new Lean sources have no fresh build or axiom audit. The four formal tests of §169 and general Erdős #151 remain open. Section 843 uses none of these enumerations.

---
# The inputs of the copy test

## Numbering the smaller cuts independently of later tests

### 864   A shorter route to the 1,588 tables

In the 14-vertex step of §756 use slope two. For a vertex of degree d whose deletion with its neighbors leaves c edges, the average of 2c + 2d² − 2d is 12 · 46 / 14. This follows by summing the degrees of neighbors in both orders. Hence some vertex satisfies

> 2c + 2d² < 2d + 40.

We may take all completions in this window. No comparison with the other vertices of a completed graph is needed here. For the three additional small families at 6/4, 10/13 and 11/17, the same numbering method needs 807 maps in all. A slash separates order from edge count.

| Vertices | Edge counts | Inputs and lists, in the same order |
| 11 | 15, 16, 17 | 1, 6, 19 inputs and 709, 2,186, 1,704 lists |
| 10 | 10 to 13 | 1, 2, 10, 32 inputs and 3,125, 5,796, 10,526, 8,321 lists |
| 9 | 7 | 1 input and 13,550 lists |

These 45,917 lists give the very same 1,588 tables in the same order as the earlier slope-eight enumeration with 69,467 lists before filtering. This supplies the exceptional input of the nine branches at 19/40.

### 865   Keeping the original numberings

Three families entering the last step already occur in the proofs at 26/74, 25/65 and 25/66. Keep the smaller tables and the maps to them. Drop the subsequent tests on those tables. A map into a short list is still a map into the full family when each member of the short list comes with its full index.

| Vertices | Edges | Inputs, maps and resulting tables |
| 20 | 46 | 303 inputs, 247,403 maps, 10,119 tables |
| 19 | 39 | 304 inputs, 278,466 maps, 10,447 tables |
| 18 | 32 | 22 inputs, 19,093 maps, 382 tables |

The external replay decodes all 544,962 maps after this change. The other new input at 19/40 is the subject of the next step.

---
# Reading the numberings backwards

## Recovering every tied minimum

### 866   From a target to a list

For order n and e edges use slope a equal to five at 19/40 and six at 25/67. On each target take every vertex minimizing 2c + 2d² − ad. For each, match its remaining graph with a numbered input. Use every numbering of this graph giving the chosen representative and undo one such numbering of the input. This gives maps into the original input positions. Order the deleted neighbors by row size and then mask, breaking identical rows by vertex index.

Each target position now refers to an old position, an occurrence of a row or the deleted center. Keep one permutation per distinct row list at a given input. When a target is one of the five layouts in §846 first put it in the numbering of the proved layout. Compute the permutation after this change.

### 867   A check on the packed integers

Split the lists in numerical lexicographic order of their masks, keeping equal first and second masks together. Insert a record even for an input with no lists. The low ten bits index a local list of targets. Read one five-bit position for each target vertex from the rest of the integer.

A separate program reads the resulting numerals, checks the permutations and recovers the lists from the targets. It checks triangle freedom, the independence bound, all old edges and nonedges, the center, the ordering of the rows, interval membership and strict increase across each input. For each position of degree x and neighbor degree sum y check

> 2c + 2d² + ax + 2y ≤ 2e + 2x² + ad.

| Vertices | Inputs | Intervals, recovered lists and targets |
| 19 | 1,896 | 12,217 intervals, 964,629 lists, 172,534 targets |
| 25 | 194,420 | 210,119 intervals, 1,781,901 lists, 613,285 targets |

Each recovered list therefore belongs to the forward search. Distinctness and equality with the independent forward counts in each of the nineteen branches give external coverage, conditional on that enumeration. In the proposed Lean proof each interval instead recomputes its own filtered lists.

---
# Reserving one of eight rows

## Short witnesses for all 613,280 negative tables

### 868   When a row meets every seven

Use maximal rows on the remaining 25 vertices. Tag each with the independent sevens it misses. Two rows cannot miss the same seven. Thus only rows with empty tags can repeat. Across the tables of §867 there are 370,518,502 maximal rows and 364,924,205 independent sevens.

Suppose an empty-tag row R occurs. Reserve one occurrence. Enlarge the set of tests for the seven partners by all independent sixes missed by R. Two partners missing such a six would give nine independent vertices with the reserved neighbor. Keep R itself among the candidates when testing partners.

There are 1,906 tables with one such R and 728 with two. On all 3,362 trials every new tag is nonempty and no seven are pairwise disjoint. Each trial used the original pool. Hence all these rows can be removed together.

### 869   One six per table

On the nonempty original tags test for eight pairwise disjoint tags. Exactly 454 tables pass, of which 449 had a reserved row. The partition is as follows.

| Tables | Reserved | Result |
| 610,646 | No | No compatible eight |
| 2,185 | Yes | None after reservation |
| 449 | Yes | A specified six rules out every remaining list |
| 5 | No | The five layouts of §846 |

On the 449 tables there are 5,932 lists in all, at most 124 on a table. For each table a single independent six is missed by at least three rows in every list. The six can depend on the table. The five layouts give nine candidate lists, one rejected and eight with the forced spanning maps.

Enlarging a row only decreases misses. The negative checks thus apply to the original rows at any budget. The positive cases use the support argument of §§834–837. Together with §867 this gives another external check of the copy implication for a degree-eight deletion leaving 67 edges.

---
# Seven independent centers

## A bound that persists under every triangle-free extension

### 870   Two relaxations at once

An independent dominating set consists of pairwise nonadjacent centers whose closed neighborhoods cover the vertex set. In a triangle-free spanning extension of the reference each center set is independent in the reference. From each center allow coverage of itself and any vertex with which it has no common neighbor in the reference. This allows all thirteen possible additions simultaneously, even incompatible ones.

Enumerate independent sets of the reference in increasing vertex order. At each size record the largest number covered by this relaxed rule.

| Size | Sets | Largest coverage |
| 0 | 1 | 0 |
| 1 | 34 | 10 |
| 2 | 432 | 18 |
| 3 | 2,710 | 25 |
| 4 | 9,335 | 30 |
| 5 | 18,408 | 31 |
| 6 | 20,638 | 33 |
| 7 | 12,192 | 34 |

Ten sevens are independent even with all additions and dominate using only the reference edges. One is {0, 2, 9, 11, 20, 23, 25} in the numbering of §859. Thus the independent domination number is exactly seven throughout.

### 871   Consequence for the short test

For the lower bound alone choose the highest uncovered index and try every center allowed to cover it, blocking reference neighbors of previous centers. A dominating set extending those choices must offer a next center. At depths zero through six this gives 1, 9, 54, 266, 1,004, 3,143 and 8,833 calls, each with a vertex still uncovered.

In the separate pocket test the five independent centers dominate. The distinguished center covers its neighborhood, and every remaining noncenter has one or two contacts. Thus no spanning copy is possible. The 67-edge implication raises the required lower limit from 129 to 130 edges, and the census through 130 raises it to 131. The standalone contact hypothesis has no upper limit. This argument alone leaves its tail open.

---
# Four profiles at forty incidences

## Comparing the row gains with the edges below degree eight

### 872   The gains with at most three blanks

Take a remaining long layer at 131 edges with no copy and s = 40. By §863 the possibilities for (t,p), the numbers of blanks and private vertices, are (2,24), (3,22), (3,23) and (3,24). In the restoration of §192 the four retained marks leave precisely t blanks. Every vertex meeting a deleted mark has disappeared.

At 25/65 all 1,069,478 independent quadruples on the 396 tables leave at least four blanks. At 25/66, when a six is deleted first, the second deletion has degree seven. Section 721 leaves only two tables before using the 43-entry budget. On them all 5,280 quadruples leave at least five blanks. Thus the floor at order 25 is 66, rising to 67 with a six. At t = 2 use 67 throughout by §729, since all private groups are full and repeated doubles are impossible by §35.

Sum the gains over 9n − 160 for the fifteen pairs as in §662. At orders 22, 23, 24 take 4, 2, 0, raising the last to 2 at t = 2 by §730. At 26 take 2, 0 or −1 as the shorter row has length 6, 7 or 8 by §§662 and 719. At 27 and 28 take 1. Enumerating the labels by §183 gives the following bounds on the total F.

| (t,p) | Inventories | Minimum F |
| (2,24) | 188 | 29 |
| (3,22) | 857 | 21 |
| (3,23) | 736 | 20 |
| (3,24) | 737 | 19 |

### 873   An upper bound

Keep T, m and b from §862 and let k be the internal degree sum on the sixes. Counting neighbor loss on T and outside T gives

> m + k ≤ 22 − 4b,    m ≥ 10 − b,    k ≥ b,    m − k ≥ 10 − 2b.

For b = 0, 1, 2 respectively, m is at most 22, 16, 12. Maximizing over even m gives m/2 + k at most 11, 11, 9.

---
# Accounting for every spare unit

## The gain from a private or double label

### 874   A weighted comparison

Write D for blanks and Z for vertices with at least two marks. On Z give a label of size i weight q = i − 1. Let H sum the products on edges within Z and let J count edges within D less the weight of contacts from D to Z. Write a and r for the spare units of §651 on private vertices and doubles. There are 4 − t spare units. The number c of triples is 2t + p − 28. We have b ≥ c + r, allowing two units on a single private vertex or blank.

For a pair with union U the restoration has 171 − 9|U| + M edges plus the spare units on U. A private spare occurs five times and a double spare nine times. Using §193 and adding back the losses in the sum of id yields

> H + J ≥ F + 296 − 8p − Σ over Z of i(9 − i) − 4a − 7r.

For c = 0 use H ≤ m/2. Otherwise add k − r to this bound, and one more if c = 2. Each triple contributes its incident edges again, and each six that is a double has at least one neighbor in T. A pair of triples can supply the final extra unit.

### 875   Comparing the bounds

Always J ≤ 1 at two blanks and J ≤ 2 at three. When every spare lies on doubles, T = Z and each blank sees Z, so J ≤ −1. The same holds with three blanks and the spare on a private vertex. Each blank then needs two units of neighbor loss and the single exceptional private vertex supplies at most one.

At two blanks, for r = 0, 1, 2 use a ≤ 2 − r. The lower bounds on H + J are 13, 10, 7, against upper bounds 12, 9, 5. At three blanks each cell gives the lower and upper bounds according to where the spare lies.

| Private | Blank | Private vertex and double, respectively |
| 22 | 15 > 13 | 11 > 10 and 8 > 7 |
| 23 | 16 > 13 | 12 > 10 and 9 > 7 |
| 24 | 17 > 12 | 13 > 9 and a double would force b ≥ 3 |

This excludes all four entries externally.

---
# Two triples with three blanks

## The equality forced by six row sums

### 876   The row constraints

Take (t,p,s) = (3,23,41). There are no spares. Now T = Z consists of two triples and six doubles. All 126,543 independent quadruples at 24/56 and 8,279,517 at 24/57 in §730 leave at least four blanks. Use gain 2 at order 24 and the other gains of §872. Write f for the gain of a pair and F(a) for the sum on the five pairs through a. We need M ≥ 10 + f, hence H + J ≥ F − 23. Every blank needs two units of neighbor weight, giving J ≤ −4.

Write l for the sum of q on neighbors in Z. On 3,591 inventories enumerate triangle-free graphs on Z without isolates, allowing only disjoint labels on edges. Requiring Σ over Z of l ≤ 14 and H ≥ F − 19 leaves 175,339 cases. The excess of l over two outside Z totals E = 14 − Σ over Z of l.

For row a write n(a) for its length, g(a) for its private size and Z(a) for its part in Z. The excess e(a) on its private group satisfies, by counting neighbor labels as in §194,

> 50 + F(a) ≤ 8n(a) + 2g(a) + e(a) + Σ over Z(a) of (l − q) − 3.

Each blank meets the row. The six nonnegative lower bounds on e(a) must sum to at most E. Thirty cases pass. Nonadjacent disjoint labels without a common neighbor in Z require one outside Z. Their weights must therefore sum to at most 2 + E. Seven cases pass, all with E = 0.

### 877   Matching at equality

Now every blank and private vertex sees exactly two units. Try blank contacts and blank edges as in §§193–195, using actual blank contacts in place of three in the row sum. Requiring each incident surplus between zero and the total leaves 422 assignments. Each private group must receive exactly 2g(a) units from Z. Matching the six rows with this equality rejects every assignment. The supplement gives the details.

---
# A common neighbor for two marks

## The two remaining profiles with three blanks

### 878   Adding the inequalities for short rows

Keep s = 41, t = 3 and take p = 21 or 22. Again there are no spares. There are b = p − 21 triples. For a positive vertex x let B(x) be the total weight of positive labels disjoint from its label. Then 1 ≤ l(x) ≤ B(x), since every vertex in T has a neighbor there and T = Z. With the notation and gains of §876 put

> A(a) = 53 + F(a) − 8n(a) + Σ over Z(a) of q − 2g(a).

This is a lower bound on e(a) plus the sum of l on Z(a). Also the sum of all six e(a) plus the sum of l on Z is at most 22 − 4b by §873. Take any subset U of the marks with six entries. Write r(x) for the number of these selected marks on x.

Sum the bounds for a in U and subtract one copy of each positive load. The cost of all those copies and all the private excesses is at most 22 − 4b. For each x missed by U subtract one. For each x hit r times with r positive add (r − 1)B(x). The result must be at least the sum of A(a) over U.

### 879   Testing all subsets

Apply §183 and discard restored orders above 28. Require B(x) ≥ 1 for every x, and apply §878 to every subset of the rows of length six. There must be such a row since the lengths total 41. In every surviving inventory there are at most two and any two share a positive vertex.

| Private | At start | After the order test, then one six or two linked sixes |
| 21 | 2,450 | 2,450 give 245 and 324 |
| 22 | 3,483 | 3,482 give 324 and 174 |

The 1,067 surviving inventories concern only these two profiles. Neither profile is excluded. Eleven profiles remain at 131 after the external checks. The new Lean sources and generated copy proof have no build or axiom audit. Formal copy coverage, all four tests of §169 and general Erdős #151 remain open.

---
# The kernel checks of tranche 101

## The framework of the copy implication

### 880   What the kernel accepted

Lean 4.35.0 at trust level 0, with warnings as errors and a 24 GiB memory cap, accepted the hand-written modules of §§848–867 on nibbles. The lane allows 12 GiB in total. The import closure of these modules has 206 members. Every constant in it depends only on propositional extensionality, classical choice and quotient soundness; the audit covers 7,484 constants.

In Map100, `part` turns a kernel-decided alignment of numbered targets with one filtered band into an interval, and `join`, `finish`, `single`, `merge` and `each` assemble intervals and spans into one goal and one family. In Guard100, `excluded` and `positive` settle the reserved and the listed tables, and `copy` derives the spanning copy from `Rank99.Stages (Fin 34) 6 25 67 6 Window94.outer Settled`, a residual graph and an eight leaving 67 edges. In Rank99, `restore` and `assemble` supply a numbering only when every restored vertex passes the rank inequality. Seed100 proves `covered14_23`, the slope-two cover of §864 with its 1,588 tables from 72 inputs, and Seed100Bridge fixes the nine input families of the 19/40 stage and turns an image certificate into `Known V 6 19 40 gs`. Free99, Slots99, High99, Pair99 and Models99 supply the exclusion by a sweep or by support, the slot degrees and sums, the two high stages, the two deletion orders and the four single-edge models.

The consequence is a verified implication, not a verified copy. `Guard100.copy` proves `Erdos151.MarkSums.Copy67` from the stages at 25/67, and `Seed100.of_images` proves `Known V 6 19 40 gs` from the stages at 19/40. The finite certificates that would supply these stages are the subject of the next step.

---
### 881   Lint repairs and the object tree

Six modules written before tranche 99 fail under warnings as errors. One binder in `descend` of RamseyActiveSmall is unused and is now `_gap`. Five uses of `if_pos` and `if_neg` in RamseyRowMasks, RamseyRowCheck, RamseyCutSearch, RamseyBudgetRows and RamseyForcedScreen use the deprecated names and are replaced by `ite_eq_left` and `ite_eq_right`. All six were rebuilt together with their dependents. The largest framework object needed 10,801,912 KiB of resident memory and 90 minutes on a loaded host; no framework run was stopped by the lane limit and no lower cap was used. The objects live in a private tree outside the checkout. The dependency objects come from an existing build of the manifest revision; nothing was installed or fetched.

---
## The numbered tables of the 19/40 stage

### 882   Table modules and one interval page

The generator emits the 172,534 numbered targets of the 19/40 stage as 169 pages of 1,024 graphs, three join modules and a root. The root defines the pages, the lookup `middle`, the family, the predicate `Mid` and the numbering witness. All 173 modules pass with 175 constants; the group needed 4,514 seconds and at most 3,049,580 KiB.

One interval page was built as a measurement. It holds twelve theorems of the form `Interval Mid 5 19 5 40 3 25 tight15 lo hi`, each by `Map100.part` and `decide +kernel`. It passed after 1,461.9 seconds with a peak of 11,348,204 KiB, with no other process beside it. The kernel thus accepted the generator's format, the alignment of the emitted integers with the numbered targets and the reduction itself on one page. The other 943 pages at 19/40, the nine input roots and `RamseyMiddle100` are UNVERIFIED. Each page needs about 25 minutes and 10.8 GiB on the tranche host, 1.2 GiB below the lane limit.

---
## The cost of the remaining certificates

### 883   What the measurements mean

The first cut page holds 24 certificates `Good Settled`, each a kernel decision on `spokeCheck 7 8` for a 34-vertex graph with 67 edges. After 952.5 seconds it had reached 8.0 GiB of resident memory and was stopped by the lane. The cgroup counters stayed at zero. At the measured scale the remaining certificates are out of reach of a lane run: the 943 interval pages at 19/40 and 10,445 at 25/67 near 10.8 GiB each, the 25,554 cut pages at 8 GiB and a quarter of an hour or more each, and the 925 raw map modules. A coordinator must choose between a long run on a host with more memory and cores, and a cheaper certificate for the cut pages. Neither was attempted here.

The four tests of §169 are unchanged. The implications from the stages to `Copy67` and from the 19/40 images to `Known` are verified; the finite stages that would supply them are not. Eleven profiles remain at 131 after the external checks, and the 132-edge placement argument remains external. General Erdős #151 remains open.

---
# A colour-bounded spoke certificate

## The colour-bounded search

### 884   Colouring instead of filtering

The spoke test of a 25/67 table decides `spokeCheck 7 8 g`: every maximal row has a nonzero signature and no eight signatures are pairwise disjoint. The second part is `excludes 8`, which scans every tail of the signature list and filters it once for each member. On the tables of §885 the scan of one certificate visits between 0.2 and 3.4 million lists and between 2.7 and 62 million filter steps. The kernel decision on twenty-four such certificates reached 8 GiB in 952 seconds without finishing (§883).

[RamseyColor102](../../lean/MathProofs/Erdos151/RamseyColor102.lean) keeps the signatures and replaces the scan. Two positions are adjacent when each disjointness mask contains the other. A greedy colouring divides the candidates into classes without adjacent pairs, so a clique takes at most one position of each class. The classes are built in increasing order of colour, each from the highest remaining candidate, and the result starts with the highest colour. The search takes the positions in that order. It ends a branch as soon as the wanted clique size exceeds the colour at the head, since the remaining positions use no colour above it. Otherwise it follows the neighbours of the head for a clique of size one less and continues with the rest. Every set is a bit mask; one step of the colouring is a shift, an exclusive or and a mask. Fuel only produces `none`, and a run that runs out of fuel certifies nothing.

`noClique_sound` proves that a certificate of the search excludes a clique of the wanted size inside the mask. `excludes_of_noPack` proves that a list without zeros admits no pack of `d` pairwise disjoint values only if `excludes d` holds. `spokeCheck_of_color` combines the two: a certificate of the colour-bounded check `spokeCheck'` on the signatures of a table gives `spokeCheck k d g = true`. The implication is the whole bridge. A generated cut page can therefore prove `Settled g` from the new check, and `Guard100.copy` consumes the page unchanged.

---
## Node counts and limits

### 885   What is verified, what is measured

The [module](../../lean/MathProofs/Erdos151/RamseyColor102.lean) passes the pinned Lean 4.35.0 at trust level 0 with warnings as errors, in 2.7 seconds and 2.3 GiB. Its 103 constants depend only on propositional extensionality, classical choice and quotient soundness ([audit](checks/tranche102-audit.log)). The definitions, the soundness of the search and the implication for `spokeCheck` are verified. No decision of the new check on a real table was run in the kernel: the kernel cost of a colour-bounded certificate is **UNVERIFIED**, the generator was not changed and no cut page was built.

The cost of the search itself was counted externally with [color102.py](checks/color102.py), a Python replica of the three searches on the 24 tables of the first cut page and every 12,000th table of the stream, 75 tables in all ([counts](checks/tranche102-nodes.log)). Every table passes all three. The table gives the totals and the maxima over the sample.

| quantity | 75 tables | largest |
| --- | ---: | ---: |
| filter steps | 469,471,357 | 61,676,149 |
| list steps | 33,431,494 | 3,357,533 |
| mask steps | 4,464,668 | 325,251 |
| search calls | 14,384 | 4,258 |
| scan steps | 28,693 | 8,515 |
| colour steps | 1,436,919 | 291,772 |

Filter steps are the element tests in the tail filters of `excludes 8`, list steps the positions its scan visits, mask steps the positions of the bit-mask form with the same branching order, search calls and scan steps the calls of the colour-bounded search and the positions it visits, and colour steps the steps of the greedy colouring.

The smallest and largest table need 198,805 and 3,357,533 list positions, 36 and 4,258 calls of the new search, and 5,166 and 291,772 colouring steps.

---
## What the counts mean

### 886   The limits of this tranche

The colour-bounded search replaces the filter steps by colouring steps and scan steps. On the 51 tables of the stride sample a table costs 5.1 million filter steps against 14,900 colouring steps and 269 scan steps, about 345 times fewer elementary steps. A filter step and a colouring step each cost a few kernel reductions, so the search part of a certificate should shrink by a like factor. The walk over the independent sets of the table, the signatures and the disjointness masks are unchanged. A count of their definitions, not a measurement, gives roughly 0.4, 1.8 and 2.5 million kernel reductions per table for the three; they would dominate a colour-bounded certificate. They were not changed here.

The framework of tranche 101 was rebuilt on this host as far as the lane allowed. The 189-module import closure of the ten roots without the Seed100 blocks was built with the lane flags; the first 159 modules passed with no OOM event ([log](checks/tranche102-lean.log)). The build ran beside a kernel micro-benchmark that was not part of the plan, took 7.5 hours and 10.3 GB of swapped pages, and was stopped by the coordinator. Its elapsed times measure the swap pressure and are not comparable with §881. Two modules started afterwards were stopped to return to one build at a time, and the last 30 modules of the list, the Seed100 blocks and the interval and cut pages were not attempted. The verification of the framework in §881 stands; this partial replay adds nothing to it.

The four tests of §169 are unchanged. The finite stages that would supply the copy implication remain UNVERIFIED, the interval pages and the raw maps were not touched, and general Erdős #151 remains open.
---
# Sharing the load at 131 edges

## A single graph for all six marks

### 887   Charging the two ends of each edge

Return to §879, with three blanks, 41 marks and p = 21 or 22 private vertices. We retain the external cut and placement assumptions of §§862 and 876. There are b = p − 21 triples. A vertex i of Z has weight q(i) equal to the size of its label less one. Write l(i) for the sum of the weights of its neighbors in Z. The ten units of weight give total neighbor weight 70 − 2b, since each vertex of Z has degree 8 − q(i).

Each of the 24 + b vertices outside Z sees at least two units. The total excess there is therefore

> E = B − Σ over Z of l,    where B = 22 − 4b.

Let e(a) be the part on private vertices of mark a. The count of §876 applies to all six marks. Thus A(a) of §878 is at most e(a) plus the sum of l on Z(a). For a subset U of the marks set r(i) equal to the number of marks of U on i minus one. Summing and removing one copy of every load gives

> Σ over U of A ≤ B + Σ over edges ij in Z of (r(i)q(j) + r(j)q(i)).

A first bound keeps every positive contribution on a possible edge, meaning a pair of disjoint labels. Test all 63 nonempty subsets. This charges both ends together even if one coefficient is negative.

### 888   Paying for a missing common neighbor

For a fixed graph on Z subtract the sum of l on Z(a) from A(a) and let D(a) be the positive part of the result. Then e(a) ≥ D(a). When there is a triple, count its disjoint doubles that are neither adjacent to it nor joined to it by a path of length two in Z. Let C(a) count those pairs omitting mark a. Without a triple take C(a) = 0.

By the common-neighbor condition of §876 each counted pair has a witness outside Z. Choose one per pair. The witness is blank or private on a. A vertex chosen for j pairs sees the triple and j distinct doubles, hence pays at least j excess units. Private excess can pay for both requirements at once. The blank excess must cover the sum of the positive parts of C(a) − e(a). Consequently

> Σ over the six marks of max(D(a), C(a)) ≤ E.

---
## The two surviving profiles

### 889   An external enumeration

For each inventory passing §887, search the subgraphs of the disjointness graph on Z. Fix all edges from each vertex to later vertices in turn. Forbid an edge with an earlier common neighbor and require a neighbor at each completed vertex. These tests enforce triangle freedom and the positive load condition of §862. Apply §888 at completion. Stop on the first witness for an inventory.

The search can stop early on a failure of §887 using actual contributions on fixed edges. Each remaining isolate must still receive a unit. For the bound at a single mark, any such unit outside its row is unavailable to the row. These estimates only relax the completion problem.

| Private | After §879 | After §887 and then §888 |
| 21 | 245 + 324 | 245 + 319, then 245 + 293 |
| 22 | 324 + 174 | 324 + 151, then 198 + 74 |

In each entry the first summand counts inventories with one six-entry row, the second those with two. The external check linked103.py removes 257 of the 1,067 representatives in the enumeration of §183. The remaining 810 inventories need only a witness to these necessary conditions. Neither profile is excluded and eleven profiles remain at 131 edges.

### 890   Integer certificates at 132 edges

Use the systems of §§736–741. Index the eight h, six u, fifteen e and forty-eight x variables by 0 through 76. Each inequality uses one sign and a subset of the indices. For an integral sum S, failure of S ≥ b implies −S ≥ 1 − b. This permits a proof of a cut by contradiction using nonnegative combinations of the earlier rows and this single opposite row.

integer103.py translates 72 certificates for sixteen systems. Each final contradiction uses the selected base inequalities and nonnegativity. Ten need nothing further. In six, two triangle bounds are required after seven integer cuts. The cuts are proved in sequence. For a numbering of the eight doubles and six marks the replay defines the 77 counts directly on the graph. It still needs a numbering satisfying one system, including any required triangle implications. The arithmetic alone cannot prove the 132-edge test.

---
# From deletion bounds to a contact test

## Three local floors

### 891   A direct comparison at order 34

Let A be triangle-free on 34 vertices with independence number at most eight. Put M = 2|E(A)|. Write m(x) for twice the number of edges left after deleting x and its neighbors, and d for the degree of x. Suppose the following lower bounds hold.

| Degree | Edges left | Twice the bound plus 2d² |
| 6 | 82 | 236 |
| 7 | 76 | 250 |
| 8 | 68 | 264 |

The remaining graph has independence number at most seven and order below 30. Thus 4 ≤ d ≤ 8. At degrees four and five the basic edge table gives at least 97 and 86 edges, respectively. Consequently

> 14d + 152 ≤ m(x) + 2d².

Each deleted edge has exactly one end in the open neighborhood of x. Summing m(x) over x therefore gives 34M less twice the sum of the degree squares. It follows that 34 · 152 ≤ 20M. Since M is even, M ≥ 260.

On a residual without a spanning copy it suffices to start with 67 at degree eight and use the copy implication at equality. This bypasses a global 129-edge estimate and the count of tight deletions. The local floors themselves are inputs to RamseyMass103.

### 892   What a spanning copy forbids

Every triangle-free spanning extension of the reference graph has independent domination number seven. The lower bound uses the relaxed neighborhoods and six-step search of §870. The seven vertices 0, 2, 9, 11, 20, 23 and 25 remain independent and dominate in every extension. The short pocket would supply an independent dominating five, so it has no copy.

The comparison in §891 therefore reduces the contact test starting at mass 258 to its tail starting at 260, given the copy implication and the three starting floors. A census through 130 edges reduces it instead to the tail starting at 262. This standalone test has no upper cutoff.

---
## Keeping the assumptions visible

### 893   Two reductions for the long layer

In the sparse test the 129-edge case already comes with at least four tight cuts. The copy implication excludes this case directly. At 130 edges suppose degrees four, five and six leave at least 100, 92 and 83 edges, respectively. The joint conditions exclude equality at 83. At seven use the given floor 76 and at eight raise 67 to 68 by the copy implication. If c edges survive deletion at degree d, the sum of 8 minus degree over the neighbors is c + 8d − 130. Each bound gives at least two. This supplies the loss condition for the separate 130-edge test.

At 131 edges repeat §862 allowing any degrees below six. Let a count vertices of degree at most five and b count sixes. Then |T| ≤ 10 − 2a − b and the total capped neighbor weight is at most 70 − 11a − 2b. Floors of 100, 92, 84, 76 and 69 at degrees four through eight supply the required loads. The last uses the two copy tests at 67 and 68. The parity argument gives a = 0 and b ≤ 2. The degree budget then gives s + 2t + p ≤ 68 + b by counting each label of size zero or one as two.

The nineteen profiles of §863 split into the four of §872, four others and the eleven remaining. The upper and lower numerical requirements of §§873–875 are incompatible on the first four. The reduction still needs the two graph estimates, the tests on the other groups and the local floors and copy tests.

### 894   A list of signatures and its masks

RamseyColor103 searches for the highest set bit by halving the range of positions below 1,024. A wider candidate mask fails the check. On the signature list, lookup in the list of disjointness masks agrees pointwise with the mask function of §884. The check therefore implies the original spoke test. The generator can now prove three statements separately, identifying the maximal rows, identifying their signatures and checking the signatures.

On a complete bipartite graph with parts of size seven the rows give signatures 2 and 1. The kernel accepts the generated proof for eight and rejects the test for two. A zero signature and a mask with bit 1,024 also fail. These are small checks of the decision procedure.

The external replay checks 50,607 signatures on 83 ordinary tables from pages 0, 34, 1,354 and 25,553. It also checks the ban at 839 and the layout at 32,502. The last page contains only thirteen tables. The default stream of 37,614 sources is unchanged.

---
## What remains to be checked

### 895   Scope of the replay

The kernel accepted the missing 30 modules of the 189-module framework replay. All 206 original framework source hashes still agree with §881. For the seed computations a shorter import chain checked the 9/7 proof, the small families and the tables, followed by one interval from each of the ten blocks. The full seed computation retains its earlier verification.

Each of the five positive tables in §869 has a checked bijection to its catalogue entry. All 625 ordered pairs agree under each bijection. The ten branches of the final copy proof were checked with their coverage and image statements as explicit inputs.

The separate replay checks the domination theorem, the reductions in §§891–893 and the integer contradictions in §890. Of 227 modules, 160 were retained after source comparison and 67 were built in this tranche. The axiom audit covers all 7,626 constants and uses only propositional extensionality, classical choice and quotient soundness.

These checks leave the finite copy stage and the original full import chains unverified. No ordinary colour decision on a real 25/67 table is claimed. The four formal tests of §169 and general Erdős #151 remain open. The order-free theorem for the hosts of §§842–843 is independent of these tests.

---
# Tight deletions and the two endpoints

## A shared finite test

### 896   Counting the 68-edge deletions

Keep the notation of §891. Suppose M = 260, and that degrees seven and eight leave at least 76 and 68 edges respectively. Write a for the number of vertices of degree at most five, b for the number of sixes and k for the number of eights leaving exactly 68 edges. Then

> k ≥ 6 + 6a + b.

Indeed, let I indicate one of the k deletions. For d ≤ 6 the bound m(x) ≥ 260 − 16d follows from the degree cap on the neighbors. It gives

> m(x) + 2d² + 2I ≥ 16d + 138 + 12[d ≤ 5] + 2[d = 6].

For d = 7 use m(x) ≥ 152. For d = 8 use m(x) + 2I ≥ 138 by evenness. Sum and cancel the degree squares as in §891. This gives 34 · 260 + 2k ≥ 16 · 260 + 34 · 138 + 12a + 2b.

### 897   A test at two budgets

At a degree-eight vertex leaving 68 edges, write the original edge count as 76 + t. The eight neighbors of the root have exactly t edges to the 25 survivors. Use all thirteen minimum-score pairs of the slope-ten window at 25/68. Each image can pass by the same alternatives as at 25/67, namely the spoke bound, exclusion or support. A fourth alternative supplies a spanning order for each completion with exactly t cross edges. In particular this covers the actual completion.

At 129 edges the sparse test already supplies a 67-edge deletion. At 130 the same copy implication raises its given degree-eight floor to 68 in the absence of a copy, so §896 applies. Thus the 25/67 stages and these 25/68 stages at t = 54 suffice for the sparse test. Adding the three starting floors of §891 gives a census through 130. The stage inputs remain open.

---
## The short pocket and the 131-edge test

### 898   A finite upper end for the contact test

In §892 let B be the five centers, z the root of degree seven, D the degree sum on B and C = m(z). Every noncenter sees B. Each center has at most four private vertices. Thus 58 − 20 ≤ D ≤ 39, and charging two for each of the 29 noncenters leaves at most one unit beyond the private credits. The only possible counts are

| D | Singles | Doubles | Triples |
| 38 | 20 | 9 | 0 |
| 39 | 19 | 10 | 0 |
| 39 | 20 | 8 | 1 |

The seven neighbors have degree sum (M − C)/2 ≤ 56. Outside B and those neighbors the 22 vertices have degree sum at most 176. Hence M ≤ C + 112 and M + C ≤ 2D + 352. Evenness gives M ≤ 270.

At equality only one other vertex w has degree seven and all others have degree eight. If w sees z, then C = 160 and D = 39. Otherwise C = 158, with D = 38 precisely when w belongs to B. With the census of §897 the remaining contact tests thus have exactly 131 to 135 edges.

### 899   No starting floors below six at 131

Use the notation a, b of §896. Require floors 84, 76 and 69 at degrees six, seven and eight. The last follows from the given 67 and the two copy implications, now using t = 55. Put u(x) equal to the sum of min(2, 8 − degree) over the neighbors. The floors give u ≥ 1 at six and seven, u ≥ 2 at eight. Thus

> d + [d ≤ 5] + [d = 6] ≤ u + 6.

Summing and using §893 gives 12a + 3b ≤ 12. If a is positive, a = 1, b = 0 and every inequality is tight. The low vertex has degree five. Each of the seven sevens sees exactly one seven since its capped sum is one. This contradicts evenness. With a = 0 the parity argument of §893 gives b ≤ 2.

---
## The last profile

### 900   A uniform alternative at 132 edges

Suppose there are two blanks, 24 singletons and 40 incidences. The other eight labels are doubles because their sizes sum to sixteen. The degree budget is saturated. Hence these eight vertices have degree seven and every other vertex has degree eight.

Write L(x) for the sum of 8 minus degree over the neighbors of x. This counts its neighbors among the doubles. The sum of L over all vertices is 8 · 7 = 56. On the doubles alone the sum is the ordered double contact count, at least four under the contact hypothesis of the test.

At each eight the exact number of edges left is

> 132 − 8 · 8 + L(x) = 68 + L(x).

If none leaves 68 or 69, the 26 eights use at least 52 units of the sum. Equality must hold throughout. There are exactly two edges between doubles and each eight sees exactly two doubles. All 26 of these deletions leave 70 edges.

This gives two tests. In the first there is a deletion at an eight leaving 68 or 69 edges. In the second every eight leaves 70 and the ordered contact count is four. In each test one keeps the other hypotheses of the endpoint, including the absence of a spanning copy. Excluding both cases would settle the 132-edge test. The integer contradictions of §890 still require their graph hypotheses.

---
## The same three blanks in every restoration

### 901   Comparing the four surviving groups

Keep the external hypotheses of §§876–889 at 131 edges, with 41 incidences and p = 21 or 22 private vertices. Let d count edges on the three blanks. Write c(a), t and h for their contacts with private group a, the triple if present and all doubles, respectively. Then

> 2d + Σ c + t + h = 24,    blank excess = h + 2t − 6.

Deleting two marks and their rows leaves all three blanks and the four other private groups intact. At order 25 record d, the four group sizes and their c values, and the remaining positive labels. Sort the groups by size, allowing all orders among ties. A missing record raises the edge floor of §876 from 66 to 67 or from 67 to 68.

Among independent quadruples on the 25/66 and 25/67 tables, 979 and 121,234 leave three blanks. At least p − 8 private vertices remain, with at most four per group. Require at least thirteen in all and only doubles apart from a possible triple among the other neighbors. This gives 436 and 9,605 distinct records.

### 902   Paying for edges between private groups

If r doubles on a pair have x blank contacts together, one has at most x/r when r is positive. Delete its blank neighbors. The remaining blanks and the two groups have independence cap four since the double could be adjoined. This gives a lower bound for the edges between the groups.

Minimize the sum of these bounds over distributions of h. Repeat for the pairs at each mark, retaining the number of blank contacts on those doubles. The private degrees now bound the excess available in §§887–888. The supplement gives the inequalities.

Searching as in §889 leaves 230 + 171 inventories at p = 21 and 163 + 47 at p = 22, split by one or two six-entry rows. This external check removes 199 more representatives. Both profiles survive and the 131-edge test stays open.

---
## Keeping one allocation of the contacts

### 903   A second use of the pair surplus

The minimum cost for one mark in §902 need not come from a distribution attaining the minimum at another. For each surviving graph on the positive vertices, distribute h contacts once among all fifteen pairs. Require a pair carrying r doubles to receive at most r times the maximum number of blanks seen by one vertex. Let u(a) be the incident sum at a, and write P(i,j) for the resulting lower price on each pair.

Let V be the number of contacts of the triple with private vertices, zero if absent. The private degree count fixes the excess S of private edges over the sum of prices. Write U(a) for six times the private group size less its blank contacts and the incident prices. If the triple has v(a) private contacts at a, then

> U(a) + v(a) − S ≤ e(a) ≤ U(a) + v(a).

Indeed at most S additional private edges touch the group. Meanwhile §194 fixes the incident pair surplus once we know e(a) and u(a). This surplus lies between zero and the total R of §193. Intersect the two resulting intervals for e(a), respecting the cap on v(a). Require the lower and upper sums to enclose the total private excess, and use the new lower bounds in §888. The induced intervals for v(a) must also allow their sum V.

| Private | After §889 | After §902 | Shared |
| 21 | 245 + 293 | 230 + 171 | 230 + 78 |
| 22 | 198 + 74 | 163 + 47 | 150 + 25 |

This removes 128 more inventories. Starting with the 810 of §889 the two external steps leave 308 + 175 = 483. These are tests of necessary conditions. Both profiles remain open.

---
## A certificate by partial colouring

### 904   Six exceptional signatures

To exclude k + 1 disjoint values, give k classes of signatures. Test that each pair in each class has a common bit. For every uncoloured value x apply the same method to exclude k values in the subsequence disjoint from x. A putative pack either contains such an x or injects into the k colours. At target zero the check always fails.

Use table 192000 in the zero-based 25/67 stream. Its 557 maximal rows include 534 of size seven. All signatures are nonzero. The seven classes have sizes 74, 79, 87, 92, 77, 90 and 52. The six exceptions occur at positions 87, 92, 179, 183, 287 and 288. Their disjoint subsequences have lengths 111, 129, 179, 179, 130 and 164. Each has a complete six-colouring. The seven nodes use 35,199 pair tests within classes and 3,342 tests in the six filters.

The kernel checks this table directly. Once the rows and signatures have been checked, the final witness takes 19.32 seconds. In a separate search, assign an uncoloured position a colour and displace its conflicting neighbours. Minimize the total cost of uncoloured positions, charging each the number of positions plus its disjointness degree. Temporary bans discourage immediate reversals. The proposed colours are only data. The proof tests every required intersection and every exceptional branch.

---
## A complete cut page

### 905   Factoring a signature

Write S(a) for the signature of mask a against a fixed list of maximal rows. Its bit at row r is one precisely when r has the required size and misses a. Thus

> S(a union b) = S(a) AND S(b).

Take S(0) as the empty product. Compute the 25 columns S(2^j) for j from 0 to 24. For each row supply a list of column indices. Check that the unions of the indicated masks give exactly the original rows in order, and check the corresponding intersections against the signature list. This proves the signature equation without a separate scan of all maximal rows for each of its entries.

### 906   The last thirteen tables

Page 25553 in the zero-based stream has indices 613272 through 613284. Its 7,464 maximal rows give 148 nodes, 25,837 colour entries, 75,357 filter tests and 555,500 within-class pairs. All thirteen tables pass the column and colouring proofs. The page retains the original graph literals and declaration names.

The isolated replay also checks the reductions in §§896–900. The audit covers 211 modules and 5,844 constants and uses only propositional extensionality, classical choice and quotient soundness. The other 25,553 cut pages and the full copy, bridge, contact and endpoint chains remain unverified. The four tests of §169 and general Erdős #151 remain open.

---
## Ties in the copy test

### 907   A second comparison on the same slots

Write d(x) for degree, s(x) for the sum of neighbor degrees and c(x) for the edge count after deleting the closed neighborhood. Minimize 2c + 2d² − ad as before. Among the minimizers whose pairs (d,c) lie in the prescribed window minimize a second quantity

> P(x) = B(n,d(x)) + Σ over neighbors y of (64d(y) + s(y))².

Here B is zero at d = floor((n + 1)/5) and 4194304(d + 1) elsewhere. The choices of constants affect the search size. Soundness uses only that this is an invariant. The first minimum has a representative in the window. Its eligible set is finite, so a second minimum exists. Degrees and neighbor sums agree on every restored slot. Thus a completion at this root passes both comparisons. Keep every tie at the second step.

The external reconstruction gives these counts of packed maps. Targets are unchanged.

| Order | Targets | Original | Revised |
| 19 | 172,534 | 964,629 | 605,969 |
| 25 | 613,285 | 1,781,901 | 829,272 |

The two lists now require 565 and 4,703 interval pages. At 13/16 and 18/32 no image is requested. Even there one still has to certify that no completion passes. The kernel checked transport, interval assembly and the implication to a spanning copy given the stages. The new stream of 36,530 modules is an external calculation.

---
## Two starting floors at 129 edges

### 908   Two weights on the same neighbors

Consider a triangle-free graph of order 34, independence cap eight and 129 edges. Assume the deletions at sevens and eights leave at least 76 and 67 edges respectively. Suppose no eight leaves exactly 67. Let L(x) sum 8 − d over the neighbors of x. The deletion at x leaves 129 − 8d(x) + L(x) edges. Thus each seven and eight needs L at least three.

Let a count degrees below six and b count sixes. The total deficit is 14. Summing d(8 − d) gives

> 3(34 − a − b) ≤ Σ L ≤ 98 − 6a − 2b.

So b ≥ 4 + 3a and 3a + 2b ≤ 14. Hence a = 0. Now there are 14 − 2b sevens. Reweight sixes by three, sevens by two and eights by zero. Every seven and eight receives at least five since twice each new weight is at least three times the old weight. Consequently

> 5(34 − b) ≤ 18b + 14(14 − 2b) = 196 − 10b.

Thus b is four or five. At five at most one unit remains for the sixes. At four the first inequality is tight. In both cases every neighbor of a six is an eight.

### 909   Two disjoint triples

Each seven sees at least three sevens. Choose adjacent sevens. Their neighborhoods among the sevens are disjoint independent sets of size at least three. Thus b = 4. Each neighbor of a fixed six sees just that six and one seven by equality in §908. At least three of its six neighbors miss the same one of the two sets. They join that set and the three other sixes to give nine independent vertices, impossible. A 67-edge deletion therefore exists.

---
## Disjoint contacts at the upper end

### 910   Both endpoints pay

In §898 let x and y be noncenters whose contact sets on B are disjoint and together cover at least four centers. Call the pair resolved if xy is an edge or if precisely one center is missing and x and y have a common neighbor private to that center.

If x has degree eight and xy is absent, x survives the deletion at y. Its new degree is at most seven. Thus x and y have a common neighbor w. Disjointness puts w outside B, and triangle-freeness prevents w from seeing any covered center. Since B dominates, w is private to the sole missing center. Either endpoint of an unresolved pair therefore has degree at most seven.

Count each endpoint of an unresolved pair just once. Let u count those among the seven neighbors of z and v those in the other 22 noncenters. With M the total degree sum, C the degree sum internal to the deletion at z and D the degree sum on B, §898 sharpens to

> M + 2u ≤ C + 112,     M + C + 2v ≤ 2D + 352,

> M + u + v ≤ D + 232.

At 135 edges D ≤ 39 gives u + v ≤ 1. Every pair in question is resolved, so disjoint contacts covering all five centers force adjacency. At 134 or 135 edges with C = 160 we have v ≤ 1. This resolves all such pairs in the deletion. In particular, complementary pairs of contacts on the four other centers in an independent seven must share a neighbor private to z.

The 129-edge case now uses §909 and the 25/67 copy test. At 130 use §896 and the next test with budget 54. Only the two starting floors of §908 are needed at these levels. The five higher contact tests remain open.

---
## The comparison at forty incidences

### 911   One input on fifteen restorations

At 131 edges take the four profiles of §872. Use the floors 84, 76 and 69 at degrees six through eight. As in §899, every degree is at least six and at most two are six. For T the vertices below eight, m its internal degree sum, b the number of sixes and k their links into T, the kernel verifies all four inequalities of §873. Indeed each vertex sees T and each eight needs at least two units of deficit. Total neighbor deficit is 70 − 2b. The part in T is m + k.

For labels of sizes i,j across an edge put C(i) = choose(6 − i, 2), A(i) = i(9 − i)/2, q(i) = max(i − 1, 0) and z(i) = 1 for a blank and zero otherwise. Disjointness gives i + j ≤ 6. The identity used on each directed edge is

> C(i+j) + A(i) + A(j) + z(i)q(j) + z(j)q(i) = 14 + q(i)q(j) + z(i)z(j).

Let n and e denote the order and edge count of a restoration. A vertex occurs C(i) times and an edge C(i+j) times. Sum over all fifteen pairs. If Σ(e − 9n + 160) ≥ F, the identity and the spare count give

> H + J + 4a + 7r ≥ F − 8 at t = 2, and ≥ F + 2p − 50 at t = 3.

The letters here follow §874. Each triple and each spare on a double uses a distinct six. The upper estimates and contact corrections of §§874–875 now give a contradiction for F = 29 or 43 − p respectively. The kernel checks both comparisons. The total gain required from §872 remains an input.

---
## The uniform alternative cannot occur

### 912   A restoration of order 26

Keep the 132-edge endpoint hypotheses of §900. A good row has length six and meets every row of length eight. There are at least two. Each has four private vertices and two doubles. No double label repeats since the private groups are full. Thus each of the five other rows overlaps a good row in at most one vertex.

The five union sizes are between 11 and 13 and sum to 5 · 6 + 34 − 2 = 62. At least one must be twelve. For a union of size u the restoration has order 38 − u and 172 − 9u plus the internal edge count of the union in edges. This follows from saturation. The pair floors give at least 9n − 160 + 1 edges at these orders n. At order 26 the six-row floor gives 76. Hence there are at least eleven links to each other row and at least twelve for one. The five link counts sum to at least 56.

### 913   Eighteen eights

A good row has degree sum 46. Counting links to other rows counts a neighbor on a double twice and a blank zero times. Each blank sees the private group. Thus at least twelve links go to doubles.

Let D be the ordered internal degree sum of the eight doubles. The two doubles in the row are independent, so together they contribute at most D/2 to these links. Two distinct good rows therefore use at least 24 − D units of L on their disjoint private groups. The doubles use D. Of the 56 units in §900 at most 32 remain for the other eighteen eights.

Let N(j) count deletions leaving j edges among those eighteen. Since each leaves 68 + L, we have 2N(68) + N(69) ≥ 4. This eliminates the uniform alternative. Excluding 68 would force at least four of the eighteen to leave 69. Section 925 rules out the unrestricted stage at budget 56.

---
## The two profiles with three blanks

### 914   Restoring the second mark

At 131 edges keep the external cut, numbering, placement and common-neighbor assumptions of §§876–903. Take 41 incidences, three blanks and p = 21 or 22 private vertices. Consider a pair of marks giving order 25. The shorter row has length f = 6 or 7 in the remaining inventories. Delete that mark first as in §164. This leaves 39 − f vertices with independence cap eight since the mark can be adjoined.

The second mark now has 13 − f independent neighbors. Enlarge their neighborhoods on the surviving table to maximal independent rows. No j rows can miss a common independent set of size 9 − j. Otherwise that set and the j neighbors violate the cap even before enlargement.

Join two rows when no independent seven misses both. For r more rows remove up to r − 1 independent classes. Any solution needs a row outside them. Branch on its first such row, keeping the classes available. Check all larger subsets at completion. Search for six rows before seven. Allow both targets if a row can repeat in the pair test or the searches together exceed 4,500 calls.

| Edges | Records | Allow six | Allow seven |
| 66 | 875 | 5 | 4 |
| 67 | 100,381 | 1,513 | 674 |

These counts precede permutations of equal group sizes. Record the six private edge counts between surviving groups and blank contacts per positive label, summing repeated doubles. Both deletions preserve these data on common groups and labels. A surviving triple must have t blank contacts.

---
## Comparing overlapping restorations

### 915   An interval for the omitted pair

For marks i,j let E count edges between their private groups, T all private edges and B those among the four surviving groups. Put b = p − 21, δ = h + 2t − 6 and K = B + 6(g(i) + g(j)) − c(i) − c(j). The private degree sum at i,j counts E twice and crossing edges once. Thus by §903

> E = K − T + v(i) + v(j) − e(i) − e(j).

Bounding the two sums by their respective totals V and W gives

> K − 65 − 4b − d + t + H ≤ E ≤ K − 43 − 2b − d − δ − H.

Start order-25 floors at 68. A placement saves 68 less its edge count. Credit its saving and each other pair’s greatest saving agreeing with it on shared data. Use the resulting lower bound on H in the interval, rejecting bounds above eleven. Also E cannot exceed thirteen less the saving by §192.

Try each possible blank contact count on doubles ij. Raise the lower endpoint to the §902 price if larger. Check both upper bounds. Add B and the minimum crossing cost for the remaining contacts. The sum cannot exceed (6p − Σ c + 5b − t)/2 since V ≤ 5b − t. Repeat until stable. Actual placements retain their partners throughout.

The alternatives for d, t and the six c counts fall from 84,927 to 4,998 and from 109,185 to 514 respectively. Using the best remaining savings separately, the §902 row bounds exclude all 308 + 175 inventories of §903. Nine profiles remain externally at 131. This exclusion is outside Lean.

---
## What remains to be checked

### 916   Scope of the reductions

The isolated replay checks the two comparisons in §907, the 129-edge argument, the contact bounds and the implications in §§911–913. Its audit covers 202 modules and 5,672 constants. The only axioms used are propositional extensionality, classical choice and quotient soundness.

At 129 edges the two starting floors and the tied copy stage suffice for uniqueness by §909 and equality of edge counts. The sparse test uses that stage and the 68-edge stage at budget 54. For short contacts one still needs the starting floors, these two stages and the five exact sizes in §910.

At 131 the six floor, the copy stage and budget 55 raise the deletion bounds for the comparison. The gain of §911 and the other fifteen profiles remain formal obligations. At 132 the weighted count of §913 is a necessary condition. The argument with four 69-edge deletions assumes the stage at budget 56, refuted in §925.

The full generated proof and the original bridge, contact and endpoint chains remain unverified. The external exclusions of §§914–915 do not settle their formal counterparts. All four tests in §169 remain open in Lean, as does general Erdős #151.

---
# Two starting floors throughout the census

## A line for each edge count

### 917   Below 129 edges

Let the residual graph at order 34 have independence cap eight and e edges, with 118 ≤ e ≤ 128. It is triangle-free. For a vertex of degree d write c for the number of edges left after deleting its closed neighborhood. The neighbors are independent and each has degree at most eight. Hence c ≥ e − 8d.

Require 67 edges at degree eight and use the copy test at equality. In the absence of a copy we may use 68. Set g = 132 − e. Choose the largest integer a with a(g + 4) < 34g and put B = 264 − 8a. We want

> ad + B ≤ 2c + 2d².

At eight this follows from the improved floor. At seven require twice the floor to be at least 166 − a. For 0 ≤ d ≤ 6 use the elementary bound above. The difference 2e − 16d + 2d² − ad − B decreases through six since a ≥ 16. At six it is 2(a − g − 12), nonnegative throughout.

### 918   The strict comparison

In increasing order of e the slopes and the floors at seven are

> a      26  25  25  24  24  23  22  21  20  18  16

> floor  70  71  71  71  71  72  72  73  73  74  75

Summing as in §891 gives 34B ≤ (34 − a)2e. But the left side exceeds the right by 2(34g − a(g + 4)). This rules out the entire range. At 129 and 130 start with 76 at seven and 67 at eight and use §§909–910. Thus the census needs only two starting floors, the 25/67 copy test and the 25/68 test at budget 54.

---
## The vertices below eight at 131 edges

### 919   Truncating the losses

At 131 edges use the deletion bounds 76 and 69 at seven and eight. The latter comes from excluding a copy at equality in the preceding two floors of 67 and 68. Write L for the sum of 8 minus degree over a vertex’s neighbors. Then c = 131 − 8d + L, so L is at least one at seven and two at eight.

Truncate each summand at two to obtain u. The same lower bounds hold. Let a count degrees below six and b count sixes. Then

> 58 + a ≤ Σ u ≤ 70 − 11a − 2b.

For the left inequality sum d + [d ≤ 5] ≤ u + 6. For the right, the contribution of degree d is d times the smaller of two and 8 − d. This is at most 7(8 − d) less eleven below six and less two at six. If a is positive, a = 1 and b = 0 with equality. The low degree is five. Each of the seven sevens sees exactly one seven, impossible by parity.

### 920   The cost of a shared neighbor

Let T consist of the b sixes and 10 − 2b sevens. Every seven sees T. Let m be the internal degree sum of T and k the links of the sixes into T. Write w for the links from sixes to eights with L ≥ 3. An eight seeing i sixes and j sevens has L = 2i + j. For L ≥ 3 we have L − 2 ≥ i. Summing L gives

> m + k + w ≤ 22 − 4b.

Indeed the sum is 70 − 2b, with m + k on T and at least 2(24 + b) + w outside.

---
## An enumeration on at most seven vertices

### 921   Excluding three or more sixes

Enumerate the labelled triangle-free graphs on T within §920, charging 4, 3 and 2 per edge between sixes, across degrees and between sevens. For each six x let J be a largest independent subset of T at distance greater than two from x in T, including unreachable vertices. Its members can join all six neighbors of x except the eights counted in w. Thus x costs at least |J| − 2 such incidences.

| Sixes | Before charging w | After |
| 5 | 1 | 0 |
| 4 | 31 | 0 |
| 3 | 937 | 3 |

The last three are a matching on four sevens with three isolated sixes. Each six pays exactly two. Equality forces each charged eight to see just two vertices of T. The two charged neighbors at a fixed six must reach the other two sixes, one each. Otherwise three independent vertices in T still miss all six neighbors. Each pair of sixes therefore shares one eight. The twelve eights outside their neighborhoods hit both seven-pairs. At least six hit the same endpoint of the first pair. They and the three sixes are independent.

### 922   Paying for an isolated six

Now b ≤ 2. Any six missing T must see an eight with L ≥ 3. Otherwise its neighbors can join an independent triple among the other vertices of T. Thus b ≤ k + w. Also k + 10 ≤ m + 2b since the sevens see T.

Put K = max(b, k + min(w, max(0, b − 1))). Let M be the largest even integer at most 22 − 4b − K. Then M ≥ m and K + 10 ≤ M + 2b. The supplement checks the rounding. These are numerical witnesses for §873.

---
## Counting partners in place of inventories

### 923   The upper comparison with the new witnesses

Use M,K of §922 for m,k in §874. With one triple and r spares on doubles we have r ≤ b − 1. Each of these r sixes sees T or uses at least one of w. Hence the triple has at most K − r links to T. With zero or two triples it suffices that M ≥ m and K ≥ k. The blank contact argument needs only the bound at eights. Thus §875 still applies.

### 924   Fifteen gains

For each of the four profiles in §872 write v for the number of rows of length eight. The counts at lengths six through eight are 2 + v, 4 − 2v and v. A row of length i meets at least i − 4 other rows by the independent set bound on its marks.

For two rows of lengths i,j and overlap z the restored order is n = 38 + z − i − j. Write f for the floor of §872 less 9n − 160. Choose rates R and weights W from the supplement so that

> 2f + 8 + qz ≥ R(i,j) + [z > 0](W(i) + W(j)).

Here q is four at two blanks and two at three blanks. Summing the right side using just the partner counts gives at least 210 and 180 respectively. Each vertex of label size l contributes choose(l,2) to the total overlap. Since l ≤ 3, summing gives 3t + p − 22.

Subtract 120 and q times this overlap, then halve. The gains total at least 29 and 43 − p respectively. With §923 this recovers all four exclusions from individual floors. Checking all 2,518 inventories gives the same minima.

---
# A local replacement at 132 edges

## Why the unrestricted test fails

### 925   Two critical graphs

The extra assumption at the end of §913 is false. In the 18/30 branch of §789 take table 300, numbered from zero, and its first two lists. Each has 56 entries. Restoring the eight neighbors and their center gives a triangle-free graph on 34 vertices with 132 edges. Deleting the center and its neighbors leaves the 68-edge table. The two graphs have 2,424 and 2,412 independent eights respectively, and no independent nine.

For each of the 132 edges in either graph there are at least two independent sevens missing both endpoint neighborhoods. Deleting that edge gives an independent nine. Any spanning copy of the 129-edge reference would omit some edge, impossible. Thus the unmarked implication required by the budget-56 stage fails. Neither example concerns the budgets 54 and 55.

### 926   Keeping the four surviving marks

Instead use the endpoint hypotheses of §912. For a good six and another row with union of size thirteen, the restoration has order 25 and at least 66 edges. We claim it has at least 68.

The four surviving marks are independent. Deletion removes precisely the residual vertices meeting a deleted mark. Hence exactly two blanks remain and each surviving mark has four private neighbors. Scan all independent quadruples in the two numbered families. The counts below use the coverage assumptions of §§701–702 and the 25/67 stage.

| Edges | Quadruples | At most two blanks |
| 66 | 56,589,545 | 0 |
| 67 | 1,574,090,642 | 318 |

Every one of the 318 has two blanks. Only nine have four full private groups.

---
## Seven neighbors and five link counts

### 927   Nine small searches

Delete the good six first as in §914. In the resulting 33-vertex graph with independence cap eight the second mark has seven independent neighbors. Enlarge their rows on the table to maximal independent sets. Give each enlarged row the set of independent sevens missed by it. These sets must be pairwise disjoint since two neighbors can join any seven missed by both.

Each of the nine placements gives 583 maximal rows and 564 independent sevens. Every row misses a seven, so no row repeats. Enumerate the rows in increasing index order, retaining only later rows whose sets of missed sevens are disjoint from all those already selected. There are six lists of length six over all nine searches and none of length seven. This proves the claimed floor under the numbering assumptions.

### 928   Charging the size of each union

For the five pairs through a good six let U be the union of the two rows and M the links between them. Section 912 gives M ≥ 11, improved to twelve when |U| = 12. When |U| = 13, §927 gives

> 68 ≤ 172 − 9 · 13 + M.

Thus M ≥ |U| for every pair. The five unions have total size 62.

Write f for the sum of the internal degrees of the two doubles in this row in the graph on all eight doubles. Sections 714–715 give Σ M ≤ 53 + f. Indeed the two partners cost eight each and the three other private groups cost three each, deducted from 78 + f. Consequently f ≥ 9 for every good six.

---
## Two good rows cannot both pay

### 929   An obstruction on eight doubles

The eight doubles have distinct labels. Each mark occurs at least twice. For any double, at least three doubles including itself use one of its marks. Thus its internal degree is at most five. At degree at least four it has a neighbor through every mark it omits. Otherwise its neighbors would have four distinct pairs on three available marks.

Take two good sixes a,b. Both doubles on each have degree at least four and one has degree five by §928. A degree-five double on a must contain b. Otherwise it sees a double on b and their disjoint neighborhoods require nine places. Call the shared double z.

The other double on a misses b, so it sees a double on b. Both miss z. Their disjoint neighborhoods require eight places among seven, a contradiction. This proof uses neither the numbering of the contact systems in §890 nor a copy assertion at 132.

### 930   Verification boundary

Sections 917–929 are written arguments with external finite checks. The new Lean sources have no build or axiom audit. In particular the order-25 floor still needs a formal coverage and exclusion proof. The full copy, bridge, contact and endpoint chains remain unverified. Nine profiles remain externally at 131. All four tests in §169 remain open in Lean. General Erdős #151 is open.

---
# Counting losses outside three neighborhoods

## A direct bound on sixes at 131 edges

### 931   Missing a set of vertices

Let Q be triangle-free on 34 vertices with independence number at most eight and 131 edges. Each neighborhood is independent. Write q(x) = 8 − d(x) and let L(x) sum q over the neighbors of x. Assume that deleting a vertex and its neighbors leaves at least 76 edges at degree seven and 69 at degree eight. Then L(x) + q(x) ≥ 2 everywhere by §919. The sum of q is ten.

Take any set S of s vertices spanning e edges. Let C be the vertices outside S missing S, and t the sum of q outside S. Counting edges leaving S gives

> |C| ≥ 34 − s − Σ over S of d(x) + 2e.

Fix a vertex y. Its neighbors that belong to C form an independent set. They can be joined to an independent subset of S of size at least s − e. Simply drop one endpoint of each internal edge. Thus y has at most 8 − s + e neighbors in C. Reverse the sum of L on C. Only vertices outside S contribute, giving

> 2|C| − t ≤ Σ over C of L(x) ≤ (8 − s + e)t.

### 932   Internal edges cancel

Take three vertices of degree six. Then t = 4 and |C| ≥ 13 + 2e. The lower bound is at least 22 + 4e and the upper bound is 20 + 4e. Thus at most two sixes are possible.

This supplies the small graph input of §921 without enumerating graphs on the low vertices. The argument needs no minimum degree. The comparison for forty incidences still needs the individual floors and order cutoff of §924 and the indicated copy tests.

---
# Two blanks and 41 incidences

## Keeping the four marks on smaller restorations

### 933   Two profiles

Take a passing long layer at 131 edges with no spanning copy, two blanks and 41 incidences. We treat p = 23 and 24 private vertices under the cut and numbering assumptions of §§155, 662, 862 and 926. Here we use the degree-six floor 84 as well. Section 862 gives minimum degree six and a low neighbor for every vertex, where low means degree below eight.

Delete two marks and the union U of their rows from Q with all six marks restored. We obtain a triangle-free graph of order n = 38 − |U| and independence cap seven. The four remaining marks are independent. Exactly two other vertices miss all four. The blanks survive every deletion, and any other surviving vertex retains a mark.

### 934   No placement at 24 vertices and 58 edges

At order 24 start from 56 by §155. Section 876 excludes 56 and 57. At 58 choose a vertex minimizing 2c + 2d² − 5d, where d is its degree and c the number of edges left on deleting its closed neighborhood. The minimum is at most 19 · 116 / 24, so is below 92.

For the remaining order r = 23 − d the cap is six. At orders 16 to 23 take floors 15, 25, 30, 37, 44, 51, 57 and 66 by §§730 and 764. At 16 a minimum degree of two suffices. Otherwise deleting a vertex of degree at most one leaves at least fourteen vertices of cap five, requiring twenty edges by §23.

Eight branches remain. The exact list test of §730 gives 2,704,891 lists and 373,066 minimum roots including ties. Among 881,225,860 independent quadruples none leaves at most two blanks. Thus the floor rises to 59.

---
## Two further orders

### 935   A sixth neighbor suffices at order 25

Start at 65 by §155. Sections 872 and 926 exclude 65 and 66. At 67 use all 318 placements of §926. Let i be the shorter deleted row length. Delete this mark and its neighbors first. The graph on 39 − i vertices has independence cap eight. The second mark has 13 − i neighbors there. At order 25 every inventory in §939 gives i ≤ 7, so take six such neighbors.

Their neighborhoods on the 25 vertices extend to maximal independent sets. Any j of these enlarged rows must meet every independent set of size 9 − j between them. Otherwise the j neighbors could be adjoined before enlargement. Each maximal row misses a seven on these tables, excluding repeated rows. Start with the pair condition in §927 and check every larger subset of each six.

| Groups | Placements | Lists passing pairs at six | At seven |
| 2344 | 21 | 0 | 0 |
| 2444 | 35 | 0 | 0 |
| 3344 | 84 | 1,229 | 0 |
| 3444 | 169 | 23,444 | 155 |
| 4444 | 9 | 6 | 0 |

All 24,679 lists of six fail a larger subset. Thus the order-25 floor is 68 even when a private group is short.

### 936   The gains

At order 26 enumerate independent quadruples on the numbered families of §§160, 642–649 and 678–685. At 73, 74 and 75 edges the respective 62, 1,625 and 23,409 tables have at least four, four and three blanks for every quadruple. Thus the floor here is 76.

With §§155 and 662 the floors from order 22 through 28 are 42, 49, 59, 68, 76, 84 and 93. Their gains f over 9n − 160 are 4, 2, 3, 3, 2, 1 and 1. These calculations require coverage by the stated families.

---
# Where the spare unit is spent

## Comparing six row bounds with the total load

### 937   The six separate bounds

The sum of degrees in Q is 262. The caps in §192 total 9 · 34 − 41 − 2 = 263. Let v be the unique vertex one below its cap. The loss q(x) is max(0, label size − 1) plus [x = v]. Let T be the low vertices, b the number of sixes and E the sum of L − 2 on the eights. There are 10 − b low vertices and total load 70 − 2b, so

> E = 22 − 4b − Σ over T of L(x).

The exact restoration count is 172 − 9|U| + [v in U] + M. Hence the links M between the two rows number at least 10 + f − [v in U]. For each row a sum its five lower bounds. Subtract the row's degree sum, twice the number of eights there and the sum of L on its low vertices. Add two, and add one more if v misses a. Call the result R(a).

Indeed each neighbor y of a row member contributes its label size 1 + q(y) − [y blank] − [y = v] to the five link counts. Each blank meets the row, as does v if it misses a. Count both deductions when v is blank. Thus R(a) is at most the excess load of the eights in the row. These are private vertices. The six positive parts sum to at most E.

### 938   A stronger sum when v has a mark

Let d indicate the edge on the two blanks and K count their contacts to v. Both blanks are eights. Together they see at least 20 − 2d − K incidences. The neighbors of v carry 8 − q(v) + L(v) − K. Since d + K ≤ 2 and q(v) equals its label size, the total exceeds the basic deductions by at least 6 + L(v). Thus Σ R(a) + 6 + L(v) ≤ E.

---
## The graph on the low vertices

### 939   Trying the spare vertex

The private sizes are 3,4,4,4,4,4 or all four. There are 32 − p larger labels including p − 23 triples and otherwise doubles. The spare v is blank, private or double. The set T consists of the larger labels together with v. Apply the slot bound of §181 and the enumeration of §183. Reduce by permutations preserving the private sizes. For p = 23 and 24 the 372 and 451 inventories give 29 and 68 orbits. In all fifteen pairs the restored order lies between 22 and 28.

For each possible position of v enumerate triangle-free graphs on T. Allow only edges between disjoint labels. Enforce the degree caps, no isolates and E ≥ 0. Each added edge xy costs q(x) + q(y) from 22 − 4b. The first test uses the positive parts in §937. The second adds §938 when applicable.

| p | Size at v | Graphs | First test | Second test | Final |
| 23 | 0 | 72,080,536 | 0 | 0 | 0 |
| 23 | 1 | 140,319,272 | 39,507 | 0 | 0 |
| 23 | 2 | 2,545,085 | 1,602 | 12 | 0 |
| 24 | 0 | 2,154,265 | 0 | 0 | 0 |
| 24 | 1 | 4,195,286 | 0 | 0 | 0 |
| 24 | 2 | 61,930 | 0 | 0 | 0 |

### 940   Three targets and one unit

For a fixed six x take all other vertices of T with labels disjoint from its own, nonadjacent to x and without a common neighbor in T. Each target needs a common neighbor outside T by the layer test. Such a witness seeing j targets has load at least 2 + j, counting x first. Thus the number of targets is at most E.

In all twelve cases x = v has one neighbor in T. There are three targets and E = 1. This excludes both profiles under the stated assumptions.

---
## Scope of the comparison

### 941   The remaining seven profiles at 131

Sections 914–915 treated the two three-blank profiles remaining in §879. Sections 933–940 treat the two profiles with two blanks and 41 incidences. Of the eleven profiles left at that stage the following seven remain externally, in the order (blanks, private vertices, incidences).

| Blanks | Private | Incidences |
| 0 | 24 | 44 |
| 1 | 23 | 43 |
| 1 | 24 | 42 or 43 |
| 2 | 22, 23 or 24 | 42 |

The final witness argument counts targets separately for a fixed six. One may reuse the same excess for a different six. No assertion of realizability is made for the remaining profiles.

### 942   Verification boundary

The new Lean sources give proposed proofs of the outside count and the witness inequality. The finite input for the two profiles must still supply an unpaid set of targets in any passing layer. The new sources have no kernel build or axiom audit. The full generated copy proof and the original bridge, contact and endpoint chains remain unverified. The result of §843 is unchanged. The four tests of §169 remain open in Lean. General Erdős #151 remains open.

---
# A second good row at 132 edges

## An alternative to extending the four surviving marks

### 943   The path on four marks

Use the hypotheses of §912. Call a pair through a good six deficient if it gives order 25 with fewer than 68 edges. The 66-edge scan of §926 gives no placement. At 67 only nine placements have four full private groups. The following argument needs just the incidences on these nine placements.

Each blank has one neighbor in each surviving group. The three surviving doubles form a path on the four marks. For each edge of the path record the number of blanks adjacent to its double and the number of edges between its two private groups. In order along the path the records are

> (1,7), (2,4), (1,7).

In the original layer the blanks have total degree at most sixteen. They need twelve contacts with the six full private groups by §35. All four remaining contacts are accounted for on the path. Thus every double through either deleted mark misses both blanks.

### 944   A cost of ten on one partner

Take another good six b. It survives since two sixes cover at most twelve vertices. An outer edge of the path through b gives a double meeting a blank. Hence no deficient pair passes through b. By §928 the five link counts through b sum to at least 62.

In the notation of §714 this outer partner costs at least 2 + 7 + 1 = 10. The second partner costs eight and the three other groups cost at least three each by §715. The internal degree sum f of the two doubles is at most ten by §929. Thus the link sum is at most 78 + 10 − 27 = 61.

This excludes a deficient pair. When none exists §§928–929 give the contradiction. This argument uses the numbered covers at 66 and 67 and requires no test of seven enlarged rows at order 25.

---
# Two starting floors at 131 edges

## Two refinements independent of the search at 26/76

### 945   A six without a low neighbor

Keep the restoration prices of §936. On Q use only the deletion floors 76 at seven and 69 at eight. In particular the 84 at order 27 in §936 is a price on a restoration. We drop the separate 84 after deleting a six and its neighbors in Q.

Sections 919–921 and 932 give minimum degree six and at most two sixes. Every seven sees T. In §939 allow a six with no neighbor in T. In the shorter calculation reserve future load only for the isolated sevens outside the row being tested.

With and without the early row check the respective numbers of leaves are 6,063,706 and 225,965,269. Both give 41,853 first passes and the same 38 records after the signed sum. Each has p = 23 with the spare on a double v.

| Degree in T | Records | Excess and targets |
| 0 | 26 | 2 and 4 |
| 1 | 12 | 1 and 3 |

The witness inequality in §940 still applies, so both profiles are excluded.

### 946   The individual prices at forty incidences

For the four profiles of §872, the existing pair test gives the upper order cutoff 28. Two independent rows cover at most sixteen vertices, giving the lower cutoff 22. Of sixty choices of blank count, unordered lengths and overlap in this window, forty have the required price from the ordinary pair test. Six use the price at order 26 through a six.

Four require 58 at order 24 with two blanks. Ten require a price at order 25, namely 67 with two blanks or a six and 66 otherwise. This isolates the extra inputs of §924 without assuming an order interval separately.

---
# Two triples with full private groups

## A separate exclusion under the earlier degree-six floor

### 947   Charging the eights that see a six

Take (2,24,42) at 131 edges with §§862 and 936. All degrees attain their caps. The low set T consists of two sixes on triples and six sevens on doubles. Call the eights high. Write m for the internal degree sum on T and k for the part at the two sixes. The excess on high vertices is E = 14 − m − k by §937. There are no isolates in T. Thus m is 8, 10 or 12.

Charge a high vertex if it sees a six and at least one other low. Its excess is at least the number of sixes it sees, with equality only for two low neighbors. For each six x the enumeration finds an independent four in T avoiding x. Thus at most four high neighbors see x alone among T. At m ≥ 10 the two sixes together require at least 4 − k charges counting multiplicity, already at least E.

### 948   The matching case

At m = 8 there is a matching. Each six x has five high neighbors. Their other low neighbors must meet every independent transversal of the three edges away from x. Otherwise that transversal, the mate of x and the five high neighbors give nine. Thus both ends of some one edge occur. A single high vertex cannot see both ends. Again the required four charges exhaust E.

Enumerate as in §183 and identify inventories under permutations of the marks. Among 1,400 inventories there are 357 orbits. Try all low graphs and charged neighbor sets with equality in the budget. When the sixes are independent, each seven must be within distance two of at least one. Otherwise its neighborhood could be joined to both.

---
## Completing the low contacts

### 949   Joining independent sets

For a low vertex x and an independent set I in T avoiding x, adjoin all high neighbors of x missing I. This gives an independent set, so apply the cap eight and §35. At first allow all marks outside the label of x on the high part.

Of 23,128 low graphs and 23,103 choices after charging and the distance test, 36 choices pass this check at the two sixes. All are matchings. Apply the row prices of §937 with no spare and 9 + f links per pair. A charged vertex may pay on a row only if both its low neighbors omit that mark. This leaves one choice, with all six row lengths seven.

The remaining high vertices see just one six or two sevens. If a seven misses a six even at distance two, its neighborhood cannot also be joined to another seven nonadjacent to that six. These conditions and the degrees leave sixteen lists of low neighborhoods. Ten pass the independent set tests at the sevens. Assigning actual marks to the high vertices and testing the joins gives 6,291 assignments.

### 950   Two private groups at a time

Allocate the remaining degrees to the blanks and the private groups. Apply §§66 and 936 and require the remaining demand at each group to be nonnegative and at most half the total remaining demand. This leaves 115 allocations.

For each pair of groups try their four by four adjacency matrices, excluding triangles with a low vertex. For every independent low set adjoin compatible vertices in the two groups and test both independence bounds. Charge the minimum number of edges, increasing the earlier price only when necessary. Twelve allocations survive. Include the two blanks with their prescribed contact totals and repeat. None survives. This excludes (2,24,42) independently of the next search.

---
# The graph left by a seven

## Two questions on 26 vertices and 76 edges

### 951   The minimum root

To raise 76 to 77 in §919, ask whether a deletion at a seven leaving 76 forces a deletion at an eight leaving at most 68. This question uses no marks. Separately ask if a graph of order 26, cap seven and 76 edges admits four independent marks leaving at most two blanks. All graphs are triangle-free.

In the smaller graph choose a vertex minimizing 2c + 2d² − 10d as in §680, where c edges remain after deleting it and its d neighbors. The average is 16 · 152 / 26, less than 94. On q = 25 − d vertices with cap six use the floors of §680. This gives ten branches.

| q | c | Numbers of tables in order |
| 18 | 30 to 32 | 1, 15, 382 |
| 19 | 37 to 40 | 11, 417, 10,447, 172,534 |
| 20 | 44 to 46 | 15, 479, 10,119 |

### 952   Restoring every minimizing choice

For each numbered table take nondecreasing lists of d independent rows with exactly 76 − c − d entries in all. Repetitions are allowed. For each j from one to d, no j rows can all miss an independent set of size 8 − j. This is exactly the condition needed away from the chosen vertex. An independent set through it has at most seven vertices by the cap on the table.

Restore the graph. Discard a root only if some vertex has smaller score. Count each remaining root including ties. In the marked question take each independent quadruple and subtract its neighborhood size from 22 to count blanks. The other question uses every remaining root regardless of this count.

---
## Restoring the original seven neighbors

### 953   Enlarged rows

On each 26-vertex graph extend the neighborhoods of the seven original neighbors to maximal independent sets. The neighbors are independent and see the deleted seven. By §704 any two rows together cover at least nine places. Thus the enlarged rows are distinct since each has size at most seven.

Every independent seven on the 26 vertices is maximal. For each such seven forbid all pairs of rows missing it. Form all sets of seven rows passing this pair test. Check each subset of j rows for j from three to seven. They cannot all miss an independent set of size 9 − j. Any such set would already have made nine before enlargement.

### 954   The two outcomes

From 194,420 input tables the 2,782,896 lists give 737,902 minimizing choices. All 256 packs passing pairs pass every subset. All occur at 18/30 and have 49 entries. The required total is 131 − 76 − 7 = 48. Try each single removal. It creates an independent nine precisely when an independent seven misses both endpoint neighborhoods before removal.

Over the remaining images the minimum edge count after deleting an eight and its neighbors is 67 in 288 cases and 68 in 480. Thus under the stated coverage assumptions the 69-edge floor at eight forces 77 at seven.

The marked search has fifteen placements, all with two blanks at 20/44. None admits even six enlarged rows passing pairs. In a restoration through a row of length six, delete that mark first. This leaves 33 vertices of cap eight. The other mark has six neighbors there. Thus at order 26 the price through a six rises to 77 for at most two blanks, using §936 for lower counts.

---
# The distance-two count

## Ten units of loss cannot fit around a six

### 955   A total expense of two

Let Q be triangle-free on 34 vertices, with 131 edges and independence cap eight. Suppose every seven leaves at least 77 edges and every eight at least 69. Write q and L as in §931. Then L ≥ 2 at sevens and eights. Define

> e(x) = L(x) + q(x)(q(x) − 1) − 2.

This is nonnegative everywhere. On summing, the load terms give the sum of d(x)q(x). Since d + q = 8 and the losses total ten, the sum of e is 7 · 10 − 68 = 2. A loss of three or more alone costs at least four. Hence the minimum degree is at least six.

### 956   Near and far from a six

Suppose d(x) = 6. Write N for its six neighbors. The loss on N is L(x) = e(x). Each vertex at distance two contributes its loss at least once to the load on N beyond the two units already seen at x. Thus the loss at distance two is at most the expense on N.

Let F consist of the remaining vertices of positive loss, outside the closed neighborhood and without a common neighbor with x. Adjoining N gives independence cap two on F. Thus |F| ≤ 5. If F has an isolate, removing it leaves cap one, so |F| ≤ 3. There are at most two isolates. Hence |F| plus the number of isolates is at most five.

A nonisolated six in F sees positive loss and pays at least one unit of expense. Thus the loss on F is at most five plus its expense. Together these bounds give total loss at most 2 + 5 + 2 = 9, a contradiction. Every degree is seven or eight.

---
# One short row

## An upper bound that counts every unused unit

### 957   Nine possible profiles

In the 131-edge endpoint under §§955–956, no vertex can have more than two marks. Write t,p,s for the numbers of blanks, private vertices and incidences. Counting labels gives s + 2t + p = 68. This leaves nine of the 22 profiles in §863. Five have s = 40 or 41, with t = 2,3,4 at 40 and t = 2,3 at 41.

Each of these five has a row a of length six because all lengths are at least six and the sum is below 42. Write i(x) for label size and put w(x) = 9 − d(x) − i(x). These weights are nonnegative and total 44 − s. They include one at each blank before counting any spare units.

### 958   Adding the overlaps

For each other mark b, write M for the links between its row and a and z for their overlap. The sum of M counts the label sizes on neighbors of row members, with multiplicity. The sum of z counts the label sizes on the row itself, less six.

Add the weights w on the row and all those neighbors. This adds at least 44 − s because every vertex missing mark a has a neighbor in the row by the layer test. At each vertex i + w = 1 + q. Thus each row member x and its neighbors contribute

> 1 + q(x) + d(x) + L(x) = 9 + L(x).

Section 955 bounds the sum of loads on the row by fourteen. Deducting six for the overlap count gives

> Σ(M + z) + 44 − s ≤ 6 · 9 + 14 − 6 = 62.

---
## Choosing the row and comparing its five pairs

### 959   Avoiding the spare units

Let k(a) sum w on row a. Doubles have degree seven and w = 0, so the six values of k total at most B = 44 − s − t. Choose a row of length six with k = k(a) least. If k is positive, every other row has length plus charge at least seven. Hence s + B ≥ 41 + k. This forces t = 2 and k = 1. At s = 41 all other lengths are then seven.

A pair through a with second length j gives order n = 32 − j + z between 24 and 28. Let f be the following gain over 9n − 160. At orders 26,27,28 use 2,1,1. At orders 24 and 25 use

| s | t | Gains at 24 and 25 |
| 40 | 3 or 4 | 0 and 1 |
| 40 | 2 | 2 and 2 |
| 41 | 3 | 2 and 2 |
| 41 | 2 | 3 and 3 |

The first line follows from the ordinary pair bounds. The others use §§872, 876 and 934–935. At order 26 the pair touches a six.

### 960   A strict comparison

The restoration has at most 131 + s − 9(38 − n) + M + k + k(b) edges by §192. Thus 51 + f ≤ s + M + k + k(b). Adding z and using §958 gives

> 255 + Σ(f + z) ≤ 6s + 18 + B + 4k.

In the first line of §959 we have f + z ≥ 8 − j, totaling at least six. In the middle lines each term is at least two. In the last line each term is at least (j − 2)/2 and at least three if j ≥ 7. These bounds contradict the display in all five profiles.

---
## Returning to the four larger profiles

### 961   Which rows receive the two units?

In a remaining profile repeat §958 at every six-entry row a, retaining only the expense on that row. Thus Σ(M + z) ≤ 16 + s + e(row a). Use the actual spare position and the prices at 24 and 25 of §§934–935, applicable also with fewer blanks. Try every way of placing both expense units. Both lie on low vertices or both on high vertices since the low degree sum within T is even.

Enumerating labels under mark permutations, including a spare position when needed, gives the following counts. The last two numbers on each line use the indicated prices on a restoration of order 26.

| Blanks | Private, incidences | Orbits at start, then 76 and 77 |
| 0 | 24, 44 | 7, 7, 7 |
| 1 | 23, 43 | 23, 23, 23 |
| 1 | 24, 42 | 48, 34, 11 |
| 2 | 22, 42 | 111, 26, 10 |

### 962   Verification boundary

The last price is used only through a six by §954. The four profiles remain open. Of 189 inventories up to permutation, 51 pass these necessary conditions under the stated coverage and cut assumptions.

The finite calculations are external. The new Lean proofs and isolated applications have no kernel build or axiom audit. The full copy, bridge, contact and endpoint chains remain unverified. Section 843 is unchanged. All four tests in §169 and general Erdős #151 remain open.

---
# The minimum at 27 vertices

## A line of slope twelve at cap seven

### 963   Seven possible deletions

Take a triangle-free graph H on 27 vertices with independence cap seven. Start at 84 edges by §§574–575 under the earlier coverage assumptions. Suppose there are exactly 84. For degree d let c count the edges remaining on deleting the closed neighborhood. The mean of 2c + 2d² − 12d is 15 · 168 / 27 by §22. Some value is below 94.

Every neighborhood is independent, so d ≤ 7 and c ≥ 84 − 7d. This already excludes d ≤ 4 at the selected vertex. At degrees 5,6,7 the respective lower bounds on c are 51,44,37. Thus the remaining order q and count c belong to the following seven cases.

| Order | Counts | Tables respectively | Lists |
| 19 | 37, 38, 39 | 11, 417, 10,447 | 0 |
| 20 | 44, 45, 46 | 15, 479, 10,119 | 0 |
| 21 | 51 | 4 | 0 |

### 964   The exact budget

The d neighbors of the root give independent rows on the table with 84 − c − d entries in total. Repetitions are allowed. For each j from one to d, no independent set of size 8 − j may miss j of the rows. Conversely these tests suffice since an independent set using the root takes at most six more vertices.

The 21,492 numbered inputs give no exact list, even before comparison with other roots. The same answer results on first discarding tables admitting no list of enlarged maximal rows at any budget. Subject to the stated covers the floor rises to 85.

---
## A witness and a restriction on four marks

### 965   Eight selected cases at 85

Increase the budget by one in §964 and include the 70 tables at 21/52. No minimum condition is imposed. Exactly eight lists occur at each of 20/45, 20/46 and 21/52. All other cases give zero. Among 75,192 independent quadruples on these outputs, counted with multiplicity, every one leaves at least three blanks. These eight cases need not cover all graphs at 85.

For example take table 99 at 20/45, numbering from zero as in cores109.py. Adjoin the six independent rows with integer masks

> 524372, 5387, 131635, 25621, 196834, 266692.

Add the root adjacent just to these six vertices. Direct counting gives 1, 27, 266, 1,257, 3,133, 4,195, 2,833 and 750 independent sets in sizes zero through seven and none larger. This triangle-free graph has 85 edges.

### 966   Loss on the doubles

At 85 let four independent marks of degree seven leave t ≤ 2 blanks. Put w = 7 − d and let r count marked neighbors. Write R for the sum of w where r = 2 outside the marks. The minimum degree is four by §95. For degrees four through seven the respective floors on c are now 61,53,47,40 by §§733 and 965. Thus the loss on the neighbors of any unmarked vertex is c + 7d − 85 ≥ 4 − [d = 5].

Reverse the count over the 23 unmarked vertices. Marks pay nothing. For 0 ≤ r ≤ d ≤ 7 we have

> (d − r)w + [d = 5] + [r = 2]w ≤ 5w + [r = 0].

The total loss is 19. Summing gives 92 + R ≤ 95 + t.

---
# Nine fewer inventories at 131

## Using the full cost of a linked pair

### 967   One blank and a spare

Apply §961 at (t,p,s) = (1,24,42). A spare on the blank is impossible. It would have degree seven, need a neighbor in each of six full groups and also need two low neighbors. All other lows would be doubles. This removes three orbits.

Let two rows of length six share a double. Their union U has size eleven. The restoration has 27 vertices with six distinct double labels on four full groups, so all four marks have degree seven. Suppose it has 85 edges. The six surviving doubles have loss R equal to their contacts with U less twelve, since each regains two marks.

Correction. Let L and H be the low and high parts of U. Write i for the edges inside L, j for those from L to H and h for contacts of U with a surviving spare. Summing loads on U gives

> 22 + e(U) = 12 + R + 2i + j + h.

The original calculation omitted j. A deleted high vertex counts each of its low neighbors in its load. The bound R ≤ 4 from §966 therefore does not give the claimed contradiction by those deductions. Sections 979–982 instead exclude the entire configuration at 85 by deleting its blank.

### 968   The simultaneous test

In §961 use gain two at 27. Raise it to three when the single blank, six distinct pairs and four full groups of §982 occur. Of the nine new exclusions, three come from the blank, three from the floor 85 at two blanks and three from the corrected price 86. Split survivors according as there is no six, there are sixes but none linked, or there is a linked pair. Sections 983–984 give a direct count.

| Blanks | p, s | Passing at §961 | Final split |
| 0 | 24, 44 | 7 | 3, 4, 0 |
| 1 | 23, 43 | 23 | 4, 18, 1 |
| 1 | 24, 42 | 11 | 2, 3, 0 |
| 2 | 22, 42 | 10 | 7, 0, 0 |

---
# A different route at 132 edges

## Avoiding the order-25 tables with 67 edges

### 969   A good six must meet a six

Use §714 at (2,24,40). For a good six a the five unions have total size 62, each between eleven and thirteen. At orders 25,26,27 use floors 67,77,84 by §§729, 954 and 574–575. The link prices are 12,13,11. Sections 714–715 give an upper bound of 53 + f, where f sums the internal degrees of the two doubles on a among all doubles.

If no partner of a is a six, the orders must be 25,25,26,26,26. Each double on a is disjoint in its labels from at most four others, since at least three use its other mark. This gives 63 ≤ 53 + 8, impossible.

A six cannot have two partners of length six by §731. With two eights, every good six already uses both as partners. With one eight there are three sixes, and with none there are two. The links among sixes form a matching. Since at least two good sixes need links, some two good sixes are linked. Of 2,625 labelled inventories, 2,265 fail the first test and 360 reach this case.

### 970   The shared double

Use a,b and the notation of §§731–732. Through each of them the orders are 25,25,25,26,27. Put 84 + p for the edge count at 27. Then M(a,b) = 11 + p. The nine-pair lower bound in §732 rises to

> 2(3 · 12 + 13) + 11 + p = 109 + p.

Thus B + 2k + p ≤ 8 + t + g. Disjoint labels on the five surviving doubles C form a matching of possible edges. The common double z cannot meet both ends of any edge. Hence t + k ≤ 5 and B + 3k + p ≤ 14.

---
## The five doubles cannot fit

### 971   A minimum degree sum

Let D = 10 + B + 2k be the degree sum on C in the 27-vertex restoration. Two doubles sharing a mark are nonadjacent. Deleting both closed neighborhoods leaves at most seventeen vertices at cap five. Since their common mark was deleted only once, their degrees sum to at least nine.

Each double shares a mark with at least three others. At a double of minimum degree d on C, we obtain

> D ≥ max(5d, 2d + 3(9 − d)) ≥ 23.

In particular k + p ≤ 1 by §970. Use §964 to get p ≥ 1. Hence k = 0 and B ≤ 13.

### 972   Omitting one of the five

Put O equal to the sixteen remaining private vertices and the two blanks. Omit any one double from C. The other four are independent. The vertices of O they miss, together with the omitted double, have cap three and hence number at most eight. Thus each four sees at least eleven vertices of O.

Each edge from C to O is counted in four of the five choices. We obtain 4B ≥ 55, contradicting B ≤ 13. This argument needs no enumeration of placements at 25 vertices and 67 edges. It uses the earlier marked prices at 25 and 26 and the seven exclusions at 27/84.

The next argument retains only the previous floor 84 at 27. It uses the cap-five order bound and counts sets with a unique neighbor.

---
# Keeping the previous floor

## Counting contacts at two below the cap

### 973   A partition by sole neighbors

Take disjoint C,O with C independent of size m and cap m + 2 on their union. Let F be the f vertices of O missing C. Group the vertices with a unique neighbor in C according to that neighbor. Write U for one group and u for the total size of all groups. If B counts edges between C and O then

> 2|O| ≤ 2f + u + B.

Adjoining C shows that F has cap two, so f ≤ 5. Omitting one member of C shows that F with its group U has cap three. Each U is independent by triangle freedom, so |U| ≤ 3. A pair in U misses at most two vertices of F. A triple in U receives at least 2f − 3 edges from F by the maximum independent set inequality. Consequently the total number of edges from F to the groups is at least 3u − 4m at f = 4 and 4u − 5m at f = 5.

### 974   Seventeen vertices

At cap five on seventeen vertices, degree below four must be three. Its deletion leaves thirteen vertices O of cap four, each of degree four there since cap three permits at most eight. They see at most one of the three deleted neighbors C. Thus f + u = 13 and f is four or five.

At f = 4 the groups require at least fifteen edges from F. At f = 5 they require seventeen. But the minimum internal edge counts two and five in F leave room for only twelve and ten respectively. This proves minimum degree four. In particular two fours at order 22 and cap six cannot share a neighbor. Deleting one leaves the other at degree at most three among seventeen.

---
## The two possibilities for internal edges

### 975   If the doubles are independent

Return to §971 with p ≥ 0. For k = 0 we have B ≤ 14. Apply §973 with m = 5 and |O| = 18. Each private vertex sees its mark and so has degree at most six within O. Each blank had degree eight and met both deleted private groups by §35. Thus the same upper bound holds for it.

Since u ≤ 15 we have f ≥ 4. At f = 4 we need u ≥ 14, hence at least 22 edges from F to the groups. At f = 5 we need u ≥ 12, hence at least 23 edges. In both cases the degree budget left after internal edges is at most twenty.

### 976   If two doubles are adjacent

Now k = 1 and D = 23. Equality in §971 requires degrees 4,4,5,5,5. We have B = 11. Omitting either endpoint of the edge leaves an independent four. These four must meet at least ten vertices of O by cap three on the missed vertices. Thus either endpoint has at most one neighbor in O. With its two marks and the other endpoint it has degree four.

Delete one such endpoint and its neighbors. This leaves 22 vertices at cap six and minimum degree four by the cap-five order bound. The three surviving doubles each lose a mark, since the unique disjoint label was at the other endpoint. They now have degree four. Two must share one of the two remaining marks, contradicting §974.

This proves the same exclusion as §972 with the original 84-edge input. A separate loss calculation in the supplement uses the four tables at 21/51 and the minimum degree on the tight 22/60 table.

---
# Two layouts for the short contact test

## The cut alone and the six required rows

### 977   Passing the first nine gap cases

Return to §255. Four independent centers of degree seven on the cut of order 26 have six pair vertices, one per pair. Every remaining vertex sees just one center. Thus each center has four private neighbors. Replay the nine gap cases through 79 edges. The eighteen outputs are relabellings of just two graphs. Verify the permutations on every adjacency mask.

In each graph a maximal independent row misses at least one of the 539 independent sevens. Two rows are compatible if no seven misses both. Thus repetitions are impossible. Count unordered families in increasing index order.

| Copies | Rows | Pairs, triples, fours | Fives |
| 10 | 546 | 26,348, 58,426, 8,738 | 31 |
| 8 | 544 | 26,032, 54,013, 8,688 | 7 |

There is no compatible six. The seven neighbors of the deleted root would supply six such rows even after dropping one and enlarging the rest. At 80 edges the special test of §255 again has no survivor. Neither calculation uses the ambient edge count.

### 978   Verification boundary

The two layouts, the special exclusion and the row decisions are external. The 131-edge tests retain 42 of 189 inventories in all four profiles. The arguments at 132 still depend on the stated cut bounds and covers. The new Lean sources have no fresh build or axiom audit. The full chains, all four formal tests of §169 and general Erdős #151 remain open. The results in §843 are unchanged.

---
# One pocket cover for two deletions

## Independent sevens missed by a row

### 979   Integer prices at 79 edges

In §977 give nonnegative integer weights to independent sevens. Charge each row the weight of all sevens it misses. Enlarging an independent row to a maximal one can only decrease its charge. In a compatible family no seven is charged twice. Thus if the least charge is b and total weight is W, the number of rows is at most W/b for b positive.

For the two layouts, in order, the lists in RamseyContact110 give

| Layout | Priced sets | Total, minimum, seven times minimum |
| First | 23 | 118, 17, 119 |
| Second | 19 | 55, 8, 56 |

Both exclude seven rows. The minima occur on 71 and 67 maximal rows respectively. A second check takes all 10,048 independent subsets on each graph. Every row misses a seven, a fact we shall also use without any compatibility assumption.

### 980   Including every cut at 80

Keep the centers, pairs and private groups of §977. At 80 edges allow all contacts of the private vertices. If k of the three possible edges on complementary pairs occur, the four gaps of §254 sum to 8 − 2k. At positive k the ordinary nine prefixes suffice, budgeting one extra edge at completion. At k = 0 use all fifteen prefixes with the tie rule of §255.

There are 133,765 joins in the first part and 746,781 in the second. After triangle, degree and independence tests the numbers of records for k = 0,1,2,3 are 205,76,0,0. They give 31 layouts up to unrestricted graph isomorphism. The supplement details the checks.

---
## One blank in a graph of order 27

### 981   Ruling out degree four

Use §966 with four full groups of four private vertices, all six distinct pair labels and a single blank z. Suppose z has degree four. With the notation of §966, each unmarked vertex satisfies

> 2((d − r)w + [d = 5]) + 3[r = 0] ≤ 9w + [r = 1].

For r = 0 use d = 4. For r = 1 equality requires d = 6. At larger r drop the last term on either side and compare at degrees up to seven. Sum over the 23 unmarked vertices, reversing the loads. The lower and upper totals coincide.

> 2 · 23 · 4 + 3 = 187 = 9 · 19 + 16.

Thus every private vertex has degree six and load four. The blank must meet every private group, since otherwise that group, z and the three unused marks are an independent eight. A private neighbor of z also meets every other group by §253. Even two such contacts give load at least 3 + 2, a contradiction.

### 982   The marked price is 86

At 85 edges delete z alone. By §981 and the minimum degree four there remain at most 80 edges. Every maximal row on each of the 31 layouts of §980 misses a seven. Among the 15,856 maximal rows the largest compatible family on any one layout has size five, attained on 23 layouts. The other eight have maximum four.

Together with §979 this excludes even a single new vertex preserving triangle freedom and cap seven. Its neighbors form an independent row, and a missed seven could be enlarged by that vertex. Hence the price is at least 86 under §§963–966 and the pocket enumeration. The same 33 layouts exclude seven neighbors of a deleted root at cap eight.

---
# Counting the short rows directly

## Forty-two incidences at 131 edges

### 983   What a partner costs

Assume §§955–957 and s = 42. Let a be a six-entry row with k(a) = 0 in §959. Each other row b has length j and overlap z with a. Here a partner means z > 0. The restored order is n = 32 − j + z. At n = 24 through 28 take prices 59,68,77,85,93 as in §968. These give gains f = 3,3,3,2,1 over 9n − 160.

Charge b one unit if z is positive and either there is only one blank or j exceeds six. Then f + z is at least three plus this charge. Indeed, at n = 27 a charged partner of length at least seven has z ≥ 2. At 28 it has z ≥ 3. With one blank all groups are full, so z ≤ 1. Order 27 then requires a linked six. Removing the three incident doubles leaves all six pairs on the other four marks. Section 982 raises f to three.

If c counts charged partners, §960 now gives Σ(M + z) + Σ k(b) ≥ 60 + c over the other marks. The two sums are bounded by 58 + e(row a) and 2 − t respectively. Thus

> e(row a) ≥ t + c.

### 984   Every six spends a spare

A six has at least two distinct partners by §35. At t = 1 both are charged, exceeding the total expense two. At t = 2 no spare is available anywhere. A six must spend two expense units and can have only sixes as partners. Three such rows would spend at least six units even though each unit belongs to at most two rows. This proves the claim. Consequently the number of sixes is at most 2 − t.

---
## The inventories and the graph on six marks

### 985   Counting from the original list

At (1,24,42) discard the eleven spare-on-blank inventories by §967. Of the other 37, exactly 32 have a six outside the unique row with the spare. Two survivors have only sevens. Three have one six, one eight and four sevens. At (2,22,42) discard the 104 inventories containing a six. All seven survivors have only sevens.

The other two profiles retain 7 and 23 respectively. Thus we recover 42 of 189 directly under the same bounds, without placing the two expense units. The counts concern label inventories up to permutation. They leave open whether any such graph occurs.

### 986   Extracting the linked good pair at 132

Use a simple graph on the six marks, joining the ends of each double. It has eight edges and degrees p between two and four. A row has length 4 + p. A good six is adjacent to every eight. There are at least two good sixes by §714.

For a good six a the order through b is 28 + [ab] − p(b). Unless b is an adjacent six, the three prices of §969 give

> M(a,b) + p(b) ≥ 15 + [ab].

Indeed at adjacency the degrees of b are three or four, otherwise two or three. With no adjacent six, summing gives 75 + 2 − 14 = 63 as a lower bound on the five prices. The upper bound in §969 is 61. This forces a six partner.

---
# The nine prices at 132 edges

## A strict degree sum on the five doubles

### 987   Two sides and one common price

Any three sixes span at most one edge. With two or more they account for at most four edges including those leaving the three, and the other marks span at most three. Take two good sixes and their six partners. If neither partner is good, some eight exists. There can be only one since a good six already meets a six. The eight misses at most one mark, so both partners would be that same mark, contradicting the preceding bound.

Take a linked pair of good sixes. For each, its four other partners in the price sum contribute at least 60 + 1 − 12 = 49 by §986, since only one of the four is adjacent. The common price is at least eleven. The nine prices therefore total at least 109.

### 988   Raising 23 to 24 before counting edges

Take the five doubles C of §971. If their degree sum is 23 then the minimum degree is four and three doubles sharing a mark with that minimum have degree five. Delete the minimum and its neighbors. These three survive on 22 vertices at cap six. Each loses a mark and has degree at least four by the cap-five order bound. They are three fours, each seeing one of the two surviving marks. This contradicts §974. Hence D ≥ 24.

Thus B + 2k ≥ 14. In §732 if t = 5 all of C is independent, so §975 gives B ≥ 15. Always B + 2k ≥ 10 + t. Using r + l + t + B + 2k = 35 in the nine-price upper bound of §732 gives at most 92 + 35 − 10 + 1 − 10 = 108. This contradicts §987 while retaining the order-27 floor 84.

---
# Two budgets on the same tables

## Enlarging eight rows on 25 vertices with 68 edges

### 989   A catalogue obtained by deletion

At a degree-eight root with 68 edges left, the eight independent rows on the cut have at most 55 entries through 131 edges. At 130 the allowance is 54. For both, an enlarged list suffices if its forced entries already support the reference copy or if it needs at least 56 entries.

Start from the reference graph of 129 edges. Add a matching of up to three edges among the thirteen allowed pairs of sevens. Include the two examples of §925. At each eligible root take the induced cut of order 25 with 68 edges. The distinct layouts accumulate as follows.

| Source | Cuts | Cumulative layouts |
| Base | 12 | 2 |
| Add one | 120 | 11 |
| Add two | 420 | 29 |
| Add three | 348 | 29 |
| §925 | 8 | 31 |

This is a reverse search. Coverage of arbitrary forward inputs is still needed.

### 990   Removing rows that cannot occur

Among the 18,875 maximal rows the independent sevens number 18,564. Every row misses some seven. Repeatedly take a row whose remaining compatible partners can be covered by at most six sevens, each covering the partners it misses. No compatible eight can use that row. Its seven partners would have to use distinct covering sets.

This removes 18,319 rows. The 556 left give 92 compatible lists of eight. A second search on the complete lists of maximal rows gives exactly the same families.

---
## Testing the forced entries

### 991   Support or excess cost

For each of the 92 lists and every independent set I in its table, add the size of I to the number of rows missing I. If this exceeds eight reject the list. At equality every row meeting I in one vertex must retain that vertex. Otherwise I and the rows now missing it give nine independent vertices.

Thirty lists fail. The forced entries in the others number 53,54,55,56 with respective frequencies 12,28,18,4. In the first three classes the graph with just the forced entries already carries all 129 reference edges under an explicit permutation. The four lists of cost 56 come from two layouts. They cost too much through 131. The obstruction to an unrestricted test at 132 in §925 persists.

### 992   Verification boundary

These are external checks and conditional reductions. The numbered pocket cover, the marked floors, the linked-cut inequalities on the actual restoration and the forward copy stages still need Lean proofs. The four profiles at 131 remain open. No new Lean build or axiom audit has run. The order-free result of §843 is unchanged. The four formal tests of §169 and general Erdős #151 remain open.

---
# A blank of degree four

## A second way to obtain the price 86

### 993   Two matchings on each pair

Consider a triangle-free graph of order 27 and cap seven. Deleting a vertex z leaves a cut as in §977. Assume z misses the four marks. Call its neighbors selected. Every private group has a selected member. Otherwise its four vertices, z and the other three marks give an independent eight.

At degree four there is one selected vertex per group and no selected double. Keep the full matching of §253 on each pair of groups. The two remaining threes must also have a perfect matching. Otherwise an independent four there joins z, the corresponding double and the two unused marks. Thus each relation has at least five edges. A matching of size four alone loses two edges on deleting the nonadjacent selected vertices.

### 994   A triple with small gap

Suppose there are 85 edges. On deleting z there are 81. The four gaps of §254 sum to 10 − 2k with k edges between doubles. On each triple test cap six and, after removing the three selected vertices, cap five. A free six after removal joins z and the omitted mark.

Name the selected vertex zero in each group. Normalize the matchings of size three on AB, AC and AD to the identity. No such choice is made on BC, BD or CD.

---
## Joining just the private relations

### 995   A gap of at least two

Represent a relation by a four by four matrix with entry zero at the selected pair. Require both matchings. At sizes five through ten the counts are

| Size | All | Normalized |
| 5 | 18 | 3 |
| 6 | 216 | 36 |
| 7 | 1035 | 180 |
| 8 | 2358 | 468 |
| 9 | 3021 | 721 |
| 10 | 2403 | 714 |

For gap at most two, x + 2y ≤ 26 and y ≥ 4 give x ≤ 18. On ABC with AB and AC normalized there are 18, 270, 1566 and 4290 triangle-free choices at x = 15,16,17,18 respectively. Insert the three nonempty contact masks of §253 and apply §994. All 108 successes have x = 16 and y = 5. Forgetting the masks leaves 36 triples on 15 choices of AB.

### 996   Why twelve is too much

All gaps are at least two. Two must equal two. Name those triples ABC and ABD. Each remaining gap is at most four, so x ≤ 20 and each relation has size at most ten. Joining on AB gives 120 unordered pairs with repetition. Trying CD and excluding triangles gives 378 choices. Of these, 66 admit both remaining triples under §994. Both gaps must then equal four. The total is twelve, impossible.

Thus degree four fails at 85. At lower edge counts or higher degree the cut has at most 80 edges. Sections 979–982 exclude even one new vertex there. This gives 86 without §966.

---
# Local tests in place of the cover

## An alternative under the degree bounds of §966

### 997   The price of a selection

Return to 85 with d selected vertices, b(i) of them private in group i. Let C be the selected doubles. With R as in §966 the doubles send 30 − R − 2k − |C| edges to private vertices. The six private edge counts X(i,j) therefore sum to 27 + R + k − Σ b(i).

Each X is at least four. Require five if b(i) = b(j) = 1 and ij is absent from C, by §993. On each triple the gap has the parity of the sum of its three X values. In addition, gap zero requires at least two selected doubles on that triple.

### 998   Testing the last assertion

Use the two normalizations of §254. Through gap zero the 15,158 private graphs at x = 12 through 16 give 4,48,48 records at x = 12,14,16 and none at odd x. All have gap zero. Select at most one of the three doubles and nonempty subsets in each private group, keeping the selection independent. Each of the 19,068 choices misses a free six in the triple. Adjoin z and the omitted mark.

Thus the sum of the four least gaps allowed by §997 cannot exceed 2(9 − d − k).

---
## Spending four units

### 999   The case d = 5

Under §966 write L for neighbor loss. In addition to R and the excesses L + [degree = 5] − 4, charge point costs at degrees four through seven of 4,0,0,1 for z and 6,1,0,0 otherwise. The total is four by reversing loads. Enumerate b in sorted order, C, k, R and X by §§997–998. Only thirteen cases remain. Two have d = 5 and C empty.

With P private fives and q selected fives there are P + R − 1 private sevens and 2 + q − e selected sevens, where e is the excess at z. Thus at most one unselected seven remains. If one remains, all four units are spent. A selected private in its group sees loss two at z and at least one in each other group, a contradiction. With none, five selected privates each need an excess unit.

### 1000   The case d = 6

The other eleven cases have R = 4 and at most one selected double. All loads are four and degrees six or seven. There are two private and two double sevens, two sevens selected. Every selected private needs an unselected seven. If both unselected sevens are doubles their labels must be complementary. Then a selected private seven cannot meet both as required. The supplement gives the remaining capacity test with one unselected private seven. It fails in every case.

---
# Five doubles at 132

## Using both remaining marks

### 1001   Counting the complementary double

In §988 take the least degree d among the five surviving doubles C and let D be their degree sum. If d ≥ 5 then D ≥ 25. Otherwise delete a minimum and its neighbors in the graph of order 27. Of the other doubles, r = 3 or 4 survive. At least three share a mark with the minimum, hence survive and lose at least one neighbor.

The remaining graph has order 26 − d and cap six. Every degree is at least 8 − d by the cap-five order bound. For d ≤ 3 this gives

> D ≥ (5 − r)d + r(8 − d) + 3 ≥ 21 + r.

For d = 4 every survivor sees a remaining mark. Even a complementary double sees both. By §974 at most two survivors can be fours. Thus D ≥ (5 − r)4 + 5r − 2 + 3 = 21 + r.

### 1002   The same comparison with fewer assumptions

Let the shared double meet t members of C. These form an independent set. If t = 5 then r = 4. Hence D ≥ 20 + t in all cases. This gives the upper bound 108 of §988 directly. It requires no degree bounds on the eighteen outsiders of §975. The lower bound 109 still needs the marked prices of §986.

---
# Two choices at 131 edges

## Removing the six marks from the search

### 1003   Roots with equal loads nearby

Assume §§955–956. Ten vertices of Q have degree seven, the others eight. Call the ten low. The load of a vertex is now its number of low neighbors. Every load is at least two and the total is 70. Seek a low vertex such that it and all its neighbors have load two.

A vertex of load j above two rules out at most j + 1 candidates, counting itself. Since j + 1 ≤ 4(j − 2), at most eight are ruled out. At least two roots qualify.

### 1004   Five sevens and two sixes

Delete such a root and its seven neighbors. Two neighbors are low. They and the other five account for 54 edges, leaving 77 on 26 vertices at cap seven. Regard the deleted neighbors as independent rows on these columns. Their lengths are six twice and seven five times.

On adding the row incidences back to the column degrees, seven columns must reach seven and all others eight. Each row hits exactly one low column since it also sees the root. Each column must have at least two low neighbors, counting short rows as well. No mark inventory enters these tests.

---
## A search on 26 columns

### 1005   Fourteen possible minima

In the graph of §1004 let d be a degree and c the edges left on q = 25 − d vertices after deleting that vertex and its neighbors. Minimize

> 2c + 2d² − 10d.

Summing over vertices cancels the squared terms against twice the sums of neighbor degrees. The average is 16 · 154 / 26, below 95. Using the cap-six floors leaves 18/30–33, 19/37–41, 20/44–47 and 21/51 in order/edges notation.

On each supplied core try all lists of d independent rows with 77 − c − d entries. Allow repetitions and check cap seven on every subset of rows. Retain the root when tied for the minimum.

### 1006   Actual rows in the outer test

Enumerate all independent sevens on each retained graph. A pair missing the same seven cannot occur. The rows are distinct by §704. Choose five compatible sevens, using no column of degree seven twice. Degrees after these additions must lie between five and eight.

Try two independent sixes avoiding columns already at eight and meeting every seven missed by any chosen row. They too must be compatible. Test §1004 and check that every j rows leave no common missed independent set of size 9 − j.

---
# Changing the minimizing vertex

## A tie instead of the 18/33 search

### 1007   The cost of a degree other than four or seven

Suppose the minimum in §1005 is 94, attained only at sevens. Write s for half the excess over 94. The sum of s is ten. For each degree d one has

> d [d is neither four nor seven] ≤ 5(d + 3s − 7).

Indeed at degrees four through six we have s ≥ 1 by hypothesis. At seven use s ≥ 0. For d ≤ 3, substitute c ≥ 77 − 7d into s = c + d² − 5d − 47 to get s ≥ 3. The right sides sum to 5(154 + 30 − 182) = 10.

### 1008   The residue of the neighbor sum

At least sixteen vertices have s = 0. Each would have degree seven and c = 33. Its seven neighbors have degrees summing to 77 − 33 = 44. They cannot all be fours and sevens. Such a sum would be one modulo three, whereas 44 is two modulo three.

Thus at least sixteen incidences must be supplied by degrees other than four and seven. Section 1007 gives at most ten. Therefore at minimum 94 we can choose a vertex giving 21/51, 20/47 or 19/41. This does not preclude an additional tie at 18/33.

---
## Eight searches and five remaining cases

### 1009   Counting with multiplicity

Use the supplied cap-six tables of the supplement. Count inner lists before and after the minimum test, then choices of five rows through the first pair restrictions of §1006.

| Core | Lists | Minima | Fives |
| 18/30 | 384 | 384 | 3656436 |
| 18/31 | 1017 | 941 | 2549086 |
| 18/32 | 50975 | 12346 | 1637710 |
| 19/37 | 1515 | 1515 | 123549 |
| 19/38 | 223311 | 223272 | 11659987 |
| 20/44 | 47832 | 47832 | 3797259 |
| 20/45 | 522027 | 444708 | 15703464 |
| 21/51 | 15063 | 0 | 0 |

Only 18/30 and 18/31 reach a compatible pair of sixes, with 276 and 125 choices. All restore the degrees. None hits exactly one low column per row.

### 1010   Scope of the reduction

Given coverage and these external checks, the remaining minima are 19/39–41 and 20/46–47. Excluding them under §1004 would handle all four profiles together under §§955–956. The earlier copy and deletion inputs remain necessary for that application.

At this stage the new Lean sources lacked a fresh build and axiom audit. Section 1020 reports the subsequent checks.

---
# Restoring the four marks at 132 edges

## An upper bound from the two rows

### 1011   Which contacts are counted twice

Take the profile with two blanks, 24 private vertices and eight distinct doubles. Use the graph on the marks in §986. Let a,b be linked good sixes, A,B their rows and z their common double. Put U = A ∪ B and let C be the doubles outside U. Each row contains four private vertices and two doubles. Thus U has size eleven and C has size five.

Write P(i,j) for the number of edges between rows i,j, counting by ends. Let F be the sum of the nine prices touching a or b. Let W count contacts from A and B to the blanks, with both contributions from z. Write e(X,Y) for the sum over X of the degrees into Y.

In summing all prices from A a blank neighbor is missed and a double is counted twice. The row is independent and its degree sum is at most 4 · 8 + 2 · 7 = 46. The same holds for B. With D the set of doubles,

> F + P(a,b) + W ≤ 92 + e(A,D) + e(B,D).

### 1012   The cost of the common double

Let R,S be the doubles in A,B respectively. A misses R and B misses S. Let E count edges between the two private groups. Then

> e(A,S) + e(B,R) + E = P(a,b) + e(R,S).

The last term is at most one. The common vertex z misses both rows. By §66 the contacts from the blanks to the second private group, together with E and the blank degree of z, total at least eight. Each blank also meets the first group. Hence W + E ≥ 10.

---
## The actual graph on 27 vertices

### 1013   Putting the two counts together

Write t for the number of neighbors of z in C. Contacts to C from the two rows total e(U,C) + t. Substitution into §1011 gives the form of §732 needed here,

> F ≤ 92 + 1 − 10 + e(U,C) + t = 83 + e(U,C) + t.

Keep the 23 vertices outside U and restore the four marks other than a,b. These are precisely the surviving labels, since a vertex avoids both rows exactly when its label is contained in those four marks. The layer test gives cap seven on this graph of order 27. The five vertices of C have distinct pairs of mark neighbors.

### 1014   The contradiction with the nine prices

Let J be the sum of degrees on C in this graph. A vertex of C keeps its neighbors outside U and gains its two marks. Adding back its contacts with U gives at most nine, so J + e(U,C) ≤ 45. The t vertices are independent by triangle freedom. The separation argument of §§1001–1002 gives J ≥ 20 + t. It follows that

> e(U,C) + t ≤ 25,     F ≤ 108.

With the marked floors of §986 the row argument of §§986–988 supplies a linked pair with F ≥ 109. Thus neither an abstract linked cut nor an assumed contact bound is needed. For the 132-edge endpoint the remaining local input is at least 67 and 77 edges respectively at orders 25 and 26 when deleting a good six and another row and restoring the other four marks. The order-27 price already follows from the pair test.

---
# Giving preference to a seven

## Fewer cases at minimum 94

### 1015   A weighted count of ties

Return to the 26 columns of §1004. Suppose every adjusted score of §1005 is at least 94. Write w = 2c + 2d² − 10d − 94 for the excess. Its total is 16 · 154 − 26 · 94 = 20. At each column

> d ≤ 5 + w + [d = 6 and w = 0] + 2[d = 7 and w = 0].

Indeed w is even. A positive excess pays for every degree up to seven. Write n₆,n₇ for the numbers of minimizing sixes and sevens at 94. Summing gives

> n₆ + 2n₇ ≥ 154 − 5 · 26 − 20 = 4.

### 1016   Choosing the inner root

If a seven minimizes at 94, take it and use the core 18/33. Otherwise at least four sixes attain 94. Each gives 19/41. This avoids both 20/47 and 21/51. It makes a different choice from §1008.

For a smaller minimum, c ≥ 77 − 7d rules out d ≤ 3. For d = 4,5,6,7 use the respective floors 51,44,37,30 at cap six. Substitution in §1005 leaves exactly the following numerical possibilities.

| Degree | Order | Edges |
| 7 | 18 | 30, 31, 32 |
| 6 | 19 | 37, 38, 39, 40 |
| 5 | 20 | 44, 45, 46 |

---
## Using the seven outer rows

### 1017   Equality with four minimizing sixes

For the actual extension of §1004 we can strengthen four to five when no seven minimizes at 94. Suppose there are exactly four minimizing sixes. Every inequality of §1015 is tight. This leaves twelve fives and four sixes of excess zero, and ten sevens of excess two. Each seven has neighbor degree sum 77 − 34 = 43.

A column missed by every row is a low seven, and conversely. Such columns form a clique since a nonadjacent pair could join all seven rows. Hence there are at most two. The seven low columns have internal degree sum 7 · 7 − 7 = 42, so their numbers of fives and sevens agree. There are only four sixes. Thus exactly two low sevens, two low fives and three low sixes occur.

### 1018   Eight compulsory contacts

Exactly eleven columns occur in just one row, the eight other sevens and three low sixes. At most two can belong to the same row, since three could join the other six rows. At least four rows therefore have two each.

Each missed column must touch a member of every such pair or it could join the pair and the other six rows. The two missed columns are adjacent, so their contacts in a pair are distinct. Choose four pairs. These eight contacts contribute at least 5 · 7 + 3 · 6 = 53 to the two neighbor degree sums. Their mutual edge contributes 14 and the remaining four contacts at least 20. This gives at least 87 against 86. This strengthening is a written argument. The Lean reduction uses four.

---
## Finite checks and conditional conclusions

### 1019   Two checks of the counts

Across 2,625 labelled layouts there are 360 unordered linked good pairs. Check the equality before bounding the edge between the two other doubles, one potential residual edge at a time. It holds in all 160,740 cases. Exactly 1,800 need the extra contribution at z. This checks the coefficients independently of whether a layout can be realized.

### 1020   What the formal proofs use

A fresh isolated Lean build and axiom audit covers 94 modules. At 132 it proves the endpoint conditional on the two local floors of §1014. At 131 it uses the copy implications for 25/67 and 25/68, the 26/76 implication, the three improved cap-six floors of §1016 and exclusions for the selected minima. The one-blank price needs coverage through 80 and the degree-four exclusion.

The full chains remain unverified. The four formal tests of §169 and general Erdős #151 remain open. The order-free result of §843 is unchanged.

---
# Three placements for the 132-edge endpoint

## No residual labels in the remaining tests

### 1021   Keeping the vertex before deletion

Take a triangle-free graph on 33 vertices with cap eight and a vertex v. Remove v and its neighbors. In the remaining graph T seek four independent marks. Of the other vertices exactly two see no mark. For each mark exactly four see just that mark. All the rest see two marks each and give distinct pairs.

It suffices to exclude these three cases.

| Order of T | Edges of T | Degree of v |
| 25 | 66 | 7 |
| 26 | 75 | 6 |
| 26 | 76 | 6 |

Indeed start with the 132-edge profile of §1011 and a good six a. Keep all marks except a and all residual points outside its row. This gives 28 points and five marks, with cap eight by the layer test. Take v to be any of the other marks b. Removing it and its neighbors leaves exactly the points avoiding a and b together with the other four marks. All blanks and the four private points of each remaining mark keep their labels. The doubles that survive keep both marks. This is the required placement.

### 1022   Why these edge counts suffice

The original pair test adds one unit to 9n − 160 at orders n = 25 and 26 because one row has length six. The loss at 26 is zero since the two rows are not both tall. Thus the starting floors are 66 and 75. Excluding the three cases gives 67 and 77. Section 1014 applies.

Lean checks this implication for arbitrary graphs of the indicated form. Sections 729, 936 and 954 supply earlier external evidence for the respective exclusions. Coverage and the three formal exclusions remain open. In particular the last case retains the six neighbors of v available in the ambient graph.

---
# Using the floor already given at a six

## Two remaining placements

### 1023   Discarding the middle row of §1021

The pair inequality used in §1022 is weaker at order 26 than an assumption of the endpoint itself. Keep the separate bound for two marks when the first has a row of length six. If the restoration has order 26, its degree sum is at least 152. This is the sum on the surviving points plus twice their total label size, exactly the mass in §1022.

Thus a failure of the desired floor 77 has mass 152, since mass is even. At order 25 the pair inequality still gives 66. The two cases to exclude are now 25/66 and 26/76. This deduction concerns restorations at the endpoint. It gives no exclusion of 26/75 for arbitrary placements.

### 1024   Count just the incidences

In a placement of §1021 write n for the number of vertices and M for the four marks. Let c(M) be the sum of their degrees in the deletion. Independence of M lets us count at the other end of every edge. Two vertices contribute zero, sixteen contribute one, and every remaining vertex contributes two. Thus

> c(M) = 16 + 2(n − 22) = 2n − 28.

For the exclusion we can forget the graph of order 33. It suffices that in every triangle-free graph of cap seven of the indicated order and size, each independent quadruple with exactly two blanks satisfies c(M) ≥ 2n − 26. This test does not prescribe private groups or require that the pairs be different.

The resulting degree thresholds are 24 at 25/66 and 26 at 26/76. A placement would have just 22 or 24. In particular the six outer rows used at 26/76 in §954 are unnecessary if we keep the marks on the numbered tables.

---
# Locating the marked cuts

## Two lists of possible minima

### 1025   The windows at 66 and 76

Use the score 2c + 2d² − ad at a vertex of degree d leaving c edges after deletion of its closed neighborhood. On n vertices with e edges the sum is (n − a)2e. At 25/66 take a = 8, so some score is below 90. At 26/76 take a = 10 and the threshold is 94. The sums are 2,244 and 2,432 respectively.

For a minimizer use d ≤ 7 and c ≥ e − 7d. Use the cap-six floors at the remaining order n − 1 − d, including 37, 44 and 51 at orders 19, 20 and 21. This leaves the following possibilities, given as order/edges after the inner deletion.

| Cut | Slope | Possibilities |
| 25/66 | 8 | 18/30–32, 19/37–39, 20/44 |
| 26/76 | 10 | 18/30–32, 19/37–40, 20/44–46 |

The first line needs only the first two raised floors. In the second line the list equals that for a strict minimum below 94 at 26/77.

### 1026   Replaying the marked tests

On 21,493 supplied tables at 25/66 the independent quadruples number 56,589,545. None has fewer than three blanks. Exactly 979 have three. Counting by degree sum from 20 to 25 gives 6, 53, 293, 456, 153 and 18.

At 26/76 the two-blank records of §954 all come from 20/44. Restoring those fifteen cores gives 35,748 lists retaining the minimum and fifteen records. Seven have degree sum 26 and eight have 27. The Lean implication at 25/66 takes emptiness as input. At 26/76 the kernel checks all fifteen sums against 26. Coverage by these lists, including emptiness at 25/66, is an input. The count of quadruples and the generation of the records are external.

---
# Deleting a seven at 131 edges

## Finding an eight with a small cut

### 1027   One lost edge at 26/76

In §954 the 256 enlarged restorations have 49 entries. The budget is 131 − 76 − 7 = 48. Forget the root and row order in the enlarged graph on 34 vertices. Renumbering the 256 graphs gives six tables with multiplicities 96, 48, 32, 48, 24 and 8.

Call an eight light here if the degrees of its neighbors sum to at least 63. When an edge disjoint from its closed neighborhood is removed, both its degree and that sum stay fixed. Triangle freedom then gives at most 131 − 63 = 68 edges outside the closed neighborhood.

Allow the lost edge anywhere. Of the 792 choices, 791 admit a light eight with untouched closed neighborhood. In table three, removal of the edge 14–15 makes the following set independent, in the zero-based numbering of the certificate.

> 2, 3, 5, 14, 15, 23, 24, 25, 29

Lean checks both alternatives and their transfer to any numbering. Thus the required implication at 26/76 follows from coverage by single-edge deletions of the six tables.

### 1028   Keeping the graphs at 26/77

Take a triangle-free graph of cap eight with 131 edges on 34 vertices and minimum degree at least seven. At a seven leaving 77 edges the outer rows have total length 47. Five have length seven and two length six. Any two rows together hit every independent seven in the 26 columns, since otherwise those two row vertices extend a missed seven to nine.

Keep every restoration in §1009 that passes the pair and degree tests, before the load test. The 276 and 125 records from 18/30 and 18/31 give 45 numbered graphs after identification. All have a light eight. The minimum cut there is 67 on 160 records and 68 on 241. These counts include 95 records with an independent nine. Lean checks a witness on each of the 45 graphs. No test of quietness is required on these particular tables.

---
# Two improvements at a tie

## The effect of the seven rows

### 1029   A second count at four

For §§1029–1031 impose all the extension conditions of §1004. Suppose the minimum at 26/77 is 94, no seven attains it and just four sixes do. Under the extension equations, §1017 gives two missed columns, both low sevens, and three low sixes. The eleven columns with one row contact consist of these three and eight other sevens.

Fix a missed column x. At most one column private to each row can avoid x. Two such columns are independent since they share that row, so they could join x and the other six row vertices. Thus x sees at least four of the eleven. It sees the other missed column too. The two further contacts cost at least five apiece. If k of its neighbors are low sixes, the neighbor degree sum is at least 7 + 28 − k + 10. The actual sum is 43. Each missed column therefore sees at least two of the three low sixes. They cannot share one since they are adjacent. This proves the strengthening to five in Lean.

### 1030   When five is impossible too

Now suppose neither a four nor a seven attains the minimum 94. Write s = 2c + 2d² before the slope adjustment. Give a vertex credit one if it is a minimizing six, zero otherwise. The slack s + credit − 89 − 11d is nonnegative by §1015. If there are five minimizing sixes, total slack is 4,004 + 5 − 26 · 89 − 11 · 154 = 1.

Degrees below four cost at least two, as does a four without equality. At fives and sevens the slack is even. At a six the slack plus the neighbor degree sum equals 36 whenever the slack is at most one. Thus summing neighbor degrees over all sixes gives an odd number.

This is impossible. Each six has six neighbors. Only the degrees 5, 6 and 7 occur. Modulo two the sum over the sixes equals their internal degree sum, which is even. Hence one can take 18/33, take 21/51, or require at least six minimizing sixes at 19/41. The alternative in §1016 still avoids 21/51.

---
# Contact between two rows

## A bound from the extension itself

### 1031   At least nine columns

Write S for the columns, N for the seven row vertices, D for the two short rows, L for the seven low columns. Take two rows with union U. The remaining five row vertices and S minus U form a graph F of cap six, since an independent seven could join the two omitted rows. The order bound below 24 gives |U| ≥ 8.

Suppose |U| = 8. Then e(F) ≥ 66. There are 77 + 47 = 124 edges before removing the columns and rows. The columns in U have degree sum 64 − |U ∩ L|. Removing them isolates the two selected rows. Hence

> 6 ≤ e(U) + |U ∩ L|.

Each row meets L once. Edges in U run only between the two exclusive parts, each of size at most two. Equality forces two short rows, a complete square between the exclusive parts and two distinct low columns there.

The 18 surviving columns see no short row, hence each has at least two neighbors in L. The five remaining rows each see one. Thus F sends at least 41 directed incidences to L. In reverse, five low columns in F have degree at most six there, and the other two lose at least two of their seven contacts to U. This gives at most 40. The contradiction proves the bound without a separate exclusion at order 23.

### 1032   A cheaper necessary test

Enlarge each row independently to a maximal independent set of S. The resulting seven rows are distinct even by the weaker bound eight. At least five have length seven and all have length at least six. No two miss the same independent seven. Form the graph on maximal rows of lengths six and seven by making this last condition adjacency for distinct rows. It must have a clique of seven with at least five sevens. This is only a necessary test. The search at 18/33 went directly to the actual rows.

---
# Restoring the graph on 26 columns

## Generating the inner rows in reverse

### 1033   A unique completion for counting

Fix a numbered core on q vertices with c edges. We need d = 25 − q inner rows with 77 − c − d entries. For each row scan the vertices in order, adding a vertex whenever possible while keeping independence. The resulting maximal rows may repeat. Enlarging preserves the cap on the whole restoration.

Generate multisets of d maximal rows. A subset of j rows must miss a set of columns of independence number at most 7 − j. This tests all independent sets avoiding the root. A set containing the root has size at most seven by the core bound. For the largest two runs enumerate maximal independent sets by branching on a pivot and its neighbors. Every maximal independent set meets this closed neighborhood. Exclude preceding choices to take each set once.

Delete entries in increasing order of row and then column to reach the budget. Require increasing order of the retained masks within equal completions, allowing equality. On deleting y from a row, recheck the subset bound only for subsets newly missing y and independent sets containing y.

For a proposed completion C of a retained set R, every vertex outside C must have a neighbor in R or among the earlier members of C. This is necessary and sufficient by induction through the scan. The test persists for every intermediate set between R and C. Thus the procedure counts each admissible unordered list of actual rows once. Test the score on these actual rows, retaining ties.

### 1034   The largest core list

At 19/41 use slope seven. The score sum is 12 · 82 = 984, below 19 · 52. With degree at most six use the cap-five floors 11, 15, 20, 25 and 31 at orders 12 to 16 and c ≥ 41 − 6d. A minimizer leaves 13/15–18, 14/20–23 or 15/25–27. Lean checks this window. Within it, generate 13/17 and 13/18 at slope five and 14/23 at slope eight. The resulting 19/41 stream has 1,990,118 distinct numbered graphs. There is no division by automorphisms.

---
# Completing the searches of §1016

## External counts on the supplied cores

### 1035   The other five branches

The table counts the input cores, the actual lists at the exact budget and those retaining the minimum at slope ten. The 19/41 run accepts every tie at the inner root, without requiring three other minimizing sixes.

| Order | Cores | Lists | Minima |
| 18/33 | 8,652 | 945,424 | 426 |
| 19/39 | 10,447 | 1,770,636 | 1,576,888 |
| 19/40 | 172,534 | 6,225,334 | 1,743,116 |
| 19/41 | 1,990,118 | 8,902,730 | 14,728 |
| 20/46 | 10,119 | 2,120,612 | 473,407 |

At 18/33 the direct test reaches 1,478 choices of five rows. At 19/39 eight minima pass §1032 and give 267,168 choices. The other three branches have no clique of the required kind. No pair of sixes completes a choice in any of the five runs. Together the five runs account for 2,191,870 cores and 3,808,565 minima. The only degree-compatible records over all branches of §1016 are the 401 from §1009. This is a calculation with the input lists. Completeness of the lists is a separate question.

### 1036   How the two deletion sizes work together

Start at 131 with the cut floors of the endpoint. If either cut 25/67 or 25/68 implies a copy, the outside case requires every eight to leave at least 69 edges. Assume coverage at 26/76 by the deletions of §1027. Thus every seven must leave at least 77. Sections 955–956 and 1003 now give a seven leaving exactly 77, with every degree at least seven.

Assume the three raised floors of §1025. Section 1016 applies to this cut. Require coverage of the resulting graphs on 34 vertices by the 45 tables of §1028. A light eight then contradicts the floor 69. This proof uses neither the stronger tie counts nor the final row condition of §1004 on the listed graphs.

---
# A common graph for the copy tests

## Reversing containment at cap eight

### 1037   A graph with thirteen extra edges

On the numbered 34 vertices start with the fixed 129-edge graph B of the copy test. Add every missing pair with no common neighbor in B, giving a graph U with 142 edges. Triangle freedom is imposed on the graph being tested. It need not be imposed on U.

If a triangle-free graph contains B it lies inside U in the same numbering. For the converse, the certificate gives for each edge of B a set of nine vertices independent in U with that edge removed. A spanning subgraph of U of cap eight therefore contains every edge of B. Lean checks the 129 witnesses and the common neighbors for the excluded pairs.

### 1038   Enlarge only the rows

Take a triangle-free graph of cap eight with 129 to 131 edges on 34 vertices. Suppose deleting an eight and its neighborhood leaves 25 vertices with 67 or 68 edges. Fix the neighborhood and the graph on the 25 columns. Extend to a maximal triangle-free graph with these data. Only edges between the eight rows and the columns can be added.

This preserves the cap. Each row has length at most seven so the result has at most 132 edges. If it has 132, removing any one added edge still leaves a supergraph of the original and hence preserves the cap. It suffices to enclose in U the maximal restorations with at least 129 edges, except those at 132 for which every edge deletion creates an independent nine.

This supplies the copy implication in §1036. It also suffices at the two smaller budgets in the sparse test. At 129 its census gives at least four cuts at 25/67. At 130, if no such cut occurs, the assumed floors and parity give the floor 68 at eights. The count at that floor gives at least six cuts at 25/68. Either case supplies a copy.

---
# Two finite families

## The remaining numbering conditions

### 1039   Restoring the control layouts

Use the earlier layouts obtained by deleting an eight from known graphs. Count packs of eight maximal rows passing the pair test. Reject a pack if some subset of rows violates the independent-set bound.

| Cut | Layouts | Packs, rejected, inside U, exceptional |
| 25/67 | 5 | 9, 1, 8, 0 |
| 25/68 | 31 | 92, 30, 58, 4 |

The images in U give seven and 32 distinct tables, respectively. The four other survivors are copies of the two exceptional graphs at 132 edges in §925. For these two tables check 264 independent nines, one per edge deletion. Thus numbering every maximal restoration of §1038 by the 39 enclosed tables or, at 132, by one of the exceptional tables would suffice. The calculation starting from known graphs cannot establish this forward coverage.

### 1040   Integer prices at 80 edges

For the pocket test assign integer weights to independent sevens on the columns. Charge a row the sum of weights on the sevens it misses. Extending a row to a maximal independent set can only lower the charge. Two rows in a restoration cannot miss the same seven. Thus if each maximal row pays at least b and the total weight is below 7b, no seven rows can occur.

Keep the two previous lists at 79 edges. On the 31 tables at 80 the new weights have 957 positive entries of total weight 1,035. The values of b are 3, 4, 5 and 6 on one, eight, thirteen and nine tables respectively. The external check enumerates 300,457 independent sets, including the empty sets, with 15,856 maximal rows. The formal implication checks the strict total bounds. It needs the numbering of the cuts through 80 and the validity and row comparisons for these prices.

---
# What the calculations establish

## Scope of the certificates

### 1041   A single conditional implication

The isolated Lean replay checks 115 modules. The axiom audit covers 3,355 constants. It includes the following joint implication with the original four tests as conclusions.

Assume the three cap-six floors of §1025, the pocket numbering and price checks of §1040, coverage of the maximal restorations as in §1039, coverage at 26/76 and 26/77 as in §§1027–1028 and coverage for both marked lists of §1026. Then the short contact test, the sparse test and both endpoint tests hold.

The two uses of 26/76 have different inputs. At 132 the placement keeps four marks on the columns and the degree sum is enough. At 131 there are no marks in the search. The test keeps the seven outer rows and produces a cut at an eight. Both use the same range for the minimizing vertex.

### 1042   Remaining proof obligations

The kernel checks on the numbered graphs transfer the listed witnesses to arbitrary numberings. They give no enumeration theorem. In particular, the empty list at 25/66 requires a proof excluding every two-blank record. The searches of §§1033–1035 exhaust their input streams externally. They do not by themselves prove the coverage hypotheses.

The full generated copy proof and the original bridge, contact and endpoint chains remain unverified. The four formal tests of §169 and general Erdős #151 remain open. The order-free result of §843 is unchanged.

---
# The three cap-six floors

## Paying for missing sets as well as row lengths

### 1043   A single inequality for four extensions

The floors in §1025 can be supplied unconditionally. Use the tight inner graphs at 14/20 and 15/25. Here and below n/e gives the order and edge count. For a root of degree d each neighbor gives an independent row X on the remaining graph. The lengths of the rows sum to t, the number of edges left after accounting for the cut and the d edges at the root.

Assign a nonnegative integer weight w(J) to each of a selection of independent sets J of the cut. Suppose every independent row X has charge at least b, where its charge is c times its length plus the weight of the sets it misses. A set J can be missed by at most 6 − |J| rows. Otherwise those neighbors of the root together with J are independent of size at least seven. Put A = Σ (6 − |J|) w(J). Thus db ≤ ct + A, even with repetitions.

### 1044   The two lists

At 14/20 use c = 57 and b = 342. There are four triples of total weight 36 and 58 fives of total weight 570, giving A = 678. At 15/25 use c = 11 and b = 76. The 62 fives give A = 146. The minima are attained on 96 of 495 rows and 100 of 573 rows, respectively.

| Order | Cut | d and t | db − ct − A |
| 19/36 | 14/20 | 4 and 12 | 6 |
| 20/43 | 14/20 | 5 and 18 | 6 |
| 20/43 | 15/25 | 4 and 14 | 4 |
| 21/50 | 15/25 | 5 and 20 | 14 |

The earlier floor witnesses force one of these cases if a bound fails. The tight graph numberings and the two integer lists therefore prove the bounds 37, 44 and 51 at orders 19, 20 and 21.

---
# Prices on all pocket rows

## A binary proof of the minimum charge

### 1045   Branching on an available column

Consider the charge of §1040, which uses only misses. Keep a set U of columns containing the unknown independent row X. Initially all columns are available. When the weight missed by U is at least b, stop. Every subset misses at least as much. In particular there is no need to make U independent.

Otherwise choose a column i in U. If X omits i it is contained in U without i. If it contains i it lies in U without the neighbors of i. Check both smaller problems. This proves the bound by induction on the tree. To choose short trees the generator takes a column of largest positive degree in U. Only the two branches and the leaf inequalities enter the proof.

### 1046   Membership and the total price

For each priced seven follow its bits through the original row enumeration. A selected bit must be free when visited. Check the resulting mask and size, and require every column to be selected or adjacent to a selected column. This certifies membership among the maximal independent rows. In the opposite direction symmetry and the absence of loops ensure that every row of the enumeration is independent.

The 33 trees have 8,825 leaves in all, with maximum depth 20. The lists have 999 entries of total weight 1,208. The direct enumeration gives 320,553 independent sets including the empty sets and 16,946 maximal rows. The proof checks each tree on its own table at its own threshold.

For each table the total weight is strictly below 7b. Two row vertices cannot miss the same independent seven at cap eight. Seven rows would therefore cost at least 7b while using each price at most once. The price hypothesis of §1041 is discharged. Contact still requires numbering the relevant cuts through 80 edges.

---
# Forgetting the positions of the marks

## A graph test on two small families

### 1047   Testing every possible four

In a placement the sum of degrees of the four marks is twice the order of the cut minus 28. It is 22 or 24 in the two cases of §1025. Select four pairwise nonadjacent columns in decreasing order, blocking each choice and all its neighbors. The unblocked columns are exactly the blanks. If the degree sum is within the limit, require three unblocked columns. This contradicts the two blanks of the placement.

At 25/66 retain the two tables of §721 on which seven enlarged rows survive. At 26/76 forget the marked positions of the fifteen records. They give eight graph types. Direct counts on one representative of each type give the following totals, including all choices before imposing any blank count.

| Cut | Fours | Within limit and minimum blanks there |
| 25/66 | 5,280 | 4,670 with at least five blanks |
| 26/76 | 22,466 | 19,622 with at least three blanks |

Neither small table at order 25 has any four leaving exactly two blanks. Each representative at order 26 has just one. Its degree sum is 26 or 27.

### 1048   Two possible coverage statements

At 25/66 ask for a numbering by one of the pair only for a cut coming from a cap-eight graph of order 33. At 26/76 ask for one of the eight graphs in the presence of an independent four with two blanks. The minimum windows apply by §1044. Neither numbering must carry specified marks to specified columns.

These are sufficient hypotheses. The incidence proof also works with the original marked hypotheses in §1041. It now needs no separate assumptions about the three floors.

---
# Six row vertices

## Two ways of charging pairs

### 1049   Enlarging a price class at 26/76

Give classes of maximal rows nonnegative weights. A class is usable if any two members, allowing repetition, miss a common independent seven. At most one of six row vertices can then use that class at cap eight. Enlarge each actual row to a maximal row before assigning charges. Any witness missed by the enlarged rows was missed originally. If each maximal row belongs to classes of combined weight at least b, a total weight below 6b is impossible.

On four of the eight graphs in §1047 one can use just the classes missing a fixed seven. On the others this restricted choice fails. Weight the rows so that each fixed seven is missed by weight at most u. If total row weight W exceeds 6u, double counting gives bW at most u times the total class weight, precluding such prices.

| Index | W and u | Enlarged class weight and b |
| 0 | 739 and 123 | 10,451 and 1,742 |
| 1 | 2,043 and 340 | 14,477 and 2,413 |
| 5 | 3,433 and 572 | 1,463 and 244 |
| 9 | 6,853 and 1,142 | 2,117 and 353 |

These external checks use indices starting at zero. The enlarged classes may use a different common seven for each pair.

### 1050   A shared price at 132

The two exceptions of §1039 have a common list of 31 independent eights of total weight 257. Every independent row misses weight at least 43. Two of the six row vertices missing the same eight would give an independent ten. Since 6 · 43 = 258, neither numbered exception can support a successful layer. The trees of §1045 use 3,063 leaves and have depth at most 26.

---
# A common cut at the two endpoints

## Counting eights that leave 69 edges

### 1051   A lower bound without a minimum degree

At 131 edges suppose each seven leaves at least 76 edges and each eight at least 69. For a vertex of degree d write q = 8 − d, and let L be the sum of the deficits q at its neighbors. Deleting the closed neighborhood leaves 131 − 8d + L edges by triangle freedom. Let I be one for an eight leaving exactly 69 edges and zero otherwise.

For an eight we have L ≥ 2, with I = 1 at equality. For a seven we have L ≥ 1. At smaller degrees q(q + 1) ≥ 6. In every case

> 3 + max(0, q(q + 1) − 3) ≤ L + q(q + 1) + I.

We have Σ q = 10 and Σ L = Σ dq. Thus the sum of the first two terms on the right is 90. It follows that there are at least 12 qualifying roots, plus the sum of the maxima on the left. In particular each six adds three and each five adds nine.

### 1052   What happens at 132

Assume the maximal coverage of §1039 and work outside the copy case. An eight leaving 68 edges would give a maximal enlargement in the envelope or a numbered exception. In the first case the original graph lies in the envelope too. In the second case both graphs have 132 edges, so inclusion gives equality. Section 1050 excludes this for a successful layer.

An eight leaves at least 68 edges by the degree bound. In the remaining case it therefore leaves at least 69. The two good rows give 18 eights for which twice the count leaving 68 plus the count leaving 69 is at least four. Hence at least four qualify. The degree budget is exact and no label has size above two, giving minimum degree seven.

---
# Thirty graphs inside the envelope

## A reverse calculation and a forward question

### 1053   Restoring the controls at 25/69

Start with B of §1037. Try matchings of two or three of the thirteen extra edges. Require every eight to leave at least 69 edges, with at least twelve equalities at 131 or four at 132. None of 66 matchings at 131 pass. At 132 the 166 matchings give fourteen successes in six graph types. Their 166 qualifying roots give nineteen distinct cuts up to isomorphism.

On these cuts enumerate eight maximal rows. Two cannot miss the same independent seven. A row missing no seven can repeat twice, but a third occurrence would miss a common six on these tables. The pair test gives 330 lists of total length 55 and 35,051 of length 56. For each independent set of columns add the number of rows missing it to its size and require at most eight.

Exactly 57 lists pass, all of length 56. They give graphs with 133 edges in thirty types inside U. Undoing one cross edge recovers all nineteen cuts and all six input models. This external calculation starts with known copies. At 131 it supplies no examples.

### 1054   A sufficient forward bound

Say a qualifying root is reached if some maximal enlargement of its rows, keeping the root, its neighbors and the induced cut fixed, has one of the thirty numberings. Under §1051 require fewer unreached roots than its lower bound. At 132 with minimum degree seven and every eight leaving at least 69 require fewer than four unreached roots.

Either bound suffices for one reached root. Lean checks the thirty inclusions in U, so the original graph gives a copy by §1037. Thus pocket coverage, §1039 and these new bounds suffice for all four tests.

The isolated replay checks 183 modules and audits 4,273 constants. The three coverage hypotheses remain open. The full generated copy, bridge, contact and endpoint chains remain unverified. General Erdős #151 is open.

---
# Restrictions before joining pockets

## Six pair vertices and sixteen private vertices

### 1055   Counting contacts

In the pocket cut of §253 let P be the six pair vertices and D the sixteen private vertices. Each p in P meets at most four vertices of D. Its private neighbors and its two centers are independent. We can add the complementary pair vertex, since each such private neighbor has its center in the complementary pair.

Suppose P is independent. Write C for the number of edges between P and D and b for the number of private vertices with no neighbor in P. At most two private vertices have the same unique neighbor in P, since they can be added to the five other pair vertices. Hence

> C + 2b ≥ 32 − 12 = 20.

Equality requires two single contacts per pair vertex and all remaining contact counts zero or two. In the contact test also C ≥ 18. If b is positive, adjoin a blank to P. This independent seven sends at least 23 edges to the other fifteen outsiders. The blank sends at most six, and at most five if the boundary is 23.

### 1056   Omitting pairs

Omit a subset R of P leaving an independent complement. Let J be independent in D with all its pair contacts in R. Adjoining the complement gives

> |J| ≤ 1 + |R|.

For all R this is equivalent to cap seven on the outsiders. Given any independent set there, omit exactly the pairs outside it. Through three omissions a violation needs at most five private vertices. We may impose these tests before asking for coverage.

---
# A certificate for each pocket join

## Stopping the enumeration before the independence test

### 1057   The external lists

Use the nine and fifteen gap prefixes of §255. The first search allows at most 79 edges. In the second, at 80, the contact test requires P independent and at least one blank. In both, the edge budget gives at least 76 edges plus the edges in P.

The two searches try 133,765 and 746,781 joins. After the matching, triangle, degree and applicable blank tests, including the choices of pair edges, they supply 12,170 and 47,431 matrices. Grouping by the first failure in §1056 gives the following external counts.

| Limit | Matrices | Failures at 0, 1, 2, 3, 4 omissions | Left |
| 79 | 12,170 | 6,483    2,771    1,017    1,759    122 | 18 |
| 80 | 47,431 | 33,255    7,628    2,446    3,758    344 | 0 |

### 1058   The checked part

Restore the centers. Put adjacency of i and j in bit 26i + j. For each rejected matrix give eight distinct indices. A single intersection with the mask of their ordered pairs checks that all are nonadjacent. Share this mask across matrices. Lean checks 12,152 and 47,431 rejections in 339 and 794 batches.

For the eighteen survivors Lean checks a permutation and every ordered adjacency. Ten go to the first priced graph of §979 and eight to the second. Thus it suffices to number each eligible cut in the two lists before the independence test. Completeness of the joins is still required.

---
# Passing from 34 vertices to 25

## What a maximal extension must supply

### 1059   Eight rows on a fixed cut

Take a triangle-free graph of order 34 and cap eight. Fix a root of degree eight, its neighbors and the graph on the remaining 25 vertices. This cut has cap seven. Add edges from neighbors to the cut until maximal subject to triangle freedom. The cap persists.

Each neighbor gives a maximal independent row in the cut. Indeed a missing edge to a column without a common neighbor could be added. A common neighbor must be in the row, since the root misses the cut and the rows have independent origins.

For a cut of c edges and total row length t the enlarged graph has c + 8 + t edges, with t ≤ 56. Sort the rows, excluding pairs that miss the same independent seven. For each independent column set J we still need

> |J| + number of rows missing J ≤ 8.

### 1060   Two lower tables

For §1039 require c + t ≥ 121. Thus t starts at 54 for c = 67 and 53 for c = 68. Ask for a layout of each cut on which every candidate fails a subset test or has a listed record.

Reverse controls supply five and 31 cut layouts respectively. Of nine records at 67, one has an independent nine and eight give enclosed numberings. Of 92 at 68, thirty have independent nines, 58 give enclosed numberings and four give exceptions at 132. Lean checks the slots for each nine or the numbering for each positive record. This proves the implication to §1039. The layout and list coverage remain open.

---
# Shared witnesses on nineteen cuts

## Testing the lists of §1053

### 1061   A rectangle of zeros

At c = 69 the total length starts at 54 for 131 edges and 55 for 132. A failed subset test can be short even when the list of candidates is long. Give an independent set J of columns and flag at least 9 − |J| row positions. All entries in the indicated rectangle must be zero.

Encode a pack by shifting each row mask by 25 times its position, starting at zero, and taking the bitwise union. Do the same with the mask of J repeated in the flagged positions only. Zero intersection implies every flagged row misses J. This implication needs no decoding theorem. Any shared bit in one position would survive both unions.

### 1062   What the certificates cover

On the nineteen controls the external search of §1053 gives 35,381 packs. Lean checks the following rejections, grouping the packed integers by cut, column set and row flags.

| Total length | Rejected | Witness |
| 55 | 330 | Six columns and three rows |
| 56 | 34,986 | Six columns and three rows |
| 56 | 8 | Five columns and four rows |

There are 112 distinct certificates split across 188 blocks. On the other 57 packs Lean checks numberings onto the thirty graphs of §1053. In the forward test a cut layout must account for every candidate by a checked rejection, another failed subset test or a positive record. A successful layout suffices to reach the root in the sense of §1054.

---
# Counting only selected roots

## Two short rows at 131 and one at 132

### 1063   A minimum degree from two floors

Under §1051 let a count degrees at most five and b count sixes. Put w = min(2, 8 − d). Each closed neighborhood has weight at least two. This follows from the loads at sevens and eights, and from the central weight at all smaller degrees. Summing and using total deficit ten gives

> 68 ≤ Σ (d + 1)w ≤ 80 − 12a − 2b.

Indeed the difference between 8(8 − d) and (d + 1)w is two at six and at least twelve below six. If a is positive then b vanishes. The cut floor of 84 at sixes now holds vacuously, so the earlier degree bound with all three floors rules out a positive a.

### 1064   Discarding neighbors of sixes

Thus the extra terms of §1051 sum to 3b. The earlier bound b ≤ 2 uses just the loads at sevens and eights. Each qualifying root has load two, so it sees one six or two sevens. At most 6b roots see a six. This leaves at least

> 12 + 3b − 6b = 12 − 3b ≥ 6

with two sevens. At 132, under §1052, each of at least four qualifying roots has load one and sees exactly one seven. These counts refer to the graph before enlarging any rows.

---
# Which edges must be critical?

## The remaining forward bounds

### 1065   Removing an edge in a cut

Assume §1060 and work outside the copy case. Call an edge critical if deleting it permits an independent nine in the full graph. Every edge of a qualifying cut is critical. Otherwise its removal gives a cut with 68 edges in a graph with 130 or 131. The lower catalogue gives a copy, which persists on restoring the edge.

At 131 with more than twelve qualifying roots every edge is critical. Each vertex sees at most seven roots, by the positive load at eights. With a six there are at least fifteen roots. Without one each vertex sees at most six roots, by the loads at sevens and eights. In either case some root sees neither endpoint of the given edge. Its cut contains that edge.

### 1066   Three inputs to the four tests

Use the pocket coverage of §1058 and the lower catalogue condition of §1060. At 131 under §§1063–1065 require fewer than 12 − 3b unaccounted roots with two seven-neighbors and critical cuts. At 132 with minimum degree seven and the floor of 69 at eights require fewer than four such roots with one seven-neighbor.

In either case some selected root is accounted for by §1062. Its numbering gives a copy, a contradiction. Lean verifies this conditional reduction in 231 modules with 4,775 constants audited. All three coverage inputs remain open. The full generated copy, bridge, contact and endpoint chains remain unverified. Section 843 stands. General Erdős #151 is open.

[1] V. Angeltveit, R(3,10) ≤ 41, arXiv 2401.00392.
[2] B. McKay and K. M. Zhang, The value of the Ramsey number r(3,8), 1992.
[3] Palomar project, Proofs/BikovAndSeymour.lean at 71e8ad9a, and the PR #179 dossier.
[4] M. Kejriwal, Small Ramsey numbers in Lean, §4, arXiv 2612.04412.
[5] House of Graphs, Minimal Ramsey graphs, R(3,9) data. File digests appear in VERIFY-179.
[6] J. Goedgebeur and S. P. Radziszowski, New Computational Upper Bounds for Ramsey Numbers R(3,k), arXiv 1210.5826.
[7] A. Nagda, P. Raghavan and A. Thakurta, Reinforced Generation of Combinatorial Structures: Ramsey Numbers, arXiv 2603.09172, §1.1 and graph data.
