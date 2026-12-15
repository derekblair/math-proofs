# Erdős #151 at H = 13

## A conditional reduction for K₄-free graphs

For a finite simple graph G, a clique transversal meets every inclusion-maximal clique with at least two vertices. Write τ(G) for its minimum size. Let H(n) be the minimum independence number among triangle-free graphs on n vertices.

> Target    If G is K₄-free, n ≥ 63 and H(n) = 13, then τ(G) ≤ n − 13.

For n ≥ 67 we prove this statement in Lean. For orders 63 through 66 the proof uses R(3,10) ≤ 41, still open in this formalization. We make no claim that H(n) equals 13 at a particular order.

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

Suppose every m vertices of either augmented color contain an independent k-set. If no free (k + 1)-set exists, each augmented degree is at least |R| − m. Otherwise a vertex has m other nonneighbors and extends an independent k-set among them. For comparison, the original transfers use R(3,8) ≤ 28 and R(3,10) ≤ 41 [1, 2]. Page 10 removes the first input.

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

Suppose no legal pair with a retained core neighbor costs at most 15 vertices and no legal triple costs at most 22. The budget on page 3 implies that every F-edge has at most four common G-neighbors. A mark v in the link at b has degree equal to the number of common F-neighbors of bv. Call marks of degree 2, 3 and 4 low, middle and high. A high edge has exactly the same four common vertices in G and F.

Choose a G-independent subset J of the link at b and take distinct leaves a and c in J. Use b, a and c as anchors. Delete b and all its G-neighbors outside J, at cost at most 13 − |J|. The retained neighbors of b belong to J. For each leaf keep an independent pair of F-neighbors outside the closed G-neighborhood of b, as on page 3. Delete the leaf and its other neighbors outside that closed neighborhood. Its neighbors in the union of anchors and residual lie in its pair together with b. This gives a legal deletion.

Let d(a) be the number of common G-neighbors of ba. The leaf block costs at most 1 + 12 − 1 − d(a) − 2 = 10 − d(a). Write r for the overlap between the two leaf blocks. A total cost of at most 22 would give a legal triple within budget. Thus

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

### 21   From order 67 on

Use the same deletion budgets without trimming. A pair leaves at least 67 − 15 = 52 vertices and a star leaves at least 67 − 22 = 45. The noncolorable cases follow as above. For a good coloring use R(3,10) ≤ 45 from page 11. This suffices directly for a star. For a pair the protected vertex has q + l ≤ 9 + 4 < 2(52 − 45). Gluing proves bound_from_67 with only the target hypotheses.

---
# Counting certificates

## Lower bounds on edges give upper bounds on Ramsey numbers

### 22   The recurrence

Let a triangle-free graph on n vertices have independence number at most k. For a vertex v of degree d delete v and its neighbors. The remaining graph Q has n − d − 1 vertices and independence number at most k − 1. Write M for the sum of the degrees, M' for its counterpart in Q and B for the sum of the degrees of the neighbors of v. Since these neighbors form an independent set, M' + 2B = M. Summing B over v gives the sum of squared degrees. Hence

> Sum over v of (M' + 2d²) = nM.

RamseyEdges supplies a table of triples (e,a,b). For every possible degree d ≤ k it checks that the previous row excludes Q or gives M' + 2d² ≥ ad + b. Thus (n − a)M ≥ nb. The test (n − a)·2(e − 1) < nb certifies M ≥ 2e by parity whenever a ≤ n. Zero entries are automatic. The table uses the bound below at k = 5. Lean checks the arithmetic and proves R(3,t) ≤ 24, 30, 37, 45 for t = 7, 8, 9, 10 respectively.

### 23   The step at eighteen vertices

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

If some degree is below k, choose such a vertex whose neighbors account for at most half of the total deficit from k. An edge between deficient vertices has disjoint endpoint neighborhoods, and if no such edge exists each deficient vertex works. Then M' ≤ nk − 2dk. Otherwise the graph is regular. At order 28 a degree-five root gives B ≥ 34. The vertices of Q have total original degree at most 22·7, so M' ≤ 22·7 − 34 + 5 = 125. Parity lowers this to 124. At order 41 regular degree nine is impossible by parity. The table lists the cases after applying the lower bounds from page 11.

| Order | Degree | Vertices of Q | Edges in Q |
| 28 | 5, 6, 7 | 22, 21, 20 | 57–62, 49–56, 49 |
| 41 | 6, 7, 8 | 34, 33, 32 | 117–130, 107–121, 96–112 |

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

For d = 6 a violation gives M' ≥ 262 and B ≥ 50, so M ≥ 362. Thus w leaves exactly 121 edges if b = 7 and 112 if b = 8. For d = 7 every neighbor has degree at least eight. Then M' ≥ 244 and B ≥ 56 give M ≥ 356. Now b = 8 and w leaves 108 to 112 edges. With minimum degree eight, page 12 already selects a degree-eight root.

On 34 vertices it suffices to prove that every minimal residual contains the base. Each edge of such a graph is the only edge on some nine vertices. Otherwise deleting it preserves the independence bound, and the edge table still gives at least 117 edges. This census and the exclusions for unlisted graphs on 33 and 32 vertices remain open.

[1] V. Angeltveit, R(3,10) ≤ 41, arXiv 2401.00392.
[2] B. McKay and K. M. Zhang, The value of the Ramsey number r(3,8), 1992.
[3] Palomar project, Proofs/BikovAndSeymour.lean at 71e8ad9a, and the PR #179 dossier.
[4] M. Kejriwal, Small Ramsey numbers in Lean, §4, arXiv 2612.04412.
[5] House of Graphs, Minimal Ramsey graphs, R(3,9) data. File digests appear in VERIFY-179.
