# Erdős–Gyárfás: asymmetric socket saturation and the exceptional hexagon

Let D={4,8,16,…}. This is a conditional structural result for an articulated least-order unrestricted Erdős–Gyárfás counterexample, not a full contradiction. Among equal orders assume minimum size so that the usual structure theorem applies. [Ducoffe–Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1) gives two shores A,B of equal order m at a unique cut vertex c. Each shore H has two distinct degree-two terminals a,b (the neighbors of c); all other vertices have degree at least three. Both H and its rooted extension H+c are dyadic-free, and |G|=2m+1. The one-defect repair used below is also in [the Lean baseline of #233](https://github.com/derekblair/math-proofs/pull/233): identifying the lone degree-two root in two fresh disjoint copies repairs its degree, preserves every simple cycle length, and yields order 2h−1 from order h. If there is no defect, no doubling is needed. The argument allows disconnected intermediate graphs; all their components have minimum degree three after repair.

## 1. Delete one old port and move the other outward

Assume a,b are nonadjacent in H. Put X=N_H(a), Y=N_H(b). These sets of size two are disjoint (a common neighbor would give a 4-cycle through c). In particular xb is absent for every x∈X. Fix any such x, and write x' for the other member of X. Delete a. Only x and x' lose a degree. All original cycles of that smaller graph are inherited.

**Add xb.** The x and b vertices are restored to degree at least three, while x' is the sole possible degree-two vertex. The new edge is simple because there was no xb. A hypothetical absence of dyadic cycles gives a smaller counterexample with or without one-root doubling, of order at most 2(m−1)−1=2m−3. Hence a forced dyadic cycle uses xb. Removing that edge leaves a simple x−b path of length p−1 for some p∈D. Prefixing a−x yields an actual a−b path of length p (not p+1). This proves:

> For each specified first socket x∈X there is a genuine dyadic-length a−b path starting via x. Symmetrically, every specified final socket in Y occurs in such a path. The two endpoint choices are not asserted to be simultaneously prescribable.

**Identify x and b instead.** This is a simple quotient on m−2 vertices; retain just one copy of any parallel edge. There is at most one common neighbor w in H−a (two common neighbors form a 4-cycle). The fused vertex has degree at least 2+2−1=3. Nonfused vertices other than x' and the possible w retain degree at least three. Therefore there is at most one degree-two defect under any of these three conditions: (i) there is no w; (ii) w has degree at least four before the quotient in H−a; (iii) x' has degree at least four in H and hence is not a defect after deleting a. Conditions (ii),(iii) cannot accidentally refer to the same vertex: x' is not adjacent to b. Under any of the conditions the hypothetical dyadic-free quotient is a smaller counterexample after possible one-root doubling, on at most 2m−5 vertices.

A forced dyadic simple cycle in the quotient uses the fused vertex. If both incident edges at that occurrence can be lifted to the same preimage, the entire cycle lifts unchanged to the old H−a, impossible. Otherwise their original ends lie on opposite preimages, giving a simple x−b path of length p, p∈D. A cycle through an edge duplicated at the quotient has a same-preimage lift (choose its original occurrence to match the other incident edge) and so is not a dyadic witness. If there was a common neighbor w, the lifted path does not use either edge x–w or b–w at an endpoint; w may still occur internally. Prefix the old a−x edge:

> Under any of (i)–(iii), an actual a−b path starting via chosen x has length p+1 for some p∈D. No new self-loop or length-two traversal is counted.

### Exact restriction when no D+1 path exists

All X−Y edges form a matching: if x touches both Y vertices, it forms a 4-cycle through b, and likewise at the other side. The common neighbor w of x and b above exists exactly when x participates in an X−Y edge.

Consequently if the terminal spectrum misses D+1, this boundary matching must be perfect; otherwise a clean x gives case (i). Furthermore the four socket vertices all have degree exactly three in H. A high left socket can be declared x' (condition iii) and a high right socket can be declared the matched w (condition ii). The perfect boundary matching gives two internally disjoint length-three a−b paths and hence an actual 6-cycle through a,b. Conversely these properties are only necessary, not sufficient for absence of D+1.

In the [#233 strip decomposition](https://github.com/derekblair/math-proofs/pull/233), all cycles of a shore stay inside its individual biconnected tiles; if there are two or more tiles, a,b are in distinct end blocks. Hence:

> Every multi-tile shore, whether its links are bridges or fused junctions, has an actual a−b path of length in D+1. For a single irreducible shore with nonadjacent terminals, failure of this conclusion restricts it to an actual hexagon with a,b opposite, four cubic sockets, and exactly the two matching edges between socket pairs. Additional same-side socket edges are not ruled out except that both cannot be present together (they would make a 4-cycle on the four sockets).

Thus the old **absence-of-D+1-and-D+2 disjoint-local-cycle fallback cannot occur for any bridge-only strip**. This does *not* rule out the strips themselves: the identified alternative is now mandatory rather than contradictory. If the old ports are adjacent, continue to use the two-port kernel branch already proved in #233. In a bridge-only strip of at least three tiles, the end-to-end distance is at least five (three tile traversals plus two bridges), so each initial socket is clean and the D+1 conclusion is saturated at every initial and final edge separately. Tile permutations preserve the old rooted counterexample, so any selected tile can be placed at an end and its chosen outward socket can be required for these saturated witnesses. This does not synchronize the powers for different sockets.

## 2. Root gluing at an arbitrary second pair: degree and collapse

Let B1 and B2 be either rooted leaf block (including two copies of the same block), each of order m+1, each with a root of degree two and other degrees at least three. Choose arbitrary nonroot vertices u1,u2, one in each block. Identify the two roots and independently identify u1 with u2; otherwise the copies are disjoint.

The order is 2m, strictly smaller than |G|. The only possible duplicate edge is the root-to-mark edge when both original edges exist. Its collapse leaves root degree 3 (otherwise 4), and the merged mark has degree at least 5 (otherwise at least 6). No singleton vertex has lost a neighbor. Thus a dyadic simple cycle is forced. If a cycle is not already in one block, a simple cycle changes block at both attachment vertices, and decomposes into one actual root-to-mark path from each block, even if one path is a single unique edge. The two length-one paths (if both exist) collapse to the same edge and do NOT form a simple cycle; their formal sum is 2, never in D. Hence:

> The two actual root-to-mark path spectra sum to hit D for EVERY such mark pair, and the witness paths have the same parity.

This is stronger than the old fixed-terminal closure table, but it does not force a common dyadic magnitude across all mark pairs. If both root-to-mark edges exist, neither witness constituent can have length one: a complementary path of length p−1 would close on the other original root-to-mark edge to an old dyadic cycle.

## 3. Current limit and controls

The new socket move repairs all but one degree deficit and therefore really stays below the minimum-order budget. It rules out a false fallback and reduces the terminal-path exception from broad parity data to one concrete six-vertex interface. No proof is given that this hexagon is impossible, or that the now-mandatory D+1 path in a multi-tile shore conflicts with dyadic avoidance in the original graph. In the two-copy root gluing, a dyadic witness may use a different magnitude for different mark pairs; the argument never synchronizes them. These are intended as exact graph-level obstructions, not novelty-priority or full-conjecture claims.

[Primary baseline: Ducoffe–Dumitru](https://arxiv.org/html/2609.28594v1). Exact proof and graph controls below use only elementary graph operations. The examples exercise cycle-length and degree calculations, not graphs asserted to be minimum counterexamples.
