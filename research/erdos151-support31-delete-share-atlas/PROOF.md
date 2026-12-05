# Excluding support 31 at order 62: deletion share and a twelve-vertex link census

**Theorem.** In a K4-free graph G on 62 vertices with maximum degree at most 12, any selected edge-minimal triangle-Ramsey core F of support exactly 31 certifies an ambient-free 13-set in G. “Ambient-free” here means avoiding every G-triangle and every G-edge in no triangle. Combined with the existing support≥32 results and minimum support21, this leaves the interval **21–30**, not a full proof at order62, order61 or throughout H=13.

This packet independently regenerates all local catalogues it uses, with no network or third-party files needed to replay the new finite check. The graph-to-local reduction is written, not an end-to-end Lean proof. No historical priority claim.

## Prior inputs and open-neighborhood cases

Use the prior [one-anchor support33–34](https://github.com/derekblair/math-proofs/pull/179) and separately audited support32 deletion-share arguments. They rely on the pinned Palomar minimal-core facts (F minimum active degree eight, F-edge codegree at least two) and Seymour's T(F)≥|E(F)|, as documented in the [order-63 dossier](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-order63-complete/README.md). No exact equality for R(3,11) or R(3,12) is presumed.

For a residual of order 53 or 54 without ambient-free 12-set, its maximum degree is at most eleven by the open-neighborhood argument. Palomar's pinned noncolorable branch yields free12 at r54; the [corrected 53 proof](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-corrected-finite-band/repair53/PROOF.md#branch-coverage-at-n53) does the same at r53, **without** assuming H(53)=12. Otherwise augment each color of a good edge coloring with all ambient lone edges. Primary [Goedgebeur–Radziszowski Table 7](https://arxiv.org/pdf/1210.5826) and R(3,11)≤50 give the prior R53 penalty and r54 bounds. Here we only need their following verified consequences. Mark k vertices whose residual lone degree l≤4. Set h=15−d_Q−l per mark and H=sum h, E the sum of both color edge counts. At r53,
```
2E≤1166−7k−H,
17k+7H + sum of designated marker bonuses ≤ 33E−15794.
```
For any designated mark with h at least c=2,3,4, it has bonus at least 3,6,12 respectively. This is the difference between the exact minimum pair penalty at h and the baseline 17+7h; the replay checks it for every possible h≥c. At r54 a generic k≥21 marks suffices (27k≤32E−16092 and 2E≤1188−7k). A mark at an F-active vertex has l≤4 because at least 8 F-edges are nonlone and Δ(G)≤12.

Consequently if **any ambient vertex** has a G-independent five-set of nonlone neighbors, the one-anchor deletion of cost≤8 leaves at least 31−8=23 active marks and an order54 residual using the prior bound, then free13 by adjoining the anchor. Thus every ambient edge has codegree≤4 (its common neighbors are an independent set of nonlone neighbors at either endpoint). Precisely the nonisolated part of every ambient link has independence≤4, because its vertices correspond to nonlone neighbors of the center.

## Weighted deletion share and threshold for a nondominant anchor

Write f(v)=d_F(v), s_b=f(b)−8 for an active vertex b, and total A=Σ_{active}(f−8); A is even by handshake. An active b is called dominant if 2s_b>A. There is at most one. Take any independent J4 of F-neighbors of b, and delete D={b} ∪ (N_G(b) minus J). If d_G(b)≤11, |D|≤8, so the generic R54 case closes. Otherwise |D|=9 with no artificial padding. Write D* for the active vertices in D, p=|D*|≤9; q=31−p active vertices remain. Choose the order53 residual with all q marks and all four J vertices retained. Adding b later preserves ambient-freeness because its kept neighbors are independent and joined by nonlone edges.

Define K_D to be the count of **ambient** link edges from J to D* minus {b}, and M_D=Σ_{v∈D* minus {b}}(4−c_G(bv)), where c_G is ambient codegree. These are nonnegative. The number of F-edges inside D* is at most
```
(f(b)−4) + (4(p−1)−M_D−K_D)/2.
```
Indeed there are exactly f(b)−4 F-edges from b to D*, and each active deleted neighbor's ambient link-degree is c_G(bv), so twice its aggregate F-internal edges plus the disjoint ambient J-cross incidences is at most 4(p−1)−M_D. Summing the F-degrees on D* gives at least 8p + A_D (A_D the surplus erased), so the number X of F-edges from D* to retained active vertices is at least 4p−2f(b)+12+K_D+M_D+A_D. A retained active u with x_u F-neighbors deleted satisfies h(u)≥f(u)−9+x_u: its lone degree is ≤12−f(u), and d_Q≤12−x_u. Together with d_Q≤11 this also gives the individual stronger bound f(u)−8+max(0,x_u−1). Summing cancels A_D, giving
```
H ≥ 5p−35+K_D+M_D+(A−2s_b).
```
Furthermore h(w)≥c_G(bw) for each wing w, because all its ambient common neighbors with b are erased (its fellow kept neighbors are independent), as is b. This holds even when some neighbors of b are not F-active. It is safe in the scalar tests to use H at least the larger of the share bound and the sum of these four individual bounds.

For a nondominant b one may replace K_D by K_F=Σ_{w∈J}c_F(bw), because all F-common neighbors are active and erased. If K_F≥11, the four actual wings contribute at least 21 total bonus (minimum pattern 2,3,3,3), and H≥5p−24. At p9, q22,H≥21: lower potential 542 exceeds upper541. At p8, q23,H≥16: lower524 exceeds upper508. At p7, q24,H≥11 follows from wings alone and already suffices. At p≤6, q≥25 and four wings supply H≥8; use the prior scalar threshold or the stronger K_F≥11 bound. Thus every nondominant anchor with a legally kept J4 and K_F≥11 is certified.

## Exclusion if no dominant vertex exists

The ambient codegree bound also gives F-codegree≤4; call F-codegrees 2,3,4 low, middle, high. If no above successful nondominant cut exists, each high mark in every F-link has at least two low neighbors: its four F-link neighbors are an ambient-independent J4, and fewer than two low among them would give K_F≥11. The total high–low adjacency incidences over links is at least twice the count of all high marks and at most twice the count of all low marks, since low degree is two. Every F-edge contributes one mark at each endpoint; therefore high edges are at most as numerous as lows. Seymour forces the reverse. At equality every low mark has both neighbors high and every high mark has exactly two low neighbors. Any triangle including a low has exactly one low and two highs. At each high edge, of its four triangles exactly two have a low adjacent at one endpoint and two at the other, disjoint because no triangle has two lows. Thus all high/low triangles have the mixed type; color all low red and all high blue. Any remaining triangles are entirely middle, and their proper F-subgraph has a good coloring by edge minimality if high/low edges are present. Combining contradicts minimality.

If there are no high edges, Seymour forces no low edges either. With all edges F-codegree three, any J4 gives K_F=12. If no such J4 exists, R(3,4)=9 forces every F-degree8 and every ambient F-neighborhood link then equals its cubic F-link (independence≤3 forces max-degree≤3). These links are all Wagner, not cube. Applying the [existing locally Wagner atlas](https://github.com/pw/erdosproblemaday-verification/blob/e1a026a6425519b3bad53a1735df0af36dbca95e/151/k10b/locally/locally.py) and its already audited Paley17/Fano flags21 nonarrowing conclusion excludes this case. F is connected on its support by edge-minimality; these are previously verified inputs, not new atlas passes in this packet.

## Exclusion with a dominant vertex: exact ambient link census

A is even. If the dominant vertex b has s_b≤4 and 2s_b>A then the only (f(b),λ) with λ=2s_b−A are
```
(10,2),(11,2),(12,2),(12,4).
```
Indeed s1 has no allowed even A; s2 requires A2; s3 requires A4; s4 requires A4 or6. For d_G(b)≤11 choose any independent J4 inside its ≥10 F-neighbors by R(3,4)=9 and finish by R54. Otherwise d_G(b)=12. The ambient link on its twelve vertices is triangle-free. Its nonisolated induced part W has order n between f(b) and12, as all F-neighbors are nonlone, and independence at most four by the global restriction above. The other 12−n positions are isolated.

The exact verifier regenerates all nonisomorphic triangle-free α≤4 graphs through order12 from the empty graph. From each representative of one smaller order, insert a new vertex with each possible independent neighbor set of size≤4; reject if old degree would exceed four, or if any previous independent four-set misses the new neighborhood. These conditions are necessary and sufficient by induction: neighbor sets are independent in triangle-free graphs, α≤4 gives degree bound four, and any new independent five-set not already present must consist of the new vertex and an old independent four-set disjoint from its chosen neighbors. Removal of the new vertex covers every unlabeled target by induction. Refinement is used only as an isomorphism-invariant partition; candidates in the same bucket merge only if a literal backtracking permutation respects all adjacencies/nonadjacencies, so no collision can hide a graph. Counts at orders 0 through12 are
```
1,1,2,3,7,13,32,71,179,290,313,105,12.
```
The last three lists were separately compared one-to-one up to exact isomorphism to the primary [McKay Ramsey(3,5) graph6 collection](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html), which reports those counts. The portable replay regenerates, not redistributes, these lists and does not require that comparison for correctness.

Ignore W models with an isolated vertex, because this models precisely the nonisolated part (and append 12−n actual isolated slots after). For each W and each choice B_F of an f-subset of W as the F-neighbors, require minimum ambient induced degree≥2 on B_F; every F-edge has at least two F-common neighbors, so this is necessary. For every subset X of the other 12−f positions, interpret exactly those X as F-active external neighbors of b. They may be isolated in the ambient link; the loops cover that. Let S_N=B_F ∪ X. Every independent J4 inside B_F gives
```
p = 1+|S_N|−4,  k=31−p,
K_D = number of ambient J-to-(S_N minus J) link edges,
M_D = sum over S_N minus J of (4−ambient link degree),
H_lower = max(sum of four J ambient link degrees, 5p−35+K_D+M_D−λ).
```
All quantities are evaluated on the actual ambient link positions, with no padding or use of F-edge information beyond necessary constraints. Take each wing's exact guaranteed bonus from its ambient link degree. Each modeled placement has at least one J whose lower penalty strictly exceeds the upper penalty using H_lower. Complete tested placement totals in the four (f,λ) cases are respectively 7,584, 498, 12 and12, with **zero uncovered**. This finite certificate eliminates every possible dominant anchor. It does not claim every modeled placement is realizable globally.

## Replay

`sha256sum -c SOURCE.sha256 && node atlas.js`. The exact source requires no external tools. It independently checks the palette bonuses and the p6..9 nondominant numerical cases, uses exact local model generation and literal isomorphism, and reports all reductions' counts. Neither the older global Wagner atlas nor the published Ramsey bounds are re-proved here. Together the cases establish the support31 exclusion and nothing about support30 or smaller.
