# Fifteen low-lone vertices suffice in the 47-vertex residual

## Scope and exact inputs

Let G be K4-free and R an arbitrary induced 47-vertex residual. Call an edge ambient lone if it lies in no triangle of G. An ambient-free set contains neither a G-triangle nor an ambient lone edge. If at least 15 vertices of R have ambient-lone degree at most four **within R**, then R contains an ambient-free 11-set. No protected wing, original maximum-degree hypothesis, or exact value of R(3,11) or R(3,12) is required.

This uses three known inputs. First, the noncolorable order-47 branch of [Palomar's pinned ThroughEleven.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/ThroughEleven.lean#L1245-L1363) gives a residual-free 11-set when the K4-free graph Q on R has maximum degree at most ten and does not admit a good edge 2-coloring (no monochromatic triangle). Its H2 premise is the published McKay–Zhang bound R(3,8)≤28. Its H4 premise is the seven-vertex link-extension statement: for every triangle-free graph on at most seven vertices, and every 2-color preassignment to its edges, its vertices can be 2-colored so that no edge and both its endpoints all have the same color. The included finite check independently verifies this small premise. Extend to seven vertices by adding isolated vertices, extend to a maximal triangle-free supergraph, and extend the edge preassignment arbitrarily. The checker goes through every labeled seven-vertex graph, retains exactly the maximal triangle-free graphs, and uses all 128 vertex colorings to cover the full Boolean cube of edge preassignments, checking every preassignment. Thus restriction supplies a vertex coloring of the original link. In the pinned source, the n≥47 input to `oma151_delete` is numerical, and `oma151_anchors` supplies its input from a minimal uncolorable core. The premise H(n)≥11 in `main` is used to obtain the order cutoff and to handle its separate good-coloring branch; it is not needed for this noncolorable n=47 instance. Being free relative to Q implies being ambient-free, since any G-lone edge with both endpoints in R is also Q-lone. Second, use [Angeltveit, Theorem 1](https://doi.org/10.37236/12936), R(3,10)≤41. Third, [Goedgebeur–Radziszowski, Tables 5 and 7](https://arxiv.org/pdf/1210.5826) give lower bounds e(3,10,n) at n=36,37,38,39,40 of 117,128,139,151,161 respectively, and e(3,11,47)≥209. Here e(3,k,n) means minimum edges of a triangle-free n-vertex graph of independence <k.

The recent [Palomar headline](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-29-000001) leaves n=53 in the H≤12 band, not this H=13 question. Existing [PR #132](https://github.com/derekblair/math-proofs/pull/132) and [the corrected order-53 proof in #179](https://github.com/derekblair/math-proofs/pull/179) already close that order. The prior R47 cut in [order62-support](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-order62-support/PROOF.md) used 17 actives with four protected wings. The new 15 vertex bound strengthens this residual step, not the different R40 step or the whole H=13 band.

## Proof

Suppose R has no ambient-free 11-set. Any open neighborhood is ambient-free (K4 forbids its triangles; its internal edges lie in triangles with its center), so Q has maximum degree ≤10. The known noncolorable case above gives a contradiction unless Q has a good coloring. In that coloring augment each color with every ambient lone edge of Q, obtaining H_A,H_B. Both are triangle-free, since no ambient lone edge belongs to any triangle even in G. An independent set in an augmented color is ambient-free: it cannot contain a lone edge or a triangle, the latter since every well-colored Q-triangle uses both colors. Both augmented colors thus have independence ≤10, min degree ≥6 (otherwise a vertex has at least 41 nonneighbors and we add that vertex to an independent 10-set), max degree ≤10, and at least 209 edges.

Write e_i=|E(H_i)| and E=e_A+e_B. For a vertex u of degree d in H_i, the graph after deleting its closed neighborhood has order 46−d and independence <10; otherwise we could add u to an independent 10-set. Its edge count is e_i−sum_{v∈N_{H_i}(u)} d_i(v), because the deleted open neighborhood is independent. The table bounds therefore imply both
```
sum_{v∈N_i(u)} d_i(v) ≤ e_i − T(d_i(u)),
sum_{v∈N_i(u)} (10−d_i(v)) ≥ 10d_i(u)+T(d_i(u))−e_i,
```
where T(6..10)=(161,151,139,128,117). Summing the first inequality over u gives sum_u(d_i(u)^2+T(d_i(u)))≤47e_i. The exact affine decomposition is
```
d²+T(d) = 8d+137+φ(d),     φ(6..10)=(12,7,2,0,0).
```
By the handshake identity, sum_u φ(d_i(u))≤31e_i−6439.

Mark k of the stated vertices. For a vertex u, its combined degree d_A(u)+d_B(u) equals d_Q(u)+l(u), where l(u) is its ambient-lone degree within Q. Thus an unmarked vertex has combined degree ≤20 and a marked vertex has it ≤14. For a marked vertex with combined degree 14−h (h=0,1,2), its two degrees each lie in [6,8] and their two penalties total 14+5h. Put H=sum of h over marks. Then
```
14k+5H ≤ sum_u (φ(d_A(u))+φ(d_B(u))) ≤ 31E−12878,
2E ≤ 940−6k−H.
```
For k≥16 this is impossible: even at k=16,H=0 we have E≤422, penalty at most 204 versus at least 224. It suffices to handle exactly k=15, and the first inequality gives E≥423.

### Every unmarked vertex has at least two marked neighbors

Write δ(u)=20−d_A(u)−d_B(u) and T0=850−2E. The total extra deficit beyond 6 per marked and zero per unmarked is T0. For any vertex u, sum the second neighborhood inequality over whichever two color neighborhoods u has. The required total deficiency is at least 434−E, because 10d+T(d) for d=6..10 is (221,221,219,218,217). Each underlying Q-neighbor v contributes at most its combined deficiency δ(v): if it is in one color neighborhood, only that color's deficiency contributes; if in both, the two deficiencies sum exactly δ(v). If u has at most one marked neighbor, then its available deficiency is at most 6+T0=856−2E, strictly below 434−E because E≥423. Thus every unmarked vertex has at least two marked neighbors.

The cross-edge count C is consequently at least 64. At most 60 cross edges can be ambient lone (15 marks, each with lone degree at most four). Write L for the number of lone cross edges and B for the total unmarked deficit. A vertex's nonlone degree in Q is d_Q−l≤20−(d_Q+l), since d_Q≤10. Hence there are at most B nonlone cross edges. We have
```
64≤C≤L+B≤60+B,    B+H=850−2E,    E≥423.
```
All must be tight: E=423, H=0, B=4, C=64, L=60. In particular every unmarked has exactly two marked neighbors and all 60 lone incidences from the marks are cross edges. Each mark has lone degree four and combined degree 14, so d_Q=10. At unmarks, the sum of nonlone degrees is at least four from the nonlone cross edges and at most B=4. Equality of d_Q−l≤20−d_Q−l at every unmarked forces d_Q=10 there as well, and there are no other nonlone incidences at unmarks. In particular edges among unmarks are ambient lone.

### The four deficient vertices and color imbalance

If an unmarked vertex is incident to two nonlone cross edges, the two marked neighbors contribute at most 4 each (each edge appears in just one color). Its own combined deficit is two, so the combined deficiency on all the other unmarks is at most two. This gives at most 10 available deficiency, below the required 434−423=11. More than two cross edges is impossible. Thus the four nonlone cross edges have four distinct unmarked endpoints. Let U be those endpoints. Each has one ambient-lone and one nonlone marked neighbor, and augmented degrees 9 and 10. At such a vertex, the tighter neighbor requirement is 218+217−423=12. Its lone marked neighbor contributes combined deficiency 6, and the nonlone marked neighbor at most 4. Hence it must be adjacent to at least two of the other three vertices in U, the only nonzero unmarked deficits. Since all edges among unmarks are ambient lone, the induced U is triangle-free. On four vertices its minimum degree at least two forces exactly a 4-cycle (Mantel, or direct enumeration).

Now take the missing color at each u∈U, the one absent on its nonlone cross edge. Its degree there is 9, hence the required deficiency is at least 218−e_missing. The only marked neighbor in that color is the lone one, with deficiency at most four. Exactly two neighboring deficient unmarks may contribute, with deficiency at most one each. So e_missing≥212. Since E=423, only one color can have at least 212 edges. All four nonlone cross edges therefore belong to the same lower-edge color; call its edge count e≤211. Every one of the 32 unmarked vertices has degree 10 in that color. Every marked vertex has degree 6,7,8, where φ(d)=42−5d. Thus the lower color's total penalty equals
```
630−5(2e−320)=2230−10e.
```
The affine bound from the Ramsey table gives 2230−10e≤31e−6439, i.e. 8669≤41e. But 41·211=8651. Contradiction.

## Transfer to two-anchor order-61/62 branches only

For a valid two-anchor choice whose deletion, including the anchors, costs at most 15 at order 62 (at most 14 at order 61), choose a 47-residual with at least 15 vertices of ambient-lone degree ≤4. An eligible two-anchor deletion retains independent protected F-wings, no retained common neighbor of the two anchors, and no lone edge between an anchor and a retained neighbor. Hence adding both anchors to the ambient-free 11-set gives free13. Any F-active vertex automatically has original lone degree ≤4 in the existing Δ(G)≤12 minimal-core setup, since at least eight incident F-edges lie in triangles. This transfer works for a selected legal deletion D if at least 15 active vertices survive; support≥30 at n62 or support≥29 at n61 is sufficient by counting, assuming a deletion at the indicated cost. In choosing 47 vertices, required preserved wings can still be kept together with 15 marked actives, because there are only four mandatory wings and all the slots fit. No claims about the R40 three-anchor arguments, attaining such a cut for every minimal core, or the full H=13 band follow.

## Separate tight-wing constraint at smaller support

Retain a wing x adjacent to b but not the opposite anchor v in an R47 two-anchor cut. If its sum of core degree and ambient codegree on bx equals 11, its two augmented degrees both equal six by the [existing tight-wing lemma](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-62-r47-tight/PROOF.md). In particular x loses exactly b and the common neighbors of b,x. Therefore any x-neighbor in the opposite-exclusive set N_G(v) minus N_G[b] must lie in the intersection of all admissible opposite anti-pairs (fix x's own anti-pair and vary the other pair if each has sufficient budget). Otherwise the opposite deletion loses an extra neighbor, making the two degrees sum at most eleven. When every independent opposite pair is admissible and the opposite anti-pool is triangle-free, of size at least four and independence number two, that intersection is empty: restrict to any four vertices, whose triangle-free induced graph is 2K2, P4, or C4; their complement has two disjoint edges. This forbids all such opposite-exclusive adjacencies. The hypotheses are necessary; with opposite pool size three independent pairs can intersect. This local consequence alone does not rule out the remaining order-61 ambient-codegree-six sector.

## Replay

`sha256sum -c SOURCE.sha256 && node check.js && lean -j1 Counts.lean`. Node independently checks tables, potential arithmetic, an e=209 degree-frequency control and all 4-vertex triangle-free controls. The separate H4 control is `c++ -O2 -std=c++17 check-seven-link.cpp -o /tmp/seven-link && /tmp/seven-link | diff -u LINK-REPLAY.log -` (without NDEBUG). Lean 4.34.1 checks scalar consequences only, no `sorry`, `native_decide`, or external axioms. Published Ramsey inputs and the geometric graph proof are not formalized by this packet. No priority claim.
