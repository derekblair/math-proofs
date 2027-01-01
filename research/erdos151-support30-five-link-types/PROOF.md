# Support 30 exclusion via a local link sieve and a global codegree count

**Theorem.** Let G be a K4-free graph on 62 vertices with maximum degree at most 12. Suppose F is a selected edge-minimal subgraph for which every red/blue coloring of E(F) has a monochromatic triangle, with precisely 30 nonisolated vertices. Then G has a 13-set containing neither a G-triangle nor any edge of G that belongs to no G-triangle. Together with the prior support≥31 exclusions, only supports 21–29 remain in that degree band. This does not settle order62, all of H=13, or the case where the chosen minimal F has less than 30 active vertices.

The proof is written graph theory plus a deterministic finite graph census; not end-to-end kernel Lean and no historical priority claim.

## Inherited inputs

Write S for the active support of F and f(v)=d_F(v). The [order63 dossier, pinned](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-order63-complete/README.md) gives the prior Palomar minimal-core facts f(v)≥8 on S, F-edge codegree ≥2 (also directly forced by extending a coloring of F−e), and Seymour T(F)≥|E(F)|. The [corrected order53 proof, pinned](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-corrected-finite-band/repair53/PROOF.md#branch-coverage-at-n53) and the prior R54 result imply that non-2-colorable residuals of those orders already have ambient-free12. No circular assumption at order53. The prior [support33–34/32/31 reductions](https://github.com/derekblair/math-proofs/pull/179) derive these scalar consequences using [Goedgebeur–Radziszowski Table 7](https://arxiv.org/pdf/1210.5826) and R(3,11)≤50.

For convenience the scalar statements are reproduced. In a residual Q of order r=53 or 54 without ambient-free12 and with a good red/blue edge coloring, d_Q≤11 by the open-neighborhood argument. Augment both colors by all ambient lone edges in Q; E is the sum of the two augmented edge counts. Mark each of k selected vertices with residual lone degree l≤4, use h=15−d_Q−l≥0 there, and H=Σh. At r=53:
~~~
2E ≤ 1166−7k−H,
17k+7H+Σ bonus_w ≤ 33E−15794.
~~~
For a designated mark known to have h≥j, the exact safe bonuses at j=0..9 are (0,0,3,6,12,18,25,32,43,54). The exact minimum mark penalties by h=0..9 are (17,24,34,44,57,70,84,98,116,134); subtract 17+7h and take the suffix minima, giving the listed increasing bonuses. Indeed h≤9: each augmented color degree is at least three, since removing one vertex and its neighbors in that color otherwise leaves at least 50 vertices and an independent 11-set in that triangle-free color by R(3,11)≤50; putting back the original vertex would give an independent 12-set. Such a set is ambient-free in G, because each residual G-triangle has both colors and all ambient lone edges are in the augmented color. At r=54 generic k≥21 marks suffice by the prior bounds 27k≤32E−16092 and 2E≤1188−7k. Every retained active vertex is a valid mark: ambient lone edges were never among its at least eight original F-edges, so even before deleting it has at most four.

## Local geometry and sharper scalar cut

Assume throughout no ambient-free13. If any ambient center b has G-independent five nonlone neighbors J, delete b and all its other G-neighbors, costing at most 8. Pad to cost8 without deleting J if needed. At least 22 active marks remain and R54 yields an ambient-free12, to which b can be added: its retained neighbors all belong to J, are pairwise nonadjacent and joined to b by nonlone edges. Consequently in each ambient link its nonisolated part has independence ≤4 and maximum degree ≤4 (open neighborhoods in a link are independent); the link is triangle-free since G is K4-free.

Take an active center b and independent four-set J of its **active nonlone ambient** neighbors, not necessarily all F-neighbors. If d_G(b)≤11, the same R54 argument works. Otherwise the link has 12 vertices and D={b}∪(N_G(b)−J) has order9. Let p=|D∩S|, k=30−p, W=N_F(b) (size f), t=|J−W|, A=Σ_S(f(v)−8), s=f(b)−8. Let K count all ambient links of J to deleted active neighbors of b, and let M₀ sum 4 minus ambient link degree over the deleted active neighbors of b. Add to M₀ both incidences of every known nonF edge between two deleted neighbors in W, defining M. Such an edge is known exactly from the actual F-link on W. Let i_w count ambient link edges w−x with x deleted inactive, or with w,x∈W and wx not in the actual F-link. These are disjoint forms of known nonF losses, all nonlone by the triangle bwx. Set I=Σ_J i_w and c_w=d_(ambient link)(w).

Let e_D be the number of F-edges within D. Exactly f−4+t of these use b. The other edges satisfy 2(e_D−(f−4+t))≤4(p−1)−K−M, by disjoint incidence budgets from deleted active neighbors in the ambient link. Thus the number X_F of deleted-to-kept F-edges is at least 4p−2f+12−2t+K+M+A_D, where A_D is the erased surplus. For a retained active u losing x_u F-neighbors and at least i_u known nonF/nonlone neighbors, h(u)≥f(u)−9+x_u+2i_u by d_Q≤12−x_u−i_u and l_Q≤12−f(u)−i_u. For each w in J we can include its i_w and, if outside W, the lost nonF/nonlone spoke bw in i_u. These +2t cancel the −2t. Thus:
~~~
H ≥ 5p−34+K+M+2I+A−2s.
~~~
Separately each wing loses b and all c_w ambient link neighbors, because J is independent. Its lone bound improves by i_w+[w∉W], giving
~~~
h(w) ≥ c_w+i_w+[w∉W].
~~~
These formulas are independent lower bounds; the checker takes the max of the share bound and the sum of individual wing lower bounds, then applies monotone bonuses. It does not add those two H bounds to each other. If an individual lower bound exceeds 9 that cut already contradicts the assumed residual. Every cut retained in the model can actually adjoin b to the ambient-free12 for the same reason as before.

## Finite replay and degree reduction

The script independently builds the isomorphism atlas of triangle-free α≤4 graphs through order12: delete the final vertex to obtain an inductively represented graph, then try all independent added neighborhoods of size≤4, forbidding degree>4 and forbidding every old independent four-set disjoint from that neighborhood. These are exactly the needed constraints. Stable color refinement only groups possible isomorphs, with literal adjacency-preserving bijection checks before any merge. Atlas counts are 1,1,2,3,7,13,32,71,179,290,313,105,12 (compare the independently compiled [McKay primary archive](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)). At an actual center the nonisolated portion is one atlas graph; padding with isolated link positions accounts for d_G=12. When d_G≤11 all legal J4 already work via R54, and when there is no J4, padding by inactive isolated positions preserves this situation and still yields a valid overapproximation for classifying F-links.

The census iterates eligible F-neighbor subsets W of nonisolated positions and all subsets of the remainder designated active. Necessarily each W-vertex has at least two neighbors in the actual F-link. Every potential actual F-link inside the ambient induced graph on W is enumerated by keeping/deleting each edge, pruning degrees below 2. The preliminary sieve uses only ambient link data, J⊆W, the formula in the previous section with M=M₀, and I counting only inactive neighbors; for its individual lower bound it ignores i_w. Its sufficient Δ=A−2s thresholds are 1 at f=9 and −1 at f=10,11,12, uniformly over every eligible placement. All f≥9 have J4 by R(3,4)=9. Since A is even, a vertex with f=9 and A≥4 succeeds; if no such vertex but ≥2 vertices of degree at least10, pick one with minimum excess, so Δ≥0 and the cut succeeds. The only unresolved degree profiles are
~~~
all f=8; exactly two f=9 and others 8; unique f=10 and others 8;
unique f=12 and others 8.
~~~
A single degree 11 (or 9) with all others degree8 violates parity.

For the refined sieve the actual F-link is additionally required to admit some edge precoloring for which there is no legal spoke coloring. Necessity: F−b has a good coloring, but cannot be extended to the f original spokes; the only new triangles are exactly its link edges. A fixed red/blue precoloring bars monochromatic spokes with a same-color link edge, and this can be checked by literal enumeration of all 2^f spoke assignments. The checker uses bit masks of all-red/all-blue endpoint pairs. Global color reversal means only half the nonempty edge precolorings need be inspected. It safely prunes an ambient candidate if even the supergraph on W has no obstruction: any obstructive precoloring on the true subgraph would extend by arbitrary colors to one on the supergraph. The early scalar filter also uses only lower bounds valid for every true subgraph. The remainder uses M,I and individual bounds in full and allows J to include active nonlone ambient neighbors outside W.

The checker verifies:
* At every degree-eight center, even at the weakest Δ=0, the surviving F-links have only five isomorphism types. Each has zero or two degree-four vertices. There are at least as many degree-two as degree-four vertices, no adjacent degree-four vertices, and every degree-four vertex has at least two degree-two neighbors. No degree-four vertex has four degree-two neighbors. The sole all-degree-three type is the eight-vertex Wagner graph, exact isomorphism checked against the octagon-plus-antipodes description.
* At f=9 and Δ=0, every degree-four vertex of every surviving F-link has at least two degree-two neighbors.
* At f=10 and Δ=−2, and f=12 and Δ=−4, no surviving F-link has all its vertex degrees three.

Counts in REPLAY.log refer to labeled placements in one representative per ambient link isomorphism class, not counts of global graphs.

## Global exclusion

Call an F-edge low, middle, or high as its F-codegree equals 2,3,4. In the F-link of a vertex, a mark's degree is exactly its corresponding incident F-edge codegree. The open ambient link already gives the upper bound 4. Let L,Hc be the counts of low and high edges globally; then Hc≥L since 3T(F)=2L+3·middle+4Hc and T(F)≥|E(F)|.

First suppose all vertices are ordinary degree8 or there are exactly two degree9 vertices. Every high mark in any F-link has at least two low neighbors. If I_HL counts all link edges joining high to low over all centers, then 4Hc≤I_HL≤4L. Thus Hc=L and every high mark has exactly two low neighbors, every low mark has both neighbors high. A triangle containing a low edge must therefore have exactly one low and two highs. Consider now a high edge: at its two endpoints the corresponding link marks each supply two triangles containing a low, and these sets of triangles are disjoint since no triangle has two lows. As its codegree is four, every triangle containing a high has the low/high/high pattern. Color low red and high blue. All other triangles are entirely middle and their proper edge-subgraph, when there is at least one high or low, is 2-colorable by edge minimality. Its coloring combines independently with the mixed triangles, contradiction. If there are no highs or lows, all F-links cubic; this is impossible on nine vertices by handshake, and otherwise all are Wagner.

Now suppose b is the unique exceptional vertex (degree10 or12). Write h_b for the number of high F-edges incident to b, and B for the number of F-edges **low in F** between two high neighbors of b, i.e. between two vertices whose spokes from b are high. No triangle has three high edges: at an ordinary vertex its F-link has no adjacent high marks. Any pair of high edges in a triangle therefore has its shared vertex b. Across the two triangles at any low edge, each contributes at most one to I_HL, except for one extra if both other edges are high and meet at b. Hence I_HL≤2L+B. On the other hand the 2Hc−h_b ordinary high endpoints each contribute at least two, so 4Hc−2h_b≤I_HL. Seymour now gives 2Hc≤2h_b+B. Every high neighbor of b is ordinary and has one other high edge, and none of those edges can join two high neighbors of b (that would give an all-high triangle). Thus these are h_b distinct edges in addition to the h_b high spokes, and Hc≥2h_b. Finally B≤2h_b by degree≤4 in the link at b. In combination, all inequalities are equalities. If h_b>0, B=2h_b forces every high slot in b's F-link to have all four neighbors among other high slots, joined by edges that are all low in F. Viewed from each of these h_b ordinary neighbors u, the mark corresponding to bu has all four neighbors low (the four F-edges uv are low). This is impossible in each of the five ordinary links. If h_b=0, the same inequalities force Hc=L=0, so all F-links are cubic, excluded at the exceptional center by the checked sieve.

The sole remaining regular case is connected locally Wagner F, since F is edge-minimal triangle-Ramsey. The pinned [existing locally Wagner proof and atlas](https://github.com/pw/erdosproblemaday-verification/blob/e1a026a6425519b3bad53a1735df0af36dbca95e/151/k10b/locally/locally.py) gives the already-audited Paley17/Fano flags21 nonarrowing cases, and in particular excludes a 30-active-vertex locally Wagner minimal Ramsey core. This is an inherited dependency; the local link census here does not rerun the globally locally-Wagner classification.

## Replay

In a clean unpack with Node.js 18 or later and GNU coreutils, run
~~~
sha256sum -c SOURCE.sha256
node atlas.js | diff -u REPLAY.log -
~~~
For shell pipelines use bash with set -euo pipefail, as in ./replay.sh. No network, other files, downloaded atlas, Mathlib or compilation are required for the finite local replay. The proof and cited predecessor arguments are not tested by the checksum or local program.
