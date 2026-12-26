# One-anchor potential ladder and exclusion of order-62 core support 33 and 34

## Complete scoped conclusion

Let G be K4-free on 62 vertices, Δ(G)≤12. If some selected edge-minimal triangle-Ramsey subgraph F has support size 33 or 34, G has an ambient-free 13-set (no G-triangle and no G-edge lone in G). The core has minimum active degree eight and every F-edge lies in at least two F-triangles; call its number of F-triangles its F-codegree. Together with the earlier support≥35 result, this leaves possible support 21–32, not a solution to either full order 62 or the H=13 band. No new assumption on exact R(3,11) or R(3,12).

The same argument imposes lower-support structural exclusions: every active vertex in a candidate minimal core of support 27–32 has **no ambient-independent five-set in its F-neighborhood**, and across the whole residual support 21–32 no such neighborhood has an ambient-independent six-set. A further sufficient condition is min active F-degree≥9 for support≥30, min≥10 for support≥27, or min≥11 for support≥25.

## Primary inputs and standalone residual inequality

Use the same pinned Palomar minimal-core facts and Seymour T(F)≥|E(F)| as the [order-63 proof](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-order63-complete/README.md). For a candidate residual Q of order r=53,54,55,56 lacking an ambient-free 12-set, its open neighborhoods give Δ(Q)≤11. If Q has no good red/blue edge coloring, the pinned [Palomar Twelve.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean) handles r≥54 by its noncolorable branch, four anchors, deletion ≤26, and an independent eight-set guarantee at 28 from McKay–Zhang R(3,8)=28. The order-53 noncolorable case is **not** inferred from H(53)=12: the [corrected 53 proof, branch 3–4](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-corrected-finite-band/repair53/PROOF.md#branch-coverage-at-n53) constructs a free12 in that branch without an H(53) premise, through the checked 27-active star/square residual. Being free relative to Q implies ambient-free in G.

If Q admits a good coloring, add all ambient lone edges of Q to each color, yielding triangle-free color graphs with independence at most eleven, and with degrees at most 11. In each color the minimum degree is **at least r−50**, by the published R(3,11)≤50 ([Goedgebeur–Radziszowski, Theorem 7 and Table 7](https://arxiv.org/pdf/1210.5826)): a vertex of smaller degree leaves at least 50 nonneighbors, supplying an independent eleven-set to augment by the vertex. In fact the lower bound used here is d≥r−50, i.e. 3,4,5,6 for r=53,54,55,56. (At d=r−51 the outside size is exactly 50.)

For a vertex of degree d in one color, its anti-neighborhood has order r−1−d and independence at most ten. Removing its closed neighborhood loses exactly the sum of its open neighbors' degrees because that neighborhood is independent. Primary Table 7 bounds the residual edges from below by T_r(d); hence for e_i the size of color i,
```
Σ_{v adjacent u in color i} (11−d_i(v)) ≥ 11d_i(u)+T_r(d_i(u))−e_i
Σ_u (d_i(u)^2+T_r(d_i(u))) ≤ r e_i.
```
The affine decompositions d²+T_r(d)=a d+b+φ(d), exact for the displayed primary T, are as follows (arrays indexed from r−50 to 11):
```
r   a   b    φ
53  10  149  67,49,35,22,12,5,1,0,0
54  11  149  60,43,30,18,9,3,0,0
55  10  170  42,28,18,9,3,0,0
56   9  192  27,16,9,3,0,0
```
Here T_r is the initial segment of (237,222,209,195,182,170,159,149,138), starting with n=49 and descending. No edge lower bound for e(3,12,r) is needed in this proof. By handshake, the sum of both colors' φ penalties is ≤(r−2a)E−2rb where E=e_1+e_2.

Mark k vertices whose ambient-lone degree within Q is at most four; an F-active vertex has this property in G (Δ≤12, at least eight incident F-edges nonlone). At a mark, h=15−(d_Q+l)≥0, and its two color degrees sum to 15−h. If H is the sum of the marked h and B the unmarked combined deficit from 22, then
```
2E+H+B=22r−7k.
```
The exact minimum of the two φ values over degree pairs with sum≤15−h is
```
53: 17,24,34,44,57,70,84,98,116,134
54: 27,36,48,60,73,86,103,120
55: 27,36,46,56,70,84
56: 25,32,43,54.
```
Out-of-range h already contradicts the color minimum degree. The script verifies all affine identities and pair cap rows independently. At any retained F-wing for one deleted anchor, all common neighbors are erased: the kept neighborhood is independent, so none of the retained wing's neighbors in the anchor link can remain. Thus the wing loses the anchor and at least its F-codegree many neighbors; from Δ(G)≤12 it obtains h≥2, or h≥3 if its F-codegree is at least three (because d_Q≤12−1−codegree and l≤4).

## Numerical thresholds used

- **R53:** k=25 and four h≥2 (H≥8) force contradiction. Even the linear lower penalty ≥17k+7H gives ≥481, while E≤491 yields upper 409. Likewise k=24 and four h≥2 of which three are ≥3 gives H≥11, lower ≥485, E≤493 and upper 475. Raising k or any h only improves these comparisons. The exact pair array also gives the following other sufficient cases used below: k≥21 all marks h≥1 and four h≥3; k≥18 all h≥2 and four h≥4; k≥16 all h≥3 and four h≥5. These give contradictions by the same edge cap and actual penalty.
- **R54:** k=19 and five h≥2. The minimum penalty is 19·27+5·(48−27)=618, while E≤522 from H≥10 gives upper 612. In particular this strengthens the ordinary no-wing k21 cutoff.
- **R55:** k=14 and six h≥2. The minimum penalty is 14·27+6·(46−27)=492, while E≤550 and the penalty inequality forces E≥549. Every vertex requires total neighbor deficiency from 11 at least 560−E, since the one-color values 11d+T_r(d) are (292,288,286,283,281,280,280). An underlying neighbor contributes at most its combined deficiency, even if shared by both color neighborhoods. The k14 marks have baseline deficiency seven plus h, the unmarked combined deficits sum to B, and there are at most 56+B cross edges, since there are at most 56 lone ones and d_Q−l≤22−d_Q−l on each unmark.
  * At E550, H+B=12 forces exactly six h=2 and B=0. One mark cannot supply deficiency ten; zero also fails. Thus all 41 unmarks need at least two marks, requiring 82 cross edges, impossible.
  * At E549, H+B=14, hence B∈{0,1,2}. No unmark has zero marks (B≤2<11). At least 82−(56+B)≥24 unmarks have exactly one marked neighbor. If B=0, such a neighbor needs h≥4, and at most one mark can have h≥4 because six wings already consume twelve, leaving only two extra units. It can supply at most four cross edges. If B=1 it needs h≥3, again at most one, with at most four lone and one nonlone cross edges. If B=2 then H=12, exactly the six wings have h=2 and others h=0. Every one-mark unmark must receive all two unmarked deficiency units; in particular it must be adjacent to a fixed unmark of positive deficiency, which has degree ≤11. At most 11 one-mark unmarks are then possible. All three cases contradict ≥24.
- **R56:** k=10 and seven h≥2 are enough. The min penalty is 10·25+7·(43−25)=376; E≤574 yields upper 38·574−21504=308. The same contradicts any larger k.

A legal one-anchor cut keeping p=4,5,6,7 independent F-neighbors of anchor b deletes {b}∪(N_G(b) minus the kept set), at cost ≤13−p, leaving r≥49+p. Choose exact order r=49+p retaining all p wings and at least s−(13−p) actives, or more if convenient. Adding b to the resulting ambient-free 12-set is legal: all its retained neighbors are independent and incident by F-edges, and no other adjacency to b remains. This makes the R54 and R55 thresholds effective whenever s≥27 with p=5 or s≥21 with p=6, respectively. For p=7 R56 requires only s≥16. The stronger min-F-degree conditions with p=4 follow because d_F≥j gives marked l≤12−j and h≥j−8 everywhere, with an extra two units at each of the four protected wings. A J4 exists automatically when min F-degree≥9 by R(3,4)=9. In particular s≥30 for j9, s≥27 for j10, s≥25 for j11 feed the corresponding k thresholds above.

## Unconditional exclusion of support 34

If an active link admits an ambient-independent J4, its one-anchor R53 cut retains at least 25 active vertices and four h≥2 wings. Apply the R53 threshold. Otherwise every induced ambient link on N_F(b) has independence ≤3. Since it is triangle-free and min active F-degree≥8, R(3,4)=9 forces every active F-degree to equal eight; that ambient link also has max degree≤3 because its neighborhoods are independent. Hence F-codegrees are ≤3. Seymour's mean F-codegree≥3 forces them all equal three. Thus the ambient and F-links coincide and are cubic eight-vertex triangle-free links of independence≤3, hence Wagner links (the only other cubic type is cube, independent four). The original [locally Wagner atlas](https://github.com/pw/erdosproblemaday-verification/blob/e1a026a6425519b3bad53a1735df0af36dbca95e/151/k10b/locally/locally.py), independently audited by the [prior order-63 dossier](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-order63-complete/PROOF.md), yields only Paley17 and Fano flags21 for connected F, both good-colorable. Here F is connected on its support, since otherwise distinct connected components could be independently colored by minimality. No new atlas is required, and existence of an ambient extension does not alter the F-only locally-Wagner obstruction.

## Unconditional exclusion of support 33

The R54 ladder at support 33 forbids any ambient-independent J5 among F-neighbors of an active anchor. Thus F-codegree≤4: the common F-neighbors of an F-edge are G-independent by K4-freeness. If an ambient-independent J4 has three incident F-edges of codegree at least three, the 24 retained actives and four wings (three h≥3, fourth h≥2) satisfy the second R53 cutoff. Suppose no such J4 exists.

Call codegrees 2,3,4 low, middle, high. In any F-link at root b, a high mark v has four F-link neighbors, an ambient-independent J4. Their root incident edges therefore include at least two lows. Sum the high–low adjacency incidences over all F-links. The total is at least twice the number of high marks; at most twice the number of low marks, since a low mark has F-link degree two. Every F-edge is marked once at each endpoint. Hence the global counts H_edges≤L_edges. Seymour's mean F-codegree≥3 gives the reverse inequality. Consequently both bounds on the incidence sum are equalities: every high mark has exactly two low neighbors and every low mark has both neighbors high, in **every** link.

Any triangle with a low edge has both other edges high by applying this link rule at both endpoints of the low edge. For a high edge, its four triangles include exactly two with a low incident at its first endpoint, and two with a low incident at its second. Those cannot overlap, since no triangle has two low edges. Thus every triangle containing a high or low edge has exactly one low and two high edges. Color those edges low-red, high-blue. If there are any such edges, the remaining all-middle subgraph is proper and good-colorable by edge-minimality; no triangle mixes its edges and the other classes. Combining the colorings contradicts minimality. If there are no highs, Seymour forces no lows, so every edge is middle. Then any ambient-independent J4 qualifies; if none exists, the all-Wagner exclusion above applies. This proves all support 33, without a mixed atlas or a forced 3-anchor geometry.

## Replay and scope

`sha256sum -c SOURCE.sha256 && node ladder.js && lean -j1 Counts.lean`. Node exact heights and candidate count arithmetic; Lean 4.34.1 verifies scalar arithmetic only, separately from the witness selections and old classical/computational inputs. No old atlas is represented as newly rerun here. The new analytic high–low balance uses F-codegree≤4, not an unwarranted ambient codegree equality. Nothing here asserts the remaining support 21–32, the H(62)=13 value, order 61, or the whole #151 conjecture.
