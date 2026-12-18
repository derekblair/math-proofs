# Exact K5 quotient boundary for wheels with subdivided rims

Let F(r,S) be a labeled simple r-cycle with one extra apex, adjacent by actual edges exactly to the distinct rim positions S contained in Z/rZ, |S|≥3. The spokes are not subdivided, and there are no other edges. A quotient means identify vertex labels along a partition and then collapse parallel edges to their simple supports; discard partitions causing any loop. The exact classification is:

* r≤7: no profile has K5 as a simple quotient.
* r=8: exactly the profiles with |S|≥4 have K5 as a simple quotient.
* r≥9: every profile has K5 as a simple quotient.

No lower bound is asserted for homomorphism counting. The short-rim signed weighted hom theorem remains valid even in the 8-rim profiles whose ordinary injective counts have the K5 obstruction. The known fast ordinary 7-rim [2,2,3] profile belongs to the first item.

## Necessity for short rims

A quotient witness labels the apex by 0 (rename if needed) and the rim by 0,...,4 so adjacent positions differ, all spoke endpoints differ from 0, and the image edge set covers every edge of K5. The six edges among hues 1,2,3,4 must occur along the rim.

If 0 never occurs on the rim, this is a closed walk in K4 covering every edge. The resulting multigraph counts edges with traversal multiplicity. The six distinct K4 edges give degree 3 at every vertex; to make all four degrees even, repeated edges must flip each parity, needing at least two additional edge occurrences. Thus r≥8. If |S|=3, at most three edges incident to 0 are available via the spokes, so this case cannot give K5.

If 0 occurs on the rim, it gives at least two rim edge occurrences incident to 0, besides the required six distinct nonzero-hue edges. This immediately rules out r≤7. If r=8, equality forces exactly two rim edge occurrences incident to 0, hence exactly one 0-labeled rim position (no loop is allowed). The intervening rim walk on the four nonzero labels uses each of the six K4 edges once, an Euler trail in K4. This is impossible because K4 has four odd-degree vertices. Combining the two cases proves necessity.

## Finite bases and parity-preserving induction

The literal finite certificate in rim-apex-k5-spasm-witnesses.txt indexes each original spoke-position mask by hexadecimal bits (bit i is rim position i), with the ordered rim color string following it. Two independent local computations verify every base mask: globally enumerate all ordered nonloop closed walks of length r on the allowed colors and propagate valid masks; separately for each exact mask enumerate restricted-growth unordered set partitions with the apex placed in block 0, then check loops and the ten distinct simple quotient edges at the leaf. On both replays the coverage table is:

* r=8 and exactly 4 spokes, 70/70, no rim hue 0 (6,564 walks tested).
* r=9 and exactly 4 spokes, 126/126, no rim hue 0 (19,680 walks).
* r=9 and exactly 3 spokes, 84/84, rim hue 0 permitted only at nonspokes (262,140 walks).
* r=10 and exactly 3 spokes, 120/120, rim hue 0 permitted only at nonspokes (1,048,580 walks).

The certificates are rooted/indexed; no rotation or reflection is assumed in the finite checks. The walk totals also have standard color-matrix form (q−1)^r+(-1)^r(q−1) for q allowed hues.

For |S|≥4, mark any four of the original spoke positions, ignoring extra spokes temporarily. For r≥10 two adjacent rim positions not marked exist: otherwise the cyclic number of unmarked positions would be at most the number of marked positions, yet r−4>4. Delete those two adjacent unmarked positions, join the exposed neighboring positions, and keep the marked positions with their inherited cyclic order. Repeat to attain r=8 or r=9, preserving parity of r and not deleting a marked position. Apply the finite witness with four required spokes, whose rim labels are all nonzero. Reverse deletions one at a time, indexed by original positions: if the exposed predecessor and successor currently carry different hues u,v, restore the two deleted positions between them with respective hues v,u. This replaces the labeled edge sequence u,v by u,v,u,v, preserving the entire simple rim edge set and creating no loops. All inserted labels are nonzero, so all ignored spokes can now be restored without creating loops or removing an edge. The witness meets all original spoke requirements. For |S|=3 and r≥11, the same deletion exists because r−3>3. Reduce to the 9 or 10 base according to parity. Restore the two adjacent nonspokes as above; a repeated 0 at a reinserted position is harmless since neither position is a spoke. This completes the classification.

Plain Node replay: node rim-apex-k5-spasm-check.js. Expected independent positive total 400 base profiles; it also checks the exact finite counts for every r=3,...,8 and every possible |S|≥3 against the stated classification. All 400 indexed witnesses are listed in the text sidecar.

## Constant-query exact sparse reduction, attributed

Fix any of the K5-bearing patterns F. On unweighted loopless simple hosts G, graph motif partition inversion gives
I_F(G) = sum_H a_H Hom(H,G),
where I_F is the number of labeled injective maps, H runs over all connected simple graph types on at most |V(F)| vertices, and a_H is the sum over all independent-block partitions of F that produce simple type H, weighted by
mu(pi)=product_B (-1)^(|B|−1)(|B|−1)!.
Thus every partition contributing to a_K5 has sign (-1)^(|V(F)|−5), and at least one exists. In particular a_K5 is a nonzero integer. If the oracle instead reports ordinary non-induced copies, multiply by |Aut(F)| to obtain I_F. The classical quotient-basis reduction is due to Curticapean–Dell–Marx, https://arxiv.org/abs/1705.01595, the summand-extraction Lemma 3.6 and the Hom-matrix Lemma 3.3; here the new scope is the complete per-profile quotient classification and its explicit sparse-edge implication.

For completeness, enumerate all connected simple types H_i up to |V(F)| vertices, including the singleton, ordered lexicographically by vertex count then edge count, resolving ties arbitrarily. Their square matrix M[i,j]=Hom(H_i,H_j) is invertible over Q: classify each hom by its image graph on the visited vertices with **only the traversed edges**, and count surjections onto both vertices and edges followed by injective hom maps, divided by the number of image graph automorphisms. Thus M=S diag(1/Aut) J where S[i,k] counts vertex-and-edge surjective maps, and J[k,j] counts vertex injective maps. S is lower triangular and J is upper triangular, with positive diagonal Aut(H_i); same-order and same-size maps attaining both counts are isomorphisms. Connected types suffice because image graphs of connected inputs are connected. This proves the claimed invertibility directly.

Use the categorical/tensor product G × H_j (pairs of vertices, edges when both projected edges exist) as a query. Its simple undirected edge count is exactly 2 m(G) m(H_j), and product construction takes O(m(G)) for the fixed pattern after discarding isolated host labels. There are only constantly many j. Hom(H_i,G × H_j)=Hom(H_i,G) Hom(H_i,H_j) by projection bijection. Accordingly the oracle vector I_F(G×H_j) is M^T times the column whose i-th entry is a_i Hom(H_i,G). Invert over Q with fixed constants, then extract the K5 coordinate and divide by 120 a_K5 to recover the ordinary five-clique count. Constants depend only on F; all resulting scalar counts have O(log(m+2)) bits and fixed linear recombination is word-RAM/polylog overhead. The entire overhead outside constant oracle calls is O(m polylog m), no graph densities are promised.

This is one-way, ordinary **exact count** hardness relative to ordinary exact K5, neither unconditional time lower nor a converse. It applies in particular to the all-ones special case of an ordinary exact signed-weighted injective oracle. It does not reduce K5 to F-hom counts: those are the single hom-basis element without the partition correction. An O(m^(2−δ)) ordinary F algorithm for any fixed positive δ would give sparse exact K5 at the same exponent up to polylogs, hence a truly sub-n^4 dense exact K5 count. If one separately assumes no truly sub-n^4 dense **exact five-clique counting** algorithm, it rules out that ordinary rim algorithm; this is not advertised as a known unconditional lower bound or an appeal to a current detection hypothesis. The historical detection hypothesis is precisely Hypothesis 1.1 in https://arxiv.org/html/2307.15871v2, but https://arxiv.org/html/2611.09764v1#S6 reports an unspecified improvement over the rectangular original benchmark for finding K5, not an exact weighted sparse counting transfer. No inference about present-day optimal detection exponent, new count upper bound, or publication priority.
