# R40 with thirteen low-lone vertices and four units of deficit

This is a scoped strengthening of the separate **three-anchor** transfer in K4-free Erdős #151. It does not assume or prove any exact R(3,10), R(3,11), R(3,12), or the whole H=13 band.

## Residual theorem

Let Q be an induced 40-vertex graph in an ambient K4-free graph G. An edge is ambient lone if it lies in no triangle of G, and a vertex set is ambient-free if it contains no G-triangle or ambient lone edge. Suppose we can mark 13 vertices x whose ambient-lone degree l(x), counted **inside Q**, is at most four. The theorem is that Q has an ambient-free 10-set whenever
```
sum over marks x of (13 − d_Q(x) − l(x)) ≥ 4,
```
or when there are at least 14 vertices of residual lone degree at most four (the existing [14-mark theorem](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-order62-support/PROOF.md)). In applying the new statement one may assume d_Q≤9, since otherwise a neighborhood already gives 10; thus each summand is nonnegative. Four marked vertices of residual degree ≤8 are sufficient.

Suppose Q has no ambient-free 10-set. Its open neighborhoods are ambient-free: K4-freeness rules out triangles inside them, and each of their edges is in a triangle through the center. Thus Δ(Q)≤9. The [pinned Palomar noncolorable H10 routine](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/ThroughTen.lean#L1030-L1120), used as in the existing R40 proof, gives a Q-free 10-set if Q fails to admit a good edge coloring (no monochromatic triangle), using the known R(3,8)≤28 premise and the seven-vertex link-extension premise H4. The latter also has a separate exact exhaustive [local verification](../erdos151-r47-fifteen-low-lone-vertices/PROOF.md) in this branch. A Q-free set is necessarily ambient-free, since a G-lone edge in Q is Q-lone. So let H_A,H_B be the two good color graphs, each augmented by all ambient lone edges. Both remain triangle-free and have independence ≤9 (any independent set in either would be ambient-free). By R(3,9)=36, each degree is at least four: if d≤3 then there are at least 36 nonneighbors, with an independent 9-set to which the original vertex can be added. Maximum degree is at most nine.

Use the exact entries of [Goedgebeur–Radziszowski Table 4](https://arxiv.org/pdf/1210.5826) for the minimum edges with independence <9 on orders 35,34,33,32,31,30, and their R(3,9) theorem. Their Table 5 also gives the old lower bound of 161 edges for each augmented color at order 40, independence <10, but the main scalar contradiction below does not need this last bound.

For a vertex of degree d in a color, erase its closed neighborhood. The resulting graph is triangle-free, with independence <9, order 39−d, and loses exactly the sum of its open neighbors' degrees because that neighborhood is independent. Summing these constraints gives
```
sum_x (d(x)^2 + T(d(x))) ≤ 40 e,
T(4..9) = (140,129,118,104,95,86),
d² + T(d) = 8d+95+φ(d),  where φ(4..9) = (29,19,11,2,0,0).
```
Therefore a color's penalty satisfies sum_x φ(d(x))≤24e−3800. At any mark, write h=13−d_Q−l; the two augmented degrees sum to 13−h. Each lies between four and nine, and the finite arithmetic inequality is φ(d_A)+φ(d_B)≥13+8h. Put H=sum over the 13 marks of h, E=e_A+e_B. The combined degree cap is 13−h on the marks and 18 elsewhere. Thus
```
169+8H ≤ 24E−7600,    2E ≤ 655−H.
```
If H≥4, the first inequality forces E≥326 and the second E≤325, contradiction. This proves the scalar theorem.

## Geometry: keeping actual wing vertices rather than merely subtracting quotas

Assume Δ(G)≤12. Choose a center b and an ambient-independent set J⊆N_F(b), where F is a selected minimal triangle-Ramsey core and every relevant F-edge has F-codegree at least three. Take distinct leaves a,c∈J. At each leaf j the ambient codegree d_j of bj is the number of their common ambient neighbors. Let A,C be the corresponding F-neighbor pools of the leaf **outside the full ambient closed neighborhood of b**. For d_j=3 the respective pool has size ≥4 because the leaf's active F-degree is ≥8; for d_j=4 it has size ≥3. Every such pool is triangle-free by K4-freeness and admits an independent pair.

Choose independent pairs P_A⊆A, P_C⊆C. Delete the union D of the following three blocks:
```
D_b = N_G[b] minus J,
D_a = N_G[a] minus ({b} ∪ P_A),
D_c = N_G[c] minus ({b} ∪ P_C).
```
Every anchor is deleted. Exactly the independent retained sets are upper bounds on any residual adjacency to their respective anchors, and all those retained adjacency edges are F-edges, hence nonlone. Also neither leaf is adjacent to the other. Every triangle involving an anchor is excluded after adjoining the anchors to an ambient-free residual set: for a single anchor use its independent retained neighbors; for two anchors, no residual vertex is adjacent to both ends of either actual anchor edge, since the leaf-side retained pairs lie outside N_G[b]. Any lone-edge failure involving an anchor is excluded as well, including the two anchor F-edges. Thus adding the anchors is legal.

Set K=(N_G(a)∩N_G(c)) minus N_G[b] and t=|K minus (P_A∪P_C)|. The two leaf blocks overlap outside the center block on these t vertices. Each leaf block otherwise already overlaps the center block on all d_j ambient common neighbors of that leaf and b, none lying in J by its independence. Therefore
```
|D| ≤ 37 − |J| − (d_a+2) − (d_c+2) − t.
```
The number of distinct leaf-side wings actually surviving the **union** of blocks equals
```
s = 4 − |K∩(P_A∪P_C)| = 4 − |K| + t.
```
Indeed the four pair slots contribute one surviving distinct vertex for each exclusive selected neighbor; a common neighbor selected on only one side is erased by the other side, and one selected on both contributes a single instead of two slots. Both effects subtract one for each distinct selected common neighbor. These wings are disjoint from J and from the anchors. The |J|−2 unselected center wings also truly survive: they are in neither leaf neighborhood by J's independence.

In particular in each of the following known branch types we can choose pairs so that either |D|≤21 or |D|≤22 and at least four distinct actual wings survive.

* **Both ambient codes 3 and |J|≥5.** The nominal bound is 22 or better. If K is empty all four leaf wings survive. Otherwise omit any fixed z∈K from both pairs, creating at least one unit of overlap; each pool originally had at least four, so at least three remain after omission and some pair is independent.
* **Codes 3 and 4 with |J|=4.** Nominal cost is 22. If some x∈K can be omitted from a pair at the code-four leaf, also omit it from a pair at the code-three leaf and save one. Otherwise every pair at the code-four leaf contains all of K, so |K|≤2 and s≥2 for any pair choices. The center provides two further wings.
* **Both codes 3 with |J|=4 and K nonempty.** The original single-overlap argument gives t≥1. If |K|≤3 this guarantees s≥2. If |K|≥6 every pair choice has t≥2. For the only other sizes, |K|=4 or 5, one can simultaneously omit two common vertices from both pairs, as proved below.
* **Codes 4 and 4 with |J|≥4, or any preceding branch with smaller nominal cost.** Nominal cost is already at most 21.

For the simultaneous omission at |K|=5, a side whose pool has at least five vertices is unrestricted, since at least three remain after omitting any two. A constrained side therefore has exactly four pool vertices, so it misses some vertex of K. Choose a two-set meeting the missed sets on both constrained sides (if their chosen missed points coincide, add any other vertex). Each constrained side retains at least three pool vertices after this deletion. For |K|=4, again ignore any side with pool size≥5. If each remaining four-vertex pool meets K in at most three vertices, the two intersections forbid only omitted pairs wholly contained in those intersections. Two three-subsets of a four-set cover at most five of its six pairs. If one constrained pool equals K but the other misses x∈K, omit x and a y whose complement K minus {x,y} is independent; the other three vertices are triangle-free, so such a pair exists. If both pools equal K, simply omit the complement of an independent pair in their **same induced graph** G[K]. The pool order and pair choices do not need to preserve any original witness z: the replacement overlap of at least two gives the stronger deletion budget directly.

Finally each genuinely surviving wing is marked by its F-edge to its anchor, and all common neighbors of the wing and that anchor are erased: if any remained, the anchor would have adjacent retained neighbors. Thus when the F-edge codegree is at least three, the wing loses at least four distinct neighbors, namely the anchor and three common neighbors. Since the original ambient degree is at most 12, its residual degree is at most eight. This is the promised four units of deficit, not simply four retained vertex quotas.

## Transfer and strict scope at order 62

For any above legitimate three-anchor cut at n=62, a selected minimal core with support at least 35 leaves at least 14 active vertices if |D|≤21; choose a 40-residual retaining them and apply the old theorem. When |D|=22, it leaves at least 13 actives and the four genuine wings. Take all four plus enough other actives inside a 40-residual. All marked actives have lone degree≤4, since at least eight incident F-edges are nonlone. The four actual wings give H≥4, and the new scalar theorem applies. Adding the anchors gives an ambient-free 13-set.

This improves **from support ≥36 to support ≥35 for any chosen core with minimum F-edge codegree at least three**, using the structurally compatible stars from [the previous order-63 proof](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-order63-complete/PROOF.md). Source audit:
1. The pre-branch high ambient-codegree edges are handled at n62 by the independent improved R47 result or R48, not by the present R40 claim. For ambient codegree five the published #179 anti-pair cut at each endpoint has cost at most 15, and support≥35 leaves more than the requisite 15 active vertices; ≥6 is already excluded. This leaves ambient F-edge codegrees ≤4.
2. In the exact F-cubic analysis the prior cases are J of size five, a J4 with shared ambient-outside neighbor (hence nonempty K) if both wing ambient codegrees are three, or a J4 using an ambient four wing and one other. The exceptional all-locally-Wagner/Petersen conclusions use their prior direct arguments, not a new deletion.
3. When min F-codegree≥3 and some F-edge has F-codegree four, use its four common F-neighbors as J. In the opposite vertex's F-link each common neighbor has at least two other neighbors besides the center: these four sets cannot be disjoint in the at most seven additional positions. Choose two defining this overlap as leaves. If the shared witness is ambient adjacent to the center, a wing has codegree four; otherwise it belongs to K. Either matches the audited geometry above.
4. This statement does not cover the mixed minimum-codegree-two sector, prove all support 35, establish the generic 13-mark R40 threshold, or conflate R40 with two-anchor R47. No other order, end-to-end Lean formalization or historical priority claim.

## Replay

`sha256sum -c SOURCE.sha256 && node check.js && lean -j1 Counts.lean`. Node audits the integer table and finite omission-set cases plus the exact survivor identity. Lean 4.34.1 verifies the scalar table, bounds and survivor inequality with standard axioms only; semantic geometry and the primary Ramsey computations are separate inputs.
