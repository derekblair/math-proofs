# Excluding support 32 at order 62 by one-anchor deletion share

**Theorem.** Let G be K4-free on 62 vertices with Δ(G)≤12. If a selected edge-minimal triangle-Ramsey core F has support size exactly 32, G contains an ambient-free 13-set. An ambient-free set has no G-triangle and no edge of G that is in no G-triangle. With the existing support≥33 results and the prior Bikov–Nenov lower cutoff, this leaves supports 21–31, not a solution of the order-62 case or the H=13 band. The proof is a count of **actual** active deletion and retention; it does not assume existence of four codegree-three wings or any three-anchor cut. It is also independent of the separate profile certificate for four strong wings.

## Input and scalar thresholds

Use the pinned [one-anchor support33–34 argument in PR #179](https://github.com/derekblair/math-proofs/pull/179) (source pack SHA-256 b181e29961bae8d31576e7b3bee39a071f409516317d4dc3a81f9ba6ccdef9e0). The prior minimal-core facts used there give min active F-degree≥8, F-codegree≥2 on every F-edge, and Seymour's T(F)≥|E(F)|. A G-edge is ambient lone if it lies in no G-triangle; at any active vertex the ambient-lone degree is at most 12−f, where f is its F-degree, because every F-edge is nonlone. These inequalities also hold after restricting to induced residuals.

For an induced R53 or R54 with no ambient-free 12-set, Δ(R)≤11 by the open-neighborhood bound. Use Palomar's pinned noncolorable routine for r54 and the [separate corrected noncolorable order-53 proof](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-corrected-finite-band/repair53/PROOF.md#branch-coverage-at-n53). The latter branch constructs free12 and does not require the unknown equation H(53)=12. Otherwise a good edge 2-coloring augmented with all ambient lone edges in each color gives triangle-free colors of independence≤11. The prior one-anchor argument, using primary [Goedgebeur–Radziszowski Table 7](https://arxiv.org/pdf/1210.5826), supplies the following scalar inequalities for k marked vertices of residual ambient-lone degree≤4. Set h(v)=15−d_R(v)−l_R(v), H=Σ_marks h, and E total edges of the two augmented colors. At R53:
```
2E≤1166−7k−H,   17k+7H≤33E−15794.
```
These prove a contradiction at (k,H)=(23,17),(24,11),(25,8) and any coordinatewise larger pair. Specifically the lower penalties are respectively 510,485,481, while the upper penalties are 508,475,409. We can use **all** surviving active vertices as marks because the inequalities are valid for larger k. At R54 the corresponding no-wing scalar inequalities are
```
2E≤1188−7k,    27k≤32E−16092.
```
At k≥21 they contradict (lower567, upper548 at k21). These input inequalities already hold with actual residual degree, not a degree of the original G.

## First eliminate large ambient codegrees everywhere

If some G-edge has five common neighbors, choose any five of them as J at one endpoint b. They are G-independent by K4-freeness, and each edge from b to J is ambient nonlone. The legal single-anchor deletion D of b and all its G-neighbors other than J has size ≤8. It leaves ≥54 vertices including at least 32−8=24 active vertices. Take a 54-vertex residual with at least 21 such marks and use the R54 bound, then add b to free12. All retained neighbors of b lie in the independent nonlone set J, so this addition preserves ambient-freeness. This works even if b or some common neighbors are outside F-support. Therefore we may assume **every ambient G-edge has at most four common neighbors**, not just F-edges.

## Actual deletion-share bound for an arbitrary active center

Now let b be any active vertex of degree f=d_F(b) that admits an ambient-independent four-set J⊆N_F(b). Put K=Σ_{w∈J} c_F(bw)≥8; c_F is F-codegree. As before use D={b} ∪ (N_G(b) minus J), so |D|≤9. If d_G(b)≤11, then |D|≤8 and the same generic R54 k≥21 bound applies immediately as above. Thus the R53 branch only needs d_G(b)=12 and |D|=9; **no extra vertex is padded into D**. Write p for the number of active vertices in D, q=32−p for surviving active vertices, and S for the entire support of F. Since b itself is active, D∩S contains p−1 ambient neighbors of b. Choose a 53-vertex residual containing **all q surviving active vertices**, which is possible as r≥53 and q≤32. All four wings survive, since there is just one deletion block. If there is no ambient-free 12-set, assume Δ(R)≤11 as above, and let H be the sum of the resulting deficits on those q marks.

The total global degree surplus of the core is A=Σ_S(d_F−8)≥0, of which A_D lies in D. Let D*=D∩S. Every active deleted neighbor of b has at most four G-neighbors within N_G(b), by the ambient codegree restriction above. All the K F-link edges from J to their F-common neighbors with b occur between J and D* minus {b}: no common neighbor can be in J by independence, and each common neighbor is active. Consequently summing link-degree incidences on D* minus {b} gives
```
2 e_F(D* minus {b}) + K ≤ 4(p−1).
e_F(D*) ≤ (f−4) + (4(p−1)−K)/2.
```
There are exactly f−4 F-edges from b into the other deleted active vertices: all of its F-neighbors were in N_G(b), only J was kept. The sum of F-degrees on D* is 8p+A_D. Thus the F-cross edge count X from D* to S minus D* satisfies
```
X ≥ 8p+A_D −2[(f−4)+(4(p−1)−K)/2] = 4p−2f+12+K+A_D.
```
For any retained active u, let x_u count its F-neighbors in D*. Its residual degree is at most 12−x_u and its residual lone degree at most 12−f(u). Hence h(u)≥f(u)−9+x_u. This lower bound may be negative for an individual u, but remains valid and sums. Alternatively Δ(R)≤11 gives the stronger individual formula h(u)≥f(u)−8+max(0,x_u−1). Summing the first formula and using Σ_retained x_u=X gives the actual shared-deficit bound
```
H ≥ (A−A_D) + X − q ≥ 5p−2f−20+K+A.
```
The cancellation of A_D is important: we do not assume where the higher core degrees are located after the cut.

Separately every wing in J loses its anchor plus all c_F(bw) common F-neighbors, so d_R(w)≤12−1−c_F(bw), l_R(w)≤4, and h(w)≥c_F(bw)≥2. In particular H≥8 without the shared-deficit estimate. Whenever the estimated H≥5p−28, the cut is successful: p=9 leaves q23,H≥17; p=8 leaves q24,H≥12; p≤7 leaves q≥25,H≥8 by the four actual wings. The 53-residual then gives free12, and adding b gives free13 as before.

## Exhausting the core-degree possibilities

1. **Any degree-eight active center with a J4 already succeeds.** With f=8, K≥8 and A≥0, the shared bound gives H≥5p−28. Thus in any putative counterexample every degree-eight active center has ambient link G[N_F(b)] of independence at most three. This link is triangle-free; consequently its maximum degree is at most three, since every vertex neighborhood is independent. Thus no F-edge of F-codegree four can be incident with a degree-eight active vertex (its F-link degree would exceed three).
2. **At least two higher-degree active vertices.** Choose the minimum F-degree f>8 among them for b. By R(3,4)=9 its triangle-free ambient link on its F-neighbors has an independent J4. The global surplus satisfies A≥2(f−8), so the shared bound again gives H≥5p−28. This closes without requiring any of the four wing codegrees to exceed two.
3. **Exactly one higher-degree active vertex.** No F-codegree four is possible, since every F-edge has at least one degree-eight endpoint and that endpoint's ambient link has maximum degree three by step 1. All F-codegrees are ≥2 and ≤3, so Seymour's mean at least three forces them all equal three. Choose the unique high-degree center b and an independent J4 as above. Then K=12, A=f−8. The bound becomes H≥5p−f−16≥5p−28 because f≤12.
4. **No higher-degree active vertex.** All degrees equal eight; all F-codegrees are ≤3 by step 1 and equal three by Seymour. Thus each F-link is cubic of order eight, and its ambient induced link equals it (ambient maximum degree is three). Its independence is at most three, so each is Wagner, not the cube. The [original locally Wagner atlas](https://github.com/pw/erdosproblemaday-verification/blob/e1a026a6425519b3bad53a1735df0af36dbca95e/151/k10b/locally/locally.py) and independently replayed [order-63 obstruction](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-order63-complete/PROOF.md) apply: only Paley17 and Fano flags21 are connected locally Wagner outputs, both good-colorable (and neither has this support size). F is connected on its support, because otherwise the proper components have good colorings by minimality, combining to a coloring of F. This is the existing atlas and is not newly rerun here.

The cases cover every support32 core. The proof uses no assumed exact R(3,11)/R(3,12), no lower-order support presumption, and makes no new claim about supports 21–31.

## Replay

`sha256sum -c SOURCE.sha256 && node counts.js`. Node exact scalar controls only; graph-theoretic incidence proof and historical sources explicitly separated. No end-to-end Lean or priority claim.
