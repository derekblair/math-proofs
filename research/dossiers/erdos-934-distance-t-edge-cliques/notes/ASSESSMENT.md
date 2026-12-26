# Erdős #934 (distance t ≥ 3): first assessment, 2026-12-05 (internal, unreviewed)

## Status of the problem (literature check, 5 Dec 2026)
- Upper bound: ω(L(G)^t) ≤ (3/2)Δ^t for every t (Cambie–Cames van Batenburg–de Joannis de Verclos–Kang (CCJK), SIAM J. DM 2022).
  It is still the best bound for t ≥ 3 (KMP arXiv:2607.02698 says so in July 2026; the erdosproblems.ai wiki for #934, updated Oct 2026, lists no improvement).
  Older bounds: 1.75Δ^t + O(Δ^{t−1}) in general and Δ^t + O(Δ^{t−1}) for bipartite G (Dębski–Śleszyńska-Nowak, SIAM J. DM 2021); Δ^t for C_{2t+1}-free G (CCJK).
- Lower bounds:
  - lim inf h_3(Δ)/Δ³ ≥ 253/225 ≈ 1.124 (KMP, using O4 and the truncated Witt graph in projective-plane blow-ups; preprint).
  - h_t(Δ) ≥ (1−o(1))Δ^t for all t (Cames van Batenburg–Korsky, arXiv:2608.03965; preprint).
  - h_3(4) = 71 is claimed (Zenodo + Lean, unreviewed).
- So for t = 3 the leading constant is somewhere in [1.124, 1.5]. For t ≥ 4 it is in [1, 1.5].
- The area is active (KMP Jul 2026, CvBK Aug 2026). Any upper-bound improvement below 3/2 would be new.

## Why 3/2 is hard to beat locally
- CCJK prove 3/2 through a one-root local statement (their Prop. 13). Fix v of maximum H-degree j and count edges by BFS layers from v. Every edge of H must be within distance t−1 of every edge at v.
- The constant 3/2 comes from Claim 14, applied to H-edges inside the last layer A_t. Equality holds iff every last-layer vertex a has w(a) = m(a) = j/2 and q(a) = j/2: half of its H-edges go up and half stay inside the layer, and the two endpoints of an in-layer edge reach complementary halves of N_H(v).
- CCJK note that the exact local maximum is attained for even Δ, so the local problem is tight at 3/2. As for FP at t = 2 (3/2 → 4/3), an improvement must use global information.

## Forced near-extremal structure (heuristic stability, from the CCJK equality analysis)
If |E(H)| ≥ (3/2 − δ)Δ^t, then up to o_δ(1) errors:
- j ≈ Δ;
- H is nearly Δ-regular with n ≈ 3Δ^{t−1} vertices;
- from every vertex the graph is tree-like to depth t−1, with ≈ Δ^{t−1} vertices at distance t−1 and ≈ 2Δ^{t−1} at distance exactly t;
- every non-backtracking walk of length t ends at distance t, and every vertex at distance t is joined to v by Δ/2 internally disjoint geodesics.

In other words, the graph is approximately distance-regular with intersection array {Δ, Δ−1, …, Δ−1; 1, …, 1, Δ/2}. For t = 3 this is exactly realised at Δ = 4 by the Odd graph O4 (array {4,3,3;1,1,2}, 70 edges, which equals the CCJK local maximum for Δ = 4: 4 + 12 + 54 = 70). For t = 2 the analogous array {Δ,Δ−1;1,Δ/2} is C5 at Δ = 2. There the asymptotic obstruction is the CGTT classification of triangle-free 2K2-free graphs.

## Consistency checks (none gives a contradiction, so naive counting will not work)
- Vertex, edge and ball counts are consistent. From any edge e the ball of radius t−1 has about 2Δ^{t−1} vertices, its complement (about Δ^{t−1} vertices) is H-independent, and the ball contains about Δ^t/2 sphere–sphere edges.
- C_{2t} counts and closed non-backtracking walks are consistent.
- The leading-order spectrum is consistent: Δ once, an eigenvalue ≈ −(Δ/2+1) of bounded multiplicity (→ 32 for t = 3), and the rest at ±√Δ.
- Exact distance-regular graphs with array {Δ,Δ−1,Δ−1;1,1,c3}, Δ/2 ≤ c3 < Δ: eigenvalue-multiplicity integrality holds only at Δ = 4, c3 = 2 (O4) for Δ ≤ 1000 (scripts/drg_scan2.py). Krein q^2_{33} < 0 for Δ ≥ 8 (scripts/krein.py).
  But these obstructions are not robust as Δ → ∞: the Krein values and the bulk Krein mass go to 0, so the robust absolute-bound rank argument gives only rank ≳ 31.
  [Update, later the same day (APPROACH2_T3.md): in the normalization sign(q^2_33) = sign(Σ_h k_h u_3(h)²u_2(h)), the violation is first order inside that sum (ratio → −9/8), so it is not a cancellation artefact. What is missing is a robust transfer to approximate structures, not the size of the violation.]
  So exact distance-regular extremal graphs do not exist, but this does not yet rule out approximate ones.

## Candidate approaches (ranked)
1. **FP-style edge-rooted argument with bipartite pieces plus induction on a distance-t Ore-type parameter.**
   - At t = 2 this is what beat the local 3/2. For t ≥ 3 the bipartite case is already Δ^t + O(Δ^{t−1}) (Dębski–Śleszyńska-Nowak), and the 1/2 excess comes entirely from (2t+1)-cycles through the root.
   - Needs: (a) the right Ore-type parameter σ_t, for example max over H-edges of the number of vertices within distance t−1; (b) a bipartite statement with that parameter; (c) a reduction like FP Thm 1.9.
   - Most promising, because it reuses machinery that is proven to work, and the t = 2 tooling (PR #307) carries over.
2. **Stability plus a structural contradiction**, in the style of CGTT's classification: show that the approximately distance-regular {Δ,…,Δ−1;1,…,1,Δ/2} structure cannot exist for large Δ. That would give (3/2 − c_t)Δ^t. Counting and leading-order spectrum are consistent, so this needs a genuinely new idea, for example analysing types U(a) ⊂ N(v) across two roots.
3. **Robust spectral (Delsarte/Krein) route.** The exact obstruction (Krein q^2_{33} < 0) vanishes asymptotically in the q-normalization. [Update: see the bracketed note above and APPROACH2_T3.md; this is now the main candidate route.]

## Concrete next steps
- Formalise the stability lemma (near-extremal ⇒ the structure above) rigorously from CCJK's proof. This is routine and gives a citable partial statement.
- Try approach 1 at t = 3. Write down the edge-rooted decomposition L_0 = {x,y}, L_1, …, L_t, find the bipartite pieces, and test with small cases (O4, Witt-type graphs) whether a σ_3-type bound is plausible.
- One short Neon brainstorm on approach 1 versus approach 2, once the agy slot is free (it was left free tonight for the Δ=9 Final review).
