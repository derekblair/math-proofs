# PROOF_K4D10 — k = 4, Δ = 10, target |C| ≤ 49  (native, Neon review pending)
**Status 2026-12-02:** superseded by the unconditional Lean proof K4D10Z.Thm (`c8free_strongClique_le_d10`); the text below is the
historical exposition, and its "NOT Lean-ready" / "No Lean" / "not unconditional yet" notes are historical. Known prose slips:
CRITIQUE_K4D10.md, Neon #269 errata N9.
Revision 2 (2026-12-01 ~15:45 PST; rev 1 ~14:05). Hand arguments + computer certificates (relaxations). NOT Lean-ready (CRITIQUE E3).
Framework as K4D11 §0 with Δ = 10; violation means |C| ≥ 50.

## A. Lemma K7C. G C8-free, Δ(G) ≤ Δ (≥ 7), C strong clique. If |K| = 7, G[K] = K7 − M with |M| ≤ 3, τ(C[K]) ≥ 3, then
|C| ≤ 7(Δ−3).  (i) v ∉ K has ≤ 1 neighbour in K (K7 − M Hamilton-connected, HC7-3). (ii) every C-edge meets K: a C-edge
ab disjoint from K needs N_K(a) ∪ N_K(b) (≤ 2 vertices) to be a vertex cover of C[K]. (iii) |C| ≤ e_C(K) +
Σ_K (Δ − deg_{G[K]}) ≤ 7Δ − e_G(K) = 7(Δ−3) + |M|. (iv) for uv ∈ M, u and v do not both have C-edges leaving K:
C-edges ua, vb with a, b ∉ K need a = b, u~b, v~a (all give a vertex with 2 K-neighbours, contra (i)) or a~b, and
u a b v + a 6-vertex v–u path of K7 − M is a C8. So a vertex cover Z of M has no C-edges leaving K, losing
Σ_Z (Δ − 6 + d_M) ≥ Δ − 6 + |M| ≥ |M| + 1. ∎  Path facts: checks/k7c_paths.py (bad = 0).
Corollary: any 7-set spanning ≥ 18 C-edges gives |C| ≤ 49 (e_C ≥ 12 ⇒ τ ≥ 3).
**Lean (2026-12-01 22:35 PST; native, Neon review pending).** Lemma K7C is a Lean theorem, `K4D10M.K7.k7c` (lean/src/K4D10M/K7Count.lean),
standard axioms. Hypotheses: SC G C, G C8-free, Δ(G) ≤ Δ with Δ ≥ 6, |K| = 7, ≤ 3 non-adjacent pairs in K (`Miss3`), and
τ(C[K]) ≥ 3 (every ≤ 2-set misses a C-edge inside K). Conclusion: |C.edgeFinset| ≤ 7(Δ − 3). HC7-3 (`k7_ham`) and the 6-vertex
paths (`k7_p6`) come from the PathCert checker: 42 kernel-checked certificate trees on 7 vertices with ≤ 3 non-edges,
9,240 leaves cut into 168 parts of ≤ 90 leaves. Steps (i), (ii) and (iv) are `k7c_i`, `k7c_ii` and `k7c_iv`. The counting (iii) is
done in ordered pairs: 2|C| = Σ_K c_K + 2Σ_K c_out, and Σ_{K−Z} d_N ≤ Σ_Z d_N for Z = {c_out = 0}. It gives |C| ≤ 7(Δ − 3)
directly; the strict "+1" in (iv) is not needed.

## B. Lemma K4P. U ⊇ {x,y,z,w,v}, G[{x,y,z,w}] = K4, v ≁ x,y,z,w, R_t := N_ext(t) ∩ N_ext(v) with |R_t| ≥ 3 for all four
and Σ|R_t| > |N_ext(v)|. Then C8: some c ∈ R_x ∩ R_y; pick a ∈ R_z ∖ {c}, b ∈ R_x ∖ {a,c}: v a z w y c x b v.
(Sharp lemma: |R_t| ≥ min(n_t, n_v) − 2.) Used for (6,1) G[U] = K4+2K1 [erratum E38: earlier text said F], n = (7,7,7,7,3,10) [Σ ≥ 20 > 10] and the
(5,·) star class F = K1,4, n ∈ {(7,7,7,7,≥9), (6,7,7,7,10) and perms} [Σ ≥ 19 > 10].

## C. Small cells. (4,2), (5,0): |C| ≥ 50 forces e(G[U]) = 0, n ≡ 10 ⇒ F ⊇ C4 with realizers ≥ 8 ⇒ C8.
(3,3): forces a 7-vertex component with ≥ 20 C-edges ⇒ K7C. (3,4)[2,2]: two K5 components; cross strong-cliqueness
forces two independent cross G-edges ac, bd and a C8 (5-vertex a–b path in one K5 + 3-vertex d–c path in the other).

## D. (2,5). e(H−U) ≥ 30: [3,2] ⇒ 7-comp ≥ 20 ⇒ K7C; [5] ⇒ (geng, §F) Q = K6·K6 (blocks B1, B2, cut vertex s,
deg_Q s = 10), e(G[U]) = 0, n_x = n_y = 10. x ≁ s (s full). x has no neighbours in both B1−s and B2−s (x p [4 in B1 to s]
[3 more in B2] q x). A C-edge xa, a ∈ W: N_Q(x) ∪ N_Q(a) covers K6·K6 (≥ 5 of each block, s excluded) and a sees one
block only, so N_Q(x) = B1−s (say) and N_Q(a) ⊇ B2−s; then x p [B1 path p..s, 4 v] [B2 path s..q, 3 v] a x is a C8.
So x has no C-neighbour in W, hence n_x ≤ |B1 − s| = 5 < 10. ∎

## E. Computer-closed cells (relaxations; see CRITIQUE E1–E3)
(7,0): checks/w70d.py bad 13 → search/typecp.py INFEASIBLE ×13. (6,0): checks/w6d.py bad 0. (6,1): bad 2 (labelled vectors) → K4P.
(5,2) Lemma-Q setting: checks/q52_reduce_d10.py bad 0. (5,·) e_out ≤ 7: checks/w5_d10.py bad 8 (labelled vectors) → K4P / cells_w5.jsonl.
(4,3) e_out ≤ 11: checks/wud.py bad 0; 12–17: search/cells43.jsonl; ≥ 18: K7C. (3,4) residue: search/cells34.jsonl.

## F. Exhaustive component lists (tools/nauty2_8_9 geng + c8prune.c; prune is exact since both properties are hereditary)
Reproduces ex(n,C8) = 22, 24, 27, 31, 36, 42 for n = 8..13 (unique extremal graphs). Connected, Δ ≤ 10, C8-free, no
7-set with ≥ 18 edges: (8,≥20) 0; (9,≥20) 71; (10,≥30) 0; (11,≥30) 1 = K6·K6; (12,≥40) 0; (13,≥40) 0. Plain: (14,≥50) 0.
(1,6) ⇒ closed ([6]: no such Q; [3,3]: K7C).
(0,7) ⇒ closed: plain (14v, ≥ 44 edges, Δ ≤ 10, not necessarily connected) = 0 graphs (474 s). A 14- or 15-vertex
component with ≥ 50 C-edges has δ ≤ 6; deleting a minimum-degree vertex of a 15-vertex one leaves 14 vertices with
≥ 44 edges. All other partitions of T = 7 give ≤ 45 by ex(n, C8) for n ≤ 13 (geng-verified values).

## G. (3,4) — closed (relaxation). Violation needs e(H−U) ≥ 20 + e(G[U]) + Σs.
[2,2] hand (§C); [3,1] with ≥ 18 C-edges in the 7-comp: K7C; [3,1] with exactly 17: Q = (K7 − 4) + K3, e(G[U]) = 0
(10 graphs K7 − M, |M| = 4, connected); [4]: 8v/9v component without a dense 7-set (geng: 0 and 71 graphs).
search/cells34.jsonl: 88 of 89 jobs INFEASIBLE; the 89th (K7−4_2+K3, M = {34,35,36,45} in core labels, F = K3)
failed for memory and is being rerun (search/rerun34.sh).

## H. (4,3) — in progress. e_out ≤ 11: abstraction bad = 0; 12 ≤ e_out ≤ 17: search/cells43.jsonl
(1,470 (Q, F) jobs in all: 1,438 with a connected 7-vertex Q, plus 32 others = 26 six-vertex-Q jobs and 6 disconnected 8-vertex jobs; all INFEASIBLE); e_out ≥ 18: K7C.

## I. Cell table at Δ = 10 (rev 2)
| cell | closed by |
|---|---|
| (7,0) | w70d + typecp (13 vectors) |
| (6,0), (6,1) | w6d abstraction; K4P |
| (5,0), (5,1), (5,2) | q52_reduce_d10 + Lemma Q; w5_d10 + K4P + typecp2 (22 jobs) |
| (4,2), (5,0), (3,3) | hand (§C) |
| (4,3) | wud + cells43 (running) + K7C |
| (3,4) | §G (one job pending) |
| (2,5) | K7C + hand K6·K6 (§D) |
| (1,6) | geng + K7C |
| (0,7) | geng (14v ≥ 44) + ex(n ≤ 13) |
| all others | naive bound ≤ 49 (checks/cellmap.py) |

## J. Lean-friendly closures replacing CP-SAT (rev 3, 2026-12-01 ~16:15 PST)
**Lemma QH (generic).** Q = C-graph of the non-singleton components of H−U (G[Q] ⊇ C[Q]). (a) Every vertex v ∉ Q has
N_Q(v) "P7-free": no two of its Q-neighbours are joined by a 7-vertex path of C[Q] (else C8). A(Q) := max size.
(b) A C-edge xa with x ∈ U, a ∈ W (singleton component) needs N_Q(x) ∪ N_Q(a) to be a vertex cover of C[Q], both
P7-free, and no p ∈ N_Q(x), p′ ∈ N_Q(a), p ≠ p′, joined by a 6-vertex path of C[Q] (x a p′ … p x). If no such pair of
sets exists, no x ∈ U has a W-neighbour, so n_x ≤ A(Q) for every x ∈ U.
- (4,3): search/qfilter43b.py closes 1,237 of the 1,470 (Q, F) jobs [erratum E38: the 1,470 are 1,438 jobs with a connected 7-vertex Q plus 32 others (26 six-vertex Q, 6 disconnected 8-vertex: K5+K3 ×4, K5+P3, K5−e+K3); all 1,237 closed ones are 7-vertex jobs] (rule: every abstraction-bad minimal
  vector m has max m > A). The other 233 → CP-SAT (cells43.jsonl).
- (3,4): search/qfilter34.py closes 78 of 81 Q (3·A < need), including all ten (K7−4)+K3 (so the cells34 JOBFAIL
  K7−4_2+K3 is closed by QH; the CP-SAT rerun is only a cross-check).
**Lemma Hub′ ((3,4), Q9_0, Q9_1, Q9_2; supersedes Lemma Hub, rev 4).** Q = hubs {h1,h2,h3} + 6 independent leaves.
(i) Any two leaves are joined by a 7-vertex path L h L h L h L, so a P7-free set has ≤ 1 leaf (search/hub3.py).
(ii) Hence an admissible pair (S,T) for a C-edge xa (a ∈ W) has ≤ 2 leaves in S ∪ T, so the cover S ∪ T contains all 3
hubs (a cover missing hub h contains all ≥ 5 leaves at h); hub3.py confirms over all 39 admissible pairs.
(iii) Hub spare degree Σ_h (Δ − deg_Q h) ≤ 8 (Q9_0: 7, Q9_1: 8, Q9_2: 6). Let h_x = #hubs at x. |N_Q(x)| ≤ h_x + 1 ≤ 4,
so x has ≥ n_x − 4 ≥ 5 W-neighbours, each seeing the 3 − h_x missing hubs. h_x = 0 gives ≥ 15 incidences, impossible, so
every h_x ≥ 1. If some h_x ≤ 2, the incidences are ≥ 5 (x's distinct W-neighbours) + h_x + h_y + h_z ≥ 8, and = 8 forces
n_x = 9 and Q9_1 with e(G[U]) = 0, where n_x = 10 gives ≥ 6 + 3 = 9. If all h_x = 3, there are 9 incidences. Every case
exceeds the spare. ∎ So (3,4) is closed entirely by explicit lemmas (QH + Hub′); typecp2 is now only a cross-check. **Lean (2026-12-02):** the 9-vertex case Big34_9 is kernel-checked as K4D10Z.big34_9_holds: a normalised search (2-level individualisation, 120 roots, 17,309 leaves) shows every C8-free C[Q] with ≥ 20 edges is QH-closed or one of the three Hub′ graphs, and the bridge proves the QH and Hub′ counting (simplified Hub′: if x misses a hub h, F1 gives ≤ 3 Q-neighbours so ≥ 5 W-neighbours all at h, deg h ≥ 12; else hub 0 has degree ≥ 11). See big9/README.md.

## K. (4,3) sweep result (2026-12-01 17:09 PST, auto-recorded)
All 233 QH-open (4,3) jobs are INFEASIBLE under typecp2 (search/cells43.jsonl). With §J, every cell at Δ=10 is now closed
(computer-assisted, native, Neon review pending): the bound 7(Δ−3) = 49 holds at Δ=10 conditional on the typecp2 and geng runs.
No Lean.

## L. Independent second solver for (7,0) (2026-12-01 18:17 PST)
search/exact70.sh: the exact typecp models (captured by relaxexport.py) for all 13 (7,0) residues are UNSAT under Exact
(cutting-planes PB solver; big-M linearization in relaxpb.py), 0.7–32.7 s and 938–15,119 conflicts (search/exact70.out). This
confirms the solver result but uses the same model, so it does not check the model's soundness.

## M. (7,0): hand closure of all 13 residues (rev 5, 2026-12-01 ~19:10 PST; native, Neon review pending)
Setting: U = 7, H − U edgeless, so every C-edge meets U. W = V(C) − U, and w.l.o.g. G = G[V(C)], so every G-neighbour of x ∈ U
outside U is in W. n_x = #C-neighbours of x in W ≤ |N_W(x)| ≤ Δ − deg_U(x) =: cap_x. checks/w70d.py enumerates **all**
vectors with Σ n = 29 + |F| (= need) and n ≤ cap that the weight-8/SDR abstraction leaves open: 13 vectors in 5 classes.
Openness is downward closed (the SDR test is monotone in n), so a violating n dominates one of the 13. Notation:
N^C_W(x) = C-neighbours of x in W. **At cap:** n_x = cap_x forces N_W(x) = N^C_W(x).
**Sharp lemma (SL).** x ≁ y in U, A = {a ∈ W: xa ∈ C, a ≁ y}, B = {b ∈ W: yb ∈ C, b ≁ x}: min(|A|,|B|) ≤ 2.
(If |A|,|B| ≥ 3 then a ~ b for all a, b by strong-cliqueness, and x a1 b1 a2 b2 y b3 a3 x is a C8.)
**SL⁺.** If x ≁ y, y is at cap with N_W(y) = N^C_W(y), and |N^C_W(x)| − cap_y ≥ 3, then |N_W(x) ∩ N_W(y)| ≥ n_y − 2.
(|A_yx| ≥ 3 forces |B| ≤ 2.) If instead both are at cap, |N_W(x) ∩ N_W(y)| ≥ min(n_x, n_y) − 2.
**Lemma K4P** (PLAN §; already used for (6,1)): K = {k1..k4} a K4 in G[U], v ∈ U adjacent to none of K, R_k = N_W(k) ∩ N(v)
with |R_k| ≥ 3 and Σ|R_k| > |N(v)|. Then some c lies in R_y ∩ R_z; with x, w the other two pick a ∈ R_x − c,
b ∈ R_w − {a, c}: v a x y c z w b v is a C8.

**Class 4 (vectors 9–11): G[U] = K4 on K = {0,1,2,6} + isolated {3,4,5}; m = (7,7,7,·,·,·,7) with one isolated v at 10.**
n_k = 7 = cap for k ∈ K, and n_v = 10 with N(v) ⊆ W, so N(v) = N^C(v), |N(v)| = 10. SL on (k,v): |B| = |N^C(v) − N(k)|
≥ 10 − 7 = 3, so |A| ≤ 2 and R_k ≥ 5. Σ = 20 > 10, so K4P gives a C8. ∎
**Class 3 (vectors 2–8): G[U] = K4 on K = {1,2,4,5} + edge 03 + isolated 6.** The vectors force n_6 ≥ 9, and n_k ≥ 6 for
k ∈ K with at most one 6; n_6 = 9 occurs only with all n_k = 7. If n_6 = 10: |B| ≥ 10 − 7 = 3, so R_k ≥ n_k − 2 ≥ 4, Σ ≥ 19.
If n_6 = 9: every k is at cap, and SL gives R_k ≥ 5 (|A| ≤ 2) or R_k ≥ 7 (|B| ≤ 2), Σ ≥ 20. Both exceed |N(6)| ≤ 10, so
K4P applies. ∎
**Class 2 (vector 1): G[U] = K4 on K = {0,2,5,6} + pendant 1–0 + edge 34; m = (6,9,7,3,3,7,7).** At cap: 0 (6), 1 (9),
2, 5, 6 (7). For k ∈ {2,5,6} (k ≁ 1): SL gives R_k := N_W(k) ∩ N_W(1) ≥ 5 (|A| ≤ 2) or ≥ 7 (|B| ≤ 2). Since |N_W(1)| = 9,
any two of R_2, R_5, R_6 meet. Name them x, y, z; pick c ∈ R_y ∩ R_z, b ∈ R_z − c, a ∈ R_x − {b,c}:
1 a x 0 y c z b 1 is a C8 (x0, 0y ∈ G[U]). ∎ (Lemma K4P′: v adjacent to exactly one vertex of the K4.)
**Class 5 (vector 12): G[U] = K3 {1,2,3} + path 5–4–6 + isolated 0; m = (10,3,3,3,8,9,9).** At cap: 0 (10; N(0) ⊆ W,
|N(0)| = 10), 4 (8), 5, 6 (9). SL on the pair {0,4}: either at most 2 C-neighbours of 0 miss N(4), giving |N(0) ∩ N(4)| ≥ 10 − 2 = 8, or at most 2
C-neighbours of 4 miss N(0), giving ≥ 8 − 2 = 6; so ≥ 6 in all cases (only 6 is used). [Erratum E36: earlier text garbled.]
On {0,5} and {0,6}: ≥ min(10, 9) − 2 = 7. Inside the
10-set N(0): |N(4) ∩ N(5) ∩ N(0)| ≥ 6 + 7 − 10 = 3, and likewise |N(4) ∩ N(6) ∩ N(0)| ≥ 3. Pick c ∈ N(4)∩N(5)∩N(0),
d ∈ N(4)∩N(6)∩N(0) − c, a ∈ N(0)∩N(5) − {c,d} (≥ 5 choices), b ∈ N(0)∩N(6) − {a,c,d} (≥ 4): 0 a 5 c 4 d 6 b 0 is a C8. ∎
**Class 1 (vector 0): G[U] = {0,1} complete to {0,…,4} (K2 ∨ 3K1) + edge 56; m = (6,6,8,8,8,3,3).** At cap: 0, 1 (6) and
2, 3, 4 (8, N_W = N^C_W). SL on pairs of {2,3,4}: |N_W(x) ∩ N_W(y)| ≥ 6. SL on the pair {5,x}, x ∈ {2,3,4}: either at most 2
C-neighbours of x miss N(5) (then |N_W(5) ∩ N_W(x)| ≥ 8 − 2 = 6), or at most 2 C-neighbours of 5 miss N(x), and then
n_5 ≥ 3 gives a C-neighbour of 5 adjacent to x (≥ 1 common). [Erratum E36: the A/B roles were swapped in the earlier text.] So N5x := N_W(5) ∩ N_W(x) ≠ ∅, and
likewise N6y ≠ ∅.
(α) If w ∈ N5x and d ∈ N6y with x ≠ y and w ≠ d: 5 w x 0 1 y d 6 5 is a C8.
(β) Otherwise all six sets N5x, N6y are the same singleton {z}. Then at least 8 − 1 = 7 C-neighbours of x miss N(5), so at most 2 C-neighbours of 5 miss N(x), which forces
n_5 = 3: z is a C-neighbour of 5 and 5's other C-neighbours w2, w3 see none of 2, 3, 4. For a ∈ N^C_W(2) − z, the C-edges
5w2 and 2a need a G-edge: 5 ≁ 2, 5 ≁ a (a ∉ N(5)), w2 ≁ 2, so w2 ~ a. The same holds for 4. Pick c ∈ N_W(2) ∩ N_W(3)
(≥ 6), a ∈ N_W(2) − {z, c}, b ∈ N_W(4) − {z, a, c}: w2 a 2 c 3 0 4 b w2 is a C8. ∎
**Hence the (7,0) cell is closed with no solver** (abstraction w70d + SL + K4P/K4P′ + the class lemmas). Each lemma is a
fixed explicit-witness argument (one to three cases, explicit 8-cycles), well inside the ≤ 100-leaf Lean style.
Numeric side-conditions are checked in checks/hand70_check.py.
**Lean (2026-12-01 22:25 PST; native, Neon review pending).** All five classes are now Lean theorems with standard axioms: classes 2–4 via
`k4psl'`/`k4sl` (K4D10M.Classes) and classes 5 and 1 as `K4D10M.class5`, `K4D10M.class1` (K4D10M/Class15.lean). The Lean
versions use only G-adjacency in U, |X_x| lower bounds for C-neighbourhoods inside W, and (class 5) |N(0)| ≤ 10. Two
simplifications found while formalizing: the "at cap, N_W = N^C_W" facts are not needed, and class 1 (β) does not need
n_5 = 3. Any w2 ∈ N^C_W(5) − z works: w2 ~ 2 or w2 ~ 4 would put w2 in N5x = {z}. The common neighbour c of 2, 3 is taken in W.

## §N. (4,3): U-only extended abstraction ext43 (2026-12-01 18:48 PST; native, Neon review pending)
Setting: cell (4,3), G[U] = K4 − F, cap_x = 10 − deg_U(x), n_x = C-neighbours of x outside U (in Q or W), Σ n_x = need.
By downward closure (§M note) it suffices to kill every abstraction-bad m of F at e = e(Q) that QH (§J) leaves open.
For such m, search/ext43.py derives, with **no Q information**:
1. (SL) c(x,y) := |N_out(x) ∩ N_out(y)| ≥ min(m_x, m_y) − 2 for every F-pair x ≁ y.
2. (Triple pigeonhole) for any pair x, y and v ∉ {x,y} with xv, yv ∈ F: both common sets lie in N_out(v), |N_out(v)| ≤ cap_v,
   so r(x,y) := |N(x) ∩ N(y) − U| ≥ c(x,v) + c(y,v) − cap_v.
3. (4-connector C8) for a cyclic order x1 x2 x3 x4 of U, if the four lower bounds r(x_i, x_{i+1}) sorted satisfy
   r_(i) ≥ i (i = 1..4), greedy choice gives distinct a_i ∈ N(x_i) ∩ N(x_{i+1}) − U and x1 a1 x2 a2 x3 a3 x4 a4 x1 is a C8.
Result: **151 of the 233 QH-open (4,3) jobs closed** (every bad vector killed). 82 jobs (261 vectors) remain, by F:
star {12,13,23} ×37, {13,23} ×14, {01,23} ×14, {23} ×5, {03,13,23} ×5, {03,12,13,23} ×5, {01,03,12} ×1, ∅ ×1;
by Q: C7_14 ×24, C7_13 ×20, C7_15 ×18, C7_16 ×8, C6_15 ×6, C6_14 ×3, C6_13 ×2, K5+K3 ×1. ext43.json lists them.
Solver ablation on C7_13_135 / star / m = (7,9,9,9) (search/ablate.py, typecp2x = typecp2 with switchable families):
INFEASIBLE stays INFEASIBLE without core/core strong-clique, without SL, without 1-connector cycles; it becomes FEASIBLE
without the core/ext strong-clique rule or without the pure core 8-cycles (k = 8). So the remaining residues need
Q-aware lemmas built from (i) core cycles in G[U ∪ Q] and (ii) the cover rule for W-neighbours (QH(b)).

## §O. (4,3) star family F = {12,13,23}: Lemma STAR, closes all 37 jobs / 119 vectors (2026-12-01 19:01 PST; native, Neon review pending)
G[U] is the star with centre 0 and leaves 1, 2, 3 (pairwise non-adjacent); caps 7, 9, 9, 9. Every open star vector has
n_0 ≥ 4 and leaves ≥ 6, so SL gives c(x,y) ≥ 4 for every pair of leaves. Here O = V − U = Q ∪ W (W = singleton components,
C-edges only to U), Z = N_out(0), L = ∪_leaves N_out(x), P = Z ∩ L, R = O − Z − L, Z0 = N^C_out(0), L0 = ∪ N^C_out(x).
**STAR-c.** No edge pq with p ∈ Z, q ∈ N_out(x) (x a leaf), p ≠ q. Witness: with {y,z} the other leaves, a ∈ N(x)∩N(y)−{p,q},
b ∈ N(y)∩N(z)−{p,q,a} (commons ≥ 4): x a y b z 0 p q x is a C8.
**STAR-d.** If p ∈ Z∩N(x), c ∈ Z∩N(z), x ≠ z leaves, p ≠ c: x a y b z c 0 p x is a C8 (same choice of a, b). Hence if
|P| ≥ 2 then P ⊆ N_out(x) − N_out(y) − N_out(z) for one leaf x, so |P| ≤ 9 − max(c(x,y), c(x,z)) =: pm (pm := max(1,·) over x).
Label Q-vertices Z (Z−L), L (L−Z), P, R. Consequences (each a strong-clique or explicit-cycle step):
1. #P-labels ≤ pm.
2. Q − R is independent: an L–L C-edge ab misses the C-edge 0p (p ∈ Z0; joins 0a, 0b absent, pa, pb forbidden by STAR-c);
   a Z–Z C-edge misses every leaf C-edge xq likewise; Z–L, P–(Z∪L∪P) edges are STAR-c edges.
3. An R-vertex b with a C[Q]-neighbour in L−Z is adjacent to all of Z0; with one in Z−L, to all of L0; with both, to
   Z0 ∪ L0 (≥ n_0 + |L0| − pm); if #P ≥ 2 and b has a P-neighbour p (private to x), b is adjacent to N^C(y) ∪ N^C(z)
   (disjoint from Z0). Together with b's R-labelled (and, when only Z0 is forced, L-labelled) C[Q]-neighbours, deg b ≤ 10.
4. An R–R C-edge ab: N(a) ∪ N(b) ⊇ Z0 ∪ L0, and a's R-neighbours are outside Z0 ∪ L0.
5. Demand counting: each t ∈ Z0 is adjacent to an R-end of every C[Q]-edge with no end in Z ∪ P (cover set); each
   t ∈ L0 − Z0 likewise for edges with no end in L ∪ P; summing, n_0·τ_Z + (|L0| − pm)·τ_L ≤ Σ_{b∈R_Q} (10 − deg_{C[Q][R]} b).
6. Path pairs (t, t' ∈ W distinct, b ∈ N_R(t), b' ∈ N_R(t'), b ≠ b'): t, t' ∈ Z0: no 5-vertex C[Q]-path b…b'
   (0 t b…b' t' 0); t, t' ∈ N^C(x): same (x t b…b' t' x); t ∈ Z0, t' ∈ N^C(x): no 4-vertex path (0 t b…b' t' x 0).
7. Two P-vertices p, p' (both ~0, ~x): no 7-vertex path (0 p…p' 0) or 6-vertex path (0 p…p' x 0) between them.
8. p ∈ P, t ∈ Z0 ∩ W, b ∈ N_R(t): no 6-vertex path b…p (0 t b…p 0).
search/star43.py enumerates all 4^q labellings of Q for each of the 119 open (job, vector) pairs; **no labelling survives
1–8 (star43.out: closed 119 of 119)**. Monotone in n, so a counterexample n ≥ m is killed too. Each kill is a finite
case list (≤ 4^7 = 16384 labellings, most killed by rule 2 in one step), so a Lean version would be a decide over concrete
labellings plus the lemmas STAR-c/d, SL and the strong-clique facts (2–8), each a ≤ 3-case explicit-witness lemma.

## §P. (4,3) all remaining families: labelled checker gen43 (2026-12-01 19:25 PST; native, Neon review pending)
This generalizes §O to every F. Label each Q-vertex a with lam(a) = N_U(a), its G-neighbours in U. A **U-path u…v with
k vertices** is a sequence of distinct U-vertices whose consecutive pairs are joined by a U-edge or by an outside connector.
Connectors are common neighbours, with lower bounds r from SL and the triple pigeonhole (§N). They must be distinct and
avoid s given outside vertices, which holds when Hall on r − s is satisfied. Every rule below closes an explicit C8:
- **R1 (Q-path).** Let a…b be a C[Q]-path with j vertices (a = b when j = 1), u ∈ lam(a) and v ∈ lam(b). Then there is no
  U-path v…u with 8 − j vertices and slack j (u = v only when j = 7, which is QH(a)). Witness: u a…b v (U-path) u.
- **R2 (W-neighbour).** Take t ∈ N^C(u) ∩ W and S = N_Q(t). S covers every C[Q]-edge ab with u ∉ lam(a) ∪ lam(b), by the
  strong clique with ut. S has no 7-vertex path between two of its vertices (t a…b t). For a ∈ S and a j-vertex path a…b
  with v ∈ lam(b), there is no U-path v…u with 7 − j vertices and slack j + 1 (u t a…b v … u). Hence some minimal
  admissible S must exist whenever n_u > #{a : u ∈ lam(a)}.
- **R3 (pairs).** Take distinct t ∈ N^C(u) ∩ W and t' ∈ N^C(v) ∩ W, with a ∈ S_t, b ∈ S_t' and a j-vertex path a…b. There is no
  U-path v…u with 6 − j vertices and slack j + 2 (u t a…b t' v … u).
  **Erratum (2026-12-01 20:31 PST, from the independent check indep43/SOUNDNESS.md; CRITIQUE E28):** the cycle needs t ≠ t′, so R3 may be
  applied to (u,v) only if (u = v and n_u − k_u ≥ 2) or (u ≠ v and max(n_u − k_u, n_v − k_v) ≥ 2), with k_u = #{a : u ∈ lam(a)}
  (so n_u − k_u lower-bounds |N^C(u) ∩ W|). For u ≠ v with both values 1 the unique W-neighbours may coincide. gen43.py
  (lines 111–112), genU.py (112–113) and the Lean ports Check43/Check43b (`nW u < 2`, `max (nW u) (nW v) < 2`) already
  enforce exactly this condition, so no closure changes and no rerun is needed.
- **R4 (degree).** |lam(a)| + deg_C[Q](a) ≤ 10, and #{a : u ∈ lam(a)} ≤ cap_u.
- **R5 (demand).** (n_u − k_u) · min|S| ≤ Σ_b (10 − |lam(b)| − deg_C[Q](b)), where k_u = #{a : u ∈ lam(a)}.
  R5 is applied **per u** only. It must not be summed over several u, because one W-vertex may serve several u. gen43/genU apply it per u.
Every condition is monotone: supersets of bad sets are bad, larger n strengthens r, and only C[Q]-paths are used, which is
the weak direction since G[Q] ⊇ C[Q]. So testing minimal admissible sets and the vectors m (not n ≥ m) is sound.
search/gen43.py backtracks over labellings (R1 prunes), then tests R2–R5.
**Result: all 142 non-star open vectors (45 jobs, all 7 remaining F-classes) close; gen43.out reports closed 142 of 142.** As a
cross-check, it also re-closes all 119 star vectors of §O.
**Soundness probes against CP-SAT typecp2** (an independent relaxation; a CP-FEASIBLE instance that gen43 closes would flag
a bug, though not prove one):
- sanity4.out: sparse Q (P3, K3, C4, K4, C5, K5−e), 6 F-classes, random m. 144 tests, 74 CP-feasible, **0 conflicts**.
- sanity5.out: residue Q's with small m, against CP-SAT: 60 tests, 18 CP-feasible, **0 conflicts**.
- **Real-graph ground truth** (search/groundtruth43.py, which is stronger than CP-SAT): it samples actual graphs satisfying the
  hypotheses gen43 uses (G[U] = K4 − F, C[Q] = cq, W-vertices C-adjacent only to U, C a strong clique of G, G C8-free,
  Δ ≤ 10), computes the realized n and requires gen43 to leave it OPEN. Runs: sparse Q's, 3000 graphs, 0 wrong. Residue Q's
  (the actual 7- and 8-vertex Q's of the open jobs), 2900 graphs with Σn up to 18, **0 wrong**. In 12 of them, gen43 closes
  n + e_i, so the rules are active near the realized boundary.
**Independent check (indep43/, fresh agent from §P text only):** agrees vector by vector: 523 of 784 vectors close by
ext43 (same set), R1–R5 close the other 261; §Q also re-closes; ground truth 0 wrong closures in ≈11,800 graphs.
**With §J, §N, §O and §P, every one of the 233 QH-open (4,3) jobs is closed by explicit-witness lemmas plus finite
enumeration over concrete labellings, with no CP-SAT.** The (4,3) cell is therefore solver-free but **not Lean**.

## §Q. (5,2) W5 residues (cells_w5, 22 jobs) closed without CP-SAT (2026-12-01 ~19:58 PST; native, Neon review pending)
search/w5gen.py: for the two F-classes {01,02,12} and {13,23,34} and each of the 11 Q:
- cap_x = 6 + d_F(x) and need = 50 − (10 − |F|) − e(Q).
- For e(Q) = 6, need = 37 is above Σ cap = 36, so those 14 jobs close by the cap count alone. CP-SAT was not needed.
- For e(Q) = 7, need = 36 = Σ cap, so exactly one vector (everyone at cap) per job. All 8 close under genU (gen43's rules
  R1–R5 with |U| = 5, search/genU.py).
Ground truth: groundtruth5.py sampled 1500 real graphs on these Q's and F's (|U| = 5). There were 0 wrong closures, and in
26 cases gen closes n + e_i. **The (5,2) cell is therefore solver-free** (it inherits E25's caveat for R1–R5).

## §R. Exterior (geng) facts: Lean-ready LADDER reduction and what remains (2026-12-01 ~20:05 PST; native, Neon review pending)
"Dense" means a 7-set spanning ≥ 18 C-edges. Lemma K7C closes any configuration that has one, so every component below
can be assumed dense-free. exterior/ladder.py bounds U(n), the maximum number of edges of a C8-free, dense-free graph on
n vertices, and Uc(n), the same with circumference ≤ 7. It uses only Lean-available tools:
- KGLow weak pancyclicity: e > ⌊n²/4⌋ ⇒ circumference ≤ 7.
- Erdős–Gallai.
- Dirac: 2-connected with min degree ≥ 4 on ≥ 8 vertices ⇒ a cycle ≥ 8, so in the circumference-≤-7 world min degree ≤ 3.
- D8, and its corollary: min degree ≤ n − 5.
- Lemma B.
- Splitting at a cut vertex or into components.
- Vertex deletion.
Result (ladder.out): U = 20, 23, 26, 30, 36, 42, 49, 56 for n = 8..15, and Uc = 20, 23, 26, 30, 33, 36, 39, 42.
Consequences:
- **(0,7):** every partition except [7] is ≤ 45 with the Lean h-table. For 14 vertices, e ≥ 50 > 49 ⇒ circumference ≤ 7 ⇒
  e ≤ 45 (EG), a contradiction. For 15 vertices, e ≥ 57 is impossible. **Open: 15 vertices with 50 ≤ e ≤ 56.**
- **(1,6):** [3,3] goes to K7C; 12 vertices give ≤ 36 < 40. **Open: 13 vertices, dense-free, 40 ≤ e ≤ 42.**
- **(2,5):** [3,2] goes to K7C; 10 vertices give U(10) = 26 < 30 (closed); 11 vertices with e ≥ 31 are closed (circumference ≤ 7,
  so Uc(11) = 30). **Open: 11 vertices, e = 30, dense-free ⇒ K6·K6** (the uniqueness that §D needs).
- **(3,4):** the 9-vertex list (71 dense-free graphs with ≥ 20 edges, plus the ten (K7−4)+K3) is still geng-only.
- **(4,3):** the Q-lists (all 6- and 7-vertex graphs with 12–17 edges) come from the networkx atlas (LEAN_PLAN rev 3 §3.5).
Why the ladder stops: every open range lies at or below ⌊n²/4⌋. There, a C8-free graph can have long cycles, and none of
the available tools (pancyclicity, EG, Dirac) give a C8 from circumference ≥ 9. Woodall's theorem needs e ≥ 58 at n = 15.
**Certificate route, sized:**
- A pure CNF for "15 vertices, ≥ 50 edges, C8-free" needs C(15,8)·7!/2 = 16.2 M C8 clauses (13 vertices: 3.2 M).
- At about 600 MiB per 400 clauses (LRATK2), even stating that CNF needs > 8,000 modules.
- Compact encodings of simple-cycle-freeness do not exist in plain CNF.
So the certificate route is **infeasible within the caps (dead end)**.
**Status: the open exterior items need new extremal lemmas in the long-cycle regime, or a structural argument that uses
strong-cliqueness. That is a research problem; I have not solved it.**

## §S. Exterior items (0,7), (1,6), (2,5) closed by a long-cycle chord lemma (2026-12-01 20:37 PST; native, Neon review pending)
**Lemma CH(n), 9 ≤ n ≤ 14.** No C8-free graph on n vertices with minimum degree ≥ 4 contains a cycle of length L with
9 ≤ L ≤ n. *Proof by finite certificate:* relabel so the cycle is 0,1,…,L−1. exterior/chordcert.py writes a branching tree
cert_chord_n.json (one tree per L): at every node each still-undecided non-edge whose addition closes an 8-cycle is
forbidden, with that 8-cycle listed; then either a vertex v has deg(v) + #allowed(v) < 4 (leaf), or a vertex v with
deg(v) < 4 is branched on, the children being **all** allowed w of v in order (child i adds vw_i and forbids vw_1…vw_{i−1};
v needs a further neighbour, and its first one in this order is some w_i). exterior/verifychord.py replays every tree
with no search (witness = 8 distinct vertices, consecutive pairs current edges or the new edge). Tree sizes (nodes /
8-cycle witnesses): n = 9: 13/58; 10: 40/210; 11: 170/951; 12: 660/4,053; 13: 3,574/21,657; 14: 28,540/183,301
(verifychord.out; 4/4 tampered certificates rejected). It is false at n = 15 (the search returns a 4-regular C8-free
15-vertex graph: three K5−e blocks joined in a ring), so 14 is the limit of this form.
Cross-checks: geng+C8-prune (tools/nauty2_8_9/genc8 -C -d4) finds 0 two-connected C8-free graphs with δ ≥ 4 on 8, 9, 10,
11, 12, 13 vertices (12: 5.5 s; 13: 108 s; 14 running). This only cross-checks; the proof is the certificate.
**Lemma D2C(n), 8 ≤ n ≤ 14.** A 2-connected graph on n vertices with δ ≥ 4 contains a C8. Dirac (2-connected ⇒ a cycle of
length ≥ min(n, 2δ) ≥ 8; Lean: K4D11 dirac_two_connected_cycle); length 8 is a C8; 9…n contradicts CH(n).
**LADDER2** (exterior/ladder2.py, ladder2.out). For a C8-free graph with no 7-set spanning ≥ 18 edges (dense-free) on
n ∈ [8,14] vertices, D2C leaves three cases: disconnected, a cut vertex, or a vertex of degree ≤ 3 (delete it). So
U2(n) = max(split bounds, U2(n−1)+3), with U2(n) = C(n,2) for n ≤ 6 and U2(7) = 17:
U2 = 20, 23, 26, 30, 33, 36, 39 for n = 8…14.
Consequences (all open items of §R except the (3,4) and (4,3) lists):
- **(1,6), 13 vertices:** U2(13) = 36 < 40. Closed.
- **(0,7), 14 vertices:** 39 < 50. **15 vertices, e ≥ 50:** a minimum-degree vertex has degree ≤ ⌊2e/15⌋. Deleting it leaves
  ≥ e − ⌊2e/15⌋ ≥ 44 > U2(14) = 39 edges on 14 vertices. Closed (this also covers 50–56).
- **(2,5), 11 vertices, e = 30:** the only case reaching 30 is a cut vertex s with sides of 6 + 6 vertices (deg ≤ 3 gives
  U2(10)+3 = 29; every other split ≤ 27). Equality forces both sides to be K6, i.e. Q = K6·K6 with s the cut vertex,
  exactly the input to §D. The uniqueness no longer depends on geng.
Strong-clique note: none of this uses the strong clique beyond K7C (dense-freeness); the long-cycle certificate was enough.
**Lean:** the certificate checker is a predicate over a finite object (lists of edges, vertices and 8-cycles) and needs no
isomorphism enumeration: the only symmetry step is "relabel the vertices so the long cycle is 0…L−1", one lemma about
Fin-permutations. Cost measurement in LEAN_PLAN rev 5.

## §T. (3,4) without the geng 9-vertex list (computational, list-free; 2026-12-01 21:00 PST; native, Neon review pending)
§G/§J needed the geng list of 71 nine-vertex graphs. lists/pairsearch.c replaces it with a statement about every labelled
graph. Fix a hypothetical admissible pair by relabelling: S∩T = 0…s0−1, S−T, T−S, and R = the rest, which is independent
because S∪T is a cover. Branch include/exclude on each pair not inside R. An undecided pair is forbidden as soon as adding
it would create a C8, a 7-vertex path (any interior) whose two ENDPOINTS both lie in S, or both in T, a 6-vertex path p…p′ with p ∈ S, p′ ∈ T, p ≠ p′, or a 7-set with
≥ 18 edges. A node is a leaf when included + undecided < 20.
[Wording erratum 2026-12-01 21:27 PST, from indep_st: "7-path inside S" means the path's endpoints are in S; interior vertices are arbitrary. pairsearch.c line 36 tests exactly the endpoints x, y.]
**Result (ps20.out): over all (s0, |S−T|, |T−S|) with |T−S| ≤ |S−T|, 32.2 M nodes, 220 complete survivors, all hub-type**
(three hubs, every other vertex adjacent only to hubs). They are exactly Q9_0, Q9_1, Q9_2 (networkx isomorphism check:
180 / 30 / 10 labelled copies), the Hub′ graphs.
So: **every C8-free, dense-free 9-vertex graph with ≥ 20 edges either has no admissible pair (QH applies) or is hub-type.**
- Hub-type with ≥ 20 edges is uniform: 6 independent leaves, ≤ 3 hub–hub edges and ≤ 18 hub–leaf edges, so at most one of
  those 21 edges is missing. The hub spare Σ_h (10 − deg h) = 30 − (hub–leaf + 2·hub–hub) is then 6, 7 or 8, the three
  values §J Hub′ uses. Hub′ is a structural argument and needs no list.
- **Mode A (same program, S = 0…7, T = ∅):** 1.9 M nodes, 0 survivors. So A(Q) ≤ 7 for every such Q, which is what QH needs:
  3A < 70 − 2e for e ≤ 23 = U2(9).
- **8-vertex case (ps8, same code with N = 8):** no C8-free, dense-free 8-vertex graph has ≥ 20 edges (1.2 M nodes, 0
  survivors). Sanity: with ≥ 19 edges it returns 980 labelled survivors.
The predicates were cross-checked against qfilter34 on all 71 list graphs (lists/pred34.c: 0 mismatches).
**Status:** this is list-free and independent of geng, but **not yet Lean-sized**: 32 M nodes, and no certificate is
emitted. Lean needs symmetry reduction inside the blocks (up to |S∩T|!·|S−T|!·|T−S|!·|R|!) plus certificate emission
(open). The (K7−4)+K3 family of §G ([3,1] with exactly 17) is still enumerated (5,985 labelled M, 10 classes). A
pairsearch variant on 10 vertices with a fixed K3 component would remove that list too (not run).

### §S note (2026-12-01 21:27 PST, from indep_st/VERDICT.md)
The independent check passed: it reproduced CH(9)–CH(13) with a different search order (4,768 nodes at n = 13), plus the
ladder bounds and closures and the §T counts. LADDER3 does not need pancyclicity or Erdős–Gallai (the min-degree deletion
alone suffices; ladder3.py's pancyclic/EG line is redundant), and U(13) = 39 needs CH only up to 12.
### §S addendum (2026-12-01 21:17 PST): Lean status of CH, and CH(14) is not needed
- **LADDER3** (exterior/ladder3.py, ladder3.out): above n0 = 13, use min-degree deletion (δ ≤ ⌊2e/n⌋) and
  pancyclicity+EG instead of CH. With CH up to 13 only: U(14) = 42 and U(15) = 48 < 50, so (0,7) is closed. (1,6) needs CH up
  to 12 only (U(13) = 39 < 40). The (2,5) K6·K6 uniqueness needs CH up to 11. **CH(14) is not used.**
- **CH(9)…CH(13) are now Lean theorems** (core Lean, no Mathlib, `decide +kernel` on concrete certificates only):
  - lean/src/K4D10S/ChordSound.lean: binary certificate trees T (forb with 8-cycle witness / degree leaf / split on a pair),
    checker chk, and **chk_sound**, proved by an invariant Inv (A ⊆ E(g), F ∩ E(g) = ∅). Also split_comb / forb_comb for
    splitting one certificate across modules, cyc_inv, ch_of_chk.
  - lean/src/K4D10S/CH/N{n}L{L}.lean: theorem `ch` for each 9 ≤ L ≤ n ≤ 13. For every g : Nat → Nat → Bool that is
    symmetric and loopless, has min degree ≥ 4 on 0…n−1, is C8free n, and contains the cycle 0…L−1, it derives False.
  - 116 modules (101 sub-modules ≤ 90 degree-leaves each, plus 15 tops), all rc = 0, max VmHWM 782 MiB.
  - Axioms of every `ch`: [propext, Classical.choice, Quot.sound]. No sorry, admit or native_decide.
- Still informal: relabelling a Mathlib SimpleGraph so that its long cycle is 0…L−1, Dirac (K4D11 has it), the Mathlib
  bridge for C8free / min degree, and LADDER2/3 as Lean inductions (split at a cut vertex, vertex deletion).
- §T re-run with the fixed dense routine (ps20b.out): identical, 32,169,748 nodes, 220 survivors, 0 non-hub.

### §S addendum 2 (2026-12-01 21:39 PST): D2C and CH are Lean theorems about Mathlib graphs (native, Neon review pending)
- **K4D10M.chM** (lean/src/K4D10M/CHM.lean): for 9 ≤ n ≤ 13, G : SimpleGraph (Fin n) with ∀ v, 4 ≤ G.degree v and
  ¬ cycleGraph 8 ⊑ G, and 9 ≤ L ≤ n: ¬ cycleGraph L ⊑ G. Proof: K4D10M.relabel_g (Bridge.lean) relabels a copy of
  cycleGraph L onto 0…L−1 (σ = Equiv.extendSubtype, G' = G.comap σ, Copy G' G) and turns G' into the Bool form
  gOf G' (symmetric, loopless, min degree ≥ 4 via an injOn into neighborFinset, C8free via Cyc8.c8_of_eight); then
  interval_cases dispatches to the 15 certificate theorems K4D10S.CS.N{n}L{L}.ch.
- **K4D10M.d2c** (D2C.lean): for 8 ≤ n ≤ 13, G : SimpleGraph (Fin n), KGLow.IsTwoConnected G and min degree ≥ 4 ⇒
  cycleGraph 8 ⊑ G. Dirac (KGLow.dirac_two_connected_cycle, s = 4, from the Woodall dossier) gives a cycle of length
  ≥ min(n, 8) = 8 and ≤ n; length 8 is the claim, length 9…n contradicts chM.
- Axioms of relabel_g, chM, d2c: [propext, Classical.choice, Quot.sound] (K4D10M/Axioms.lean). No sorry/admit/native_decide.
- Build: module + --setup; Bridge 737 MiB, CHM 767 MiB, D2C 811 MiB, Axioms 759 MiB, all under the 1000 MiB cap. CH certificate
  modules rebuilt in module mode: 116/116 rc = 0, max 568 MiB.
- Remaining informal in §S: LADDER2/3 as Lean inductions (LEAN_PLAN 7.3).

### §S addendum 3 (2026-12-01 21:47 PST): LADDER and its three consequences are Lean theorems (native, Neon review pending)
lean/src/K4D10M/{LadA,Ladder,LadE,LadU}.lean. Hypotheses throughout: G : SimpleGraph W (any type, DecidableEq),
¬ cycleGraph 8 ⊑ G, and every 7-set T spans ≤ 17 edges, stated as `(G.induce T).edgeFinset.card ≤ 17`.
- **lad_edges**: for every Finset S with |S| ≤ 13, 2·e(G[S]) ≤ P(|S|), where P = 2U with U = C(m,2) (m ≤ 6), 17, 20, 23,
  26, 30, 33, 36 (m = 7…13). Strong induction on |S|. Cases: a vertex of S with ≤ 3 neighbours in S (delete it,
  `pc_erase`); S not connected through S (split into a reach-closed part and the rest, `split_of_not_conn`, `pc_split`);
  S − v not connected for some v (cut vertex: both sides get v); otherwise G[S] is KGLow.IsTwoConnected with min degree ≥ 4
  (`two_conn`, `deg_induce`) and `d2cW` (Dirac + CH, for an arbitrary finite type) gives a C8 in G[S] ⊑ G. The split
  arithmetic P(a)+P(b) ≤ P(m) is checked by `decide` on three concrete Bool tables (no graphs inside decide).
- **cor13_edges** ((1,6)): |V| = 13 ⇒ e ≤ 36 (< 40).
- **cor1415_edges** ((0,7)): 14 ≤ |V| ≤ 15 ⇒ e ≤ 49 (< 50), by one or two min-degree deletions (`exists_low`) down to 13.
- **k6k6** ((2,5) uniqueness): |V| = 11 and e ≥ 30 ⇒ ∃ v, A, B with A ∩ B = {v}, A ∪ B = V, |A| = |B| = 6, A and B cliques,
  and no edges between A − v and B − v (K6·K6). Only the cut split 6 + 6 reaches 60 (tables chkD, chkC).
- Axioms of all of these: [propext, Classical.choice, Quot.sound]; no sorry/admit/native_decide. Max VmHWM 862 MiB.
- So §S is formal from CH certificates up: the only remaining informal links are the cell-level reductions in §R (that the
  (0,7), (1,6), (2,5) cells need e(H−U) ≥ 50, ≥ 40, ≥ 30 on the stated vertex counts, and that H − U is C8-free and 7-set
  sparse by K7C), which are arithmetic in the main argument.
### §U status note (2026-12-01 21:43 PST, from indep_rest/VERDICT.md)
The independent audit observes that the §H/§J/§P Q-list is, by construction, all 365 connected 6- and 7-vertex graphs with
12–17 edges (plus the three named disconnected cases), so its completeness is immediate from the shape analysis in §U(i);
the §U search is kept only as an atlas-free cross-check and is no longer pursued (effort moved to Lean).
## §U. (4,3) Q-list completeness without the atlas (computational; 2026-12-01 21:21 PST; native, Neon review pending)
**What is needed.** §H/§J/§P close every job (Q, F), where Q runs over the networkx-atlas list: connected graphs on 6 or 7
vertices with 12–17 edges (365 graphs), plus K5+K3, K5+P3 and K5−e+K3. Completeness means every possible Q is
isomorphic to a list entry.
**(i) Shape of Q (hand).** Q is the union of the non-singleton components of the T = 3 part, with Σ⌊|Q_i|/2⌋ = 3 and
12 ≤ e(Q) ≤ 17 (≤ 11 is wud, ≥ 18 is K7C). The size multisets are {7}, {6}, {5,3}, {5,2}, {4,3}, {4,2}, {3,3,3}, {3,3,2},
{3,2,2}, {2,2,2}. Only {7}, {6} and {5,3} can reach 12 edges: {5,2} ≤ 11, {4,3} ≤ 9, and the rest are smaller. For {5,3}, 12
edges force (K5, K3), (K5, P3) or (K5−e, K3). On 6 vertices any graph with ≥ 12 edges is connected (disconnected ≤ 10).
On 7 vertices, ≥ 12 edges with no isolated vertex forces connectivity (6+1 is excluded; {5,2} ≤ 11, {4,3} ≤ 9).
**(ii) Up-closure.** For fixed e and F, QH-closure of (Q, F) is up-closed in the edges of Q. Adding edges shrinks the
Ham-free sets, the admissible pairs (cover is harder, and Ham-free and 6-path-free are both harder) and A(Q), while the
bad-vector set depends only on (F, e). QH closes all F at e iff Q has no admissible pair and A(Q) < Mreq(e), where
Mreq(e) = min over F and abstraction-bad minimal m of max m = 10, 9, 8, 8, 7, 7 for e = 12…17 (qlist/mreq.py).
**(iii) Search (qlist/q43search.c).** Labelled graphs on 0…6, with include/exclude branching over the 21 pairs in a fixed
order. WLOG degrees are non-increasing (relabel by sorting degrees), so a node is pruned when some i < j has
max-possible deg(i) < current deg(j). Leaves: COUNT (cannot reach e edges), QH (the included edges already QH-close every
F, so every completion does by (ii)), DEG (sorting violated). Survivors are complete graphs with exactly e edges.
Result (q43search.out):
| e | nodes | QH leaves | survivors (no isolated vertex) |
|---|---|---|---|
| 12 | 87,703 | 5,524 | 259 |
| 13 | 70,525 | 4,991 | 94 |
| 14 | 50,999 | 3,722 | 23 |
| 15 | 32,580 | 2,384 | 7 |
| 16 | 18,119 | 1,350 | 1 |
| 17 | 8,489 | 623 | 0 |
Survivors with an isolated vertex are 6-vertex Q's, which are handled next.
**(iv) Explicit isomorphisms (qlist/isomap.py → isomap.json).** Each of the 384 seven-vertex survivors, and each of the 31
degree-sorted labelled 6-vertex graphs with 12–15 edges (QH is not used for 6-vertex Q), maps to a list entry by an
explicit permutation. Each map is checked by applying it to the edge set. 0 unmapped. 85 distinct list entries are hit.
**Consistency (qlist/consist.py, using qfilter43b's own Python QH):** a list entry is hit iff it is 6-vertex or not
QH-closed for every F. 0 mismatches. Every Q with a QH-open job (88, including the three 8-vertex ones) is hit, apart
from the three 8-vertex ones covered by (i).
**Conclusion:** every possible Q in (4,3) is either QH-closed for every F by a leaf certificate of (iii), or isomorphic, by
a listed permutation, to a list entry whose jobs §J/§N/§O/§P close. The atlas is no longer trusted. What remains trusted is
the search code (C), not yet a Lean object.
**Lean size:** 268 k nodes (about 18.6 k QH leaves, 35.4 k COUNT leaves, 78 k DEG leaves), plus 415 permutation checks.
At ChordSound-like costs that is about 300+ modules, and QH leaves are expensive in the kernel (128 × 128 pair scan).
Reduction ideas are in LEAN_PLAN rev 7.

## §V. Lemma Q restated for Δ = 10 ((5,2) with e_out 8–10; 2026-12-01 21:51 PST; native, Neon review pending)
Formerly only cited from K4D11 §9; restated here with the Δ = 10 hypotheses (erratum E38).
**Setting.** Cell (5,2): |U| = 5, H − U = Q ∪ W with Q a 5-vertex component carrying D = C[Q] with 8 ≤ |D| ≤ 10 C-edges
(so D ⊇ K5 minus ≤ 2 edges, α(D) = 2), W = vertices with no C-edge to Q ∪ W. F = complement of G[U] in U, d_F(x) its
degree. Δ = 10 gives the cap n_x ≤ Δ − deg_{G[U]}(x) = 6 + d_F(x), where n_x = #C-neighbours of x outside U. A violation
|C| ≥ 50, with ≤ 10 C-edges in Q and ≤ e(G[U]) = 10 − |F| inside U, needs **Σ n_x ≥ 30 + |F|** (every C-edge meets U or lies in Q, since W has no C-edges to Q ∪ W). Since Σ cap_x =
30 + 2|F|, the slacks σ_x := 6 + d_F(x) − n_x ≥ 0 satisfy **Σ σ_x ≤ |F|**; this is exactly the vector set enumerated by
checks/q52_reduce_d10.py.
**Cover fact.** For a C-edge xa (x ∈ U, a ∈ W) and any D-edge pq, strong cliqueness forces a G-edge between {x, a} and
{p, q}; so N_Q(x) ∪ N_Q(a) is a vertex cover of D and has ≥ 3 vertices.
**Q-path facts** (D ⊇ K5 − 2 edges). (P34) Distinct p, p′ ∈ Q are joined by D-paths with exactly 3 and exactly 4 vertices.
(PH) A Hamilton p–p′ path of D exists unless D has a vertex w of degree 2 with {p, p′} = N_D(w). (H) For S, T ⊆ Q with
|S|, |T| ≥ 3 there are p ∈ S, p′ ∈ T, p ≠ p′, joined by a Hamilton path of D.
**Closing rule.** A j-vertex path v…v′ outside Q plus an (8 − j)-vertex D-path p…p′ with p ∈ N_Q(v), p′ ∈ N_Q(v′), p ≠ p′, is
a C8; by (P34) for j ∈ {4, 5} whenever such p ≠ p′ exist, and for j = 3 via (H).
**Lemma Q (Δ-free).** If G[U] contains a path x–y–z (x ≠ z) with n_x, n_z ≥ 3, then G has a C8. Proof as K4D11 §9: case
split on W(x), W(z) (C-neighbours in W): both empty → (H) on x–y–z; one C-neighbour c ∈ W(z) with N_Q(c) ≠ ∅ → x–y–z–c (j = 4);
a ∈ W(x), c ∈ W(z), a ≠ c → a–x–y–z–c (j = 5) or a reduction to j = 4 / (H) using the cover fact; W(x) = W(z) = {a} →
a–x–y–z (j = 4) or (H). Lemma Q uses neither Δ nor strong cliqueness among U–W edges, so it holds verbatim at Δ = 10.
**Δ = 10 cell closure by hand (2026-12-01 21:56 PST; from indep_rest/VERDICT3.md, which re-derived it; native, Neon review pending).**
The K4D11 §9 closure does not transfer verbatim: at Δ = 10 the slack is Σ σ_x ≤ |F| (σ_x = 6 + d_F(x) − n_x), two units less
than K4D11's |F| − 2 with σ = 7 + d_F − n. In particular the K4D11 step "a vertex with n ≤ 5 costs σ ≥ 5" is **false** at
Δ = 10 (there it costs only 1 + d_F). The Δ = 10 argument:
(i) **|F| ≤ 3** (threshold 3, not 4): every n_x ≥ 6 + d_F(x) − |F| ≥ 3, and G[U] has ≥ 7 edges, so a 2-path exists: Lemma Q.
(ii) **|F| ≥ 4**: a vertex with n ≤ 2 costs σ ≥ 4 + d_F; two such cost ≥ 8 + d_1 + d_2 > |F| (as |F| ≤ d_1 + d_2 + 3), so at
most one low vertex ℓ. If G[U − ℓ] has a 2-path, its ends have n ≥ 3: Lemma Q. Otherwise G[U − ℓ] is a matching, so
F[U − ℓ] ⊇ C4 and each v ∈ U − ℓ has d_F ≥ 2 there; n_v ≤ 5 would cost ≥ 3 but the leftover slack is ≤ |F| − (4 + d_F(ℓ)) ≤ 2,
so all four have n ≥ 6, realizers ≥ 4, and the F-C4 with an SDR closes a C8.
(iii) **No low vertex and no 2-path** (G[U] a matching, |F| ≥ 8): this is the case where K4D11's "n ≤ 5 costs ≥ 5" was used;
it fails here (e.g. F = K5, n = (5, 5, 10, 10, 10) is affordable). New argument: take the four largest values a ≥ b ≥ c ≥ d
and the F-cycle d–a–b–c; sorted realizers (d − 2, d − 2, c − 2, b − 2) ≥ (1, 2, 3, 4) needs d ≥ 4, c ≥ 5, b ≥ 6, which
follows from Σ σ ≤ |F| ≤ 10 (d ≤ 3 would force two deficits ≥ 6; b ≤ 5 would force four deficits ≥ 5). Hand proof for
e(G[U]) = 0; e = 1, 2 by the finite check.
**Checks agree.** checks/q52_reduce_d10.py enumerates exactly this set (caps 6 + d_F, Σ n ≥ 30 + |F|) and closes every vector by a
Lemma-Q 2-path, an F-C4 on n ≥ 6, or an F-cycle with a realizer SDR (`sdr_cycle`, which covers case (iii)): 16,060 vectors,
bad = 0 (re-run 2026-12-01 21:56 PST). VERDICT3's independent run (Σ n = 50 − e − e_out, e_out = 8, 9, 10: 2,491 / 4,167 / 6,638 vectors,
residual 0, plain weight-8 SDR only) agrees. **Erratum (E39):** the stored q52_reduce_d10.out was stale. It showed bad = 28,
all F = K5 or K5 − 2 vectors of case (iii) type, from a run before `sdr_cycle` was added. It has been regenerated (bad 0); the old
file is kept as q52_reduce_d10.out.old_bad28.
**Reduction (checks/q52_reduce_d10.py, bad = 0).** For every F on 5 vertices and every n with 0 ≤ n_x ≤ 6 + d_F(x) and
Σ n ≥ 30 + |F|: G[U] has a 2-path with end values ≥ 3 (Lemma Q), or F has a 4-cycle on vertices with n ≥ 6 (realizers ≥ 4,
C8), or an F-cycle with an SDR of realizers closes an 8-cycle. Hence (5,2) with e_out 8–10 is closed at Δ = 10.
**Lean (2026-12-01 22:22 PST; native, Neon review pending).** Lemma Q is formal: `K4D10M.LQ.lemmaQ` (lean/src/K4D10M/LemmaQ.lean), standard
axioms only. Hypotheses: SC G C; |Q| = 5 with ≤ 2 C-missing pairs (`Miss C Q M`); W disjoint from Q; x, y, z ∉ Q ∪ W with
G.Adj x y, G.Adj y z, x ≠ z; sets of ≥ 3 C-neighbours of x and of z inside Q ∪ W. Conclusion: cycleGraph 8 ⊑ G. This is
slightly more general than the statement above (no condition on C-edges at W, no Δ). The cover fact is `cover3`; the Q-path
facts are `lq_p3`, `lq_p4` (P34) and `lq_ham` (H), proved through the PathCert checker. (PH) is not needed separately.

### §P Lean note (2026-12-01 23:47 PST): check43 is sound for graphs (native, Neon review pending)
The labelling checker of §P is now backed by a Lean theorem about Mathlib graphs. In K4D10G, 11 modules (about 2,000
lines, peak 739 MiB) use standard axioms only. `K4D10G.check43_sound`: let V be finite, G ⊇ C with C a strong clique of
G, G C8-free with Δ ≤ 10, U = uu 0..3 with G[U] = K4 − F, and Q = e 0..q−1 disjoint from U with C[Q] = cq. If
n_x = |N^C(uu x) − U| ≥ m_x, then `check43 q cq F m = true`. The hypothesis bundle is `Hyp`, which adds
well-formedness checks on the concrete data: cq pairs < q, and dF matching F.
`not_hyp_of_closed`: every vector whose certificate proves `check43 … = false` admits no such configuration.
The proof follows R1–R5 exactly:
- R1, R2 (bmask), Ham-freeness and R3 each give an explicit C8 from a Q-path, a U-path and W-vertices.
- U-paths come from the connector bounds |N_out(x) ∩ N_out(y)| ≥ rB (SL plus triple pigeonhole) and greedy Hall.
- The cover rule follows from the strong clique.
- The minimal admissible S ⊆ N_Q(t) comes from bit-removal minimality.
- R4 and R5 are degree and double counting; R5 is per u, as in the erratum.
W is taken as everything outside U ∪ Q. That is weaker than §P's assumption, so the theorem is stronger.

### §P Lean note 2 (2026-12-02 ~00:30 PST): job-level reduction in Lean (native, Neon review pending)
For each of the 1,470 (4,3) jobs (Q, F): `job<i> : HypJ G C uu e q cq F need → False` (K4D10G.Jobs.J*), where HypJ is the
Hyp setting without m plus need ≤ Σ_x n_x. Proof: dom_box gives m ≤ n in the box (Σ m = need, m ≤ cap); classOK (36 class
certificates) says m is closesU-closed (UCyc, sound under HypU) or in the residual R(F, need) = ext43's bad list; R is
refuted by Lemma QH (280 certificates with explicit C[Q]-paths, QH.lean) or by the 261 gen43 vectors (check43_sound).
Finding: with closesU in place of okv, R(F, need) = ∅ for every F when e(Q) ≤ 12, so those jobs need no Q information.

### §P Lean note 3 (2026-12-02 01:45 PST): Q-list completeness and the cell setup in Lean (B4, B5; native, Neon review pending)
**B4 (Q-list, §U).** QT/E13–E17 (`qt_sound`): every labelled 7-vertex edge mask with e(Q) = E ∈ [13, 17] and sorted
degrees contains a QH core with a certificate or is a listed survivor. Cell/E<E>F<r>.q7 and Cell/Q6E<E>F<r>.q6 turn
this into `HypJ … q cq F_r need → popc (qm) = E → False` for every (E, r) with a nonempty residual, through the job
theorems. The 6-vertex case uses the exhaustive enumerator `go6`, pruned by edge count. **B5 (setup).**
`Cell43.MainCore.cell43_core` covers G C₈-free, Δ ≤ 10, C a strong clique, |U| = 4 and compHalfSum(H, U) = 3. From these
it derives C.card ≤ 49, assuming three closer hypotheses (7-vertex Q with 13 ≤ E ≤ 17; 6-vertex Q with 13 ≤ E ≤ 15;
K5 + K3 with E = 13). The cases: E ≤ 12 is closed by the empty residual classes (CloseLow); E ≥ 18 forces |W| = 7, which
is Lemma K7C; otherwise `comp_shape` gives |W| ≤ 7 or K5 + K3. Close6, Close7, Close8 and Main discharge the closer
hypotheses. Status (04:26 PST): the full chain compiles rc=0. `#print axioms K4D10G.Cell43.cell43_d10` reports [propext,
Classical.choice, Quot.sound]. **An independent check is pending, so do not cite this as unconditional yet.**
