# PROOF_K4D11 — k = 4, Δ = 11, target |C| ≤ 56  (native, Neon review pending)

Revision 3 (2026-11-30 ~20:50 PST). Status: **every cell has a proof**; W70 (cell (7,0)) by an explicit-witness case
analysis (§3 Part 3) that is already formalised in Lean (`K4D11.w70_refute`). The rest of the Lean build is in progress. [Status 2026-12-03: historical; the build is complete and unconditional, see README.md and audit/VERIFY_NATIVE.md.]
Author: coordinator, native (agy quota-locked). Every statement is *native, Neon review pending*.

## 0. Framework (inherited from K4D13/K4D12)
Tutte–Berge barrier U of the C-graph H, T = Σ⌊|Q_i|/2⌋ over components of H−U, |U|+T ≤ 7.
|C| ≤ C_in + Σ_{x∈U} n_x + e(H−U), C_in ≤ e(G[U]), n_x = #C-neighbours of x outside U = Δ − deg_U(x) − s_x
(card_extNbrs_add_scoreF_eq), s_x ≥ 0. F = non-edges of G[U]; d_F(x) its degree.
Sharp lemma (Step5Bipartite_Sharp): x≁y in U ⇒ r_xy := |N^ext(x)∩N^ext(y)| ≥ min(n_x,n_y) − 2.
Weight-8 cycle lemma (Staircase_Expand.c2k_of_simpleCycle_2k_list): a cycle in K_U of weight 8 (1 per G-edge, 2 per
F-edge) whose F-edges admit distinct external realizers gives a C8.
Staircase route (KGLow `Staircase_Ham.exists_simpleCycle_2k_of_strict_avg` + `Staircase_Realize_Low` [in Lean: `K4D12.stair_contra` from K4D12.W2Special; KGLow has only `Staircase_Realize`, 4k−2 ≤ Δ], valid Δ ≥ 8):
if S ⊆ U is staircase-valid (at Δ = 11: sorted by n decreasing, every vertex but the last has n ≥ 6, the last n ≥ 4) and
2|F[S]| > (7−|S|)(|S|−1), then G has a C8.
**Detour extension (native):** a G-edge xy of the cycle may also get a realizer (common ext neighbour) and weight 2,
if all realizers are distinct; for any w, |N^ext(x)∩N^ext(y)| ≥ |N^ext(x)∩N(w)| + |N^ext(y)∩N(w)| − |N^ext(w)|.

## 1. Cell map at Δ = 11 (rows = (|U|,T))
| cell | result | where |
|---|---|---|
| |U|≤4, T≤2 (strict deficit) | ≤ 54 | §2 |
| T=3, |U|≤3 | ≤ 54 | §2 |
| (2,4),(1,5),(1,6),(0,7) | 49, 50, 53, 56 | §2 (CPW) |
| |U| = 6 (Wall 2, d = 1) | staircase arithmetic passes | checks/wall2_arith_d11.py |
| Wall-2 arithmetic failures: 19 in total = 18 '2b' sub-cases (d=0 ⇒ |U|=7) + 1 'case1' d=2,T=2 (⇒ (5,2), b=0) | re-routed | §3, §8–9 |
| **(7,0)** | **closed: Lemma W70 by explicit-witness case trees (6,159 leaves), Lean `w70_refute`** | §3 |
| (3,4) | closed by hand (Lemma B) | §4 |
| (2,5) | closed by hand | §5 |
| (4,3) dense e0 ≥ 16 | closed (Lemma 7A, refined cell43) | §6 |
| (4,3) sparse 13 ≤ e_out ≤ 15 | closed by hand (incl. P3*) | §7 |
| (5,T≤2), e(H−U) ≤ 7 | closed by hand (Lemma W5, staircase route) | §8 |
| (5,2), 5-vertex Q with 8–10 C-edges | **closed by hand (Lemma Q)**, SAT cross-checked | §9 |

## 2. Easy cells
CPW table h_cpw(4,0..7) = [0,3,10,21,32,39,42,56]; same accounting as K4D12 §2 with Δ = 11.
Maxima: (2,4) 49, (1,5) 50, (1,6) 53, (0,7) 56; strict-deficit and T=3,|U|≤3 cells ≤ 54.

## 3. Cell (7,0) — Lemma W70 (closed, rev 3)
T = 0, so |C| = C_in + Σ n_x and |C| = 56 + |F| − g − Σ s_x. With σ_x := 5 + d_F(x) − n_x ≥ 0
(n_x ≤ 11 − deg_U(x) = 5 + d_F(x)), violation ⇔ Σ σ_x ≤ |F| − 1 with F ≠ ∅.
**Lemma W70.** For every F ≠ ∅ on 7 vertices and every n with 0 ≤ n_x ≤ 5 + d_F(x), Σσ ≤ |F| − 1, K_U has a weight-8
cycle whose F-edges have an SDR from realizer sets of sizes ≥ min(n)−2.
Computer check: checks/w70.py, bad = 0 over 1043 F classes (all minimal n; monotone in n).
**Hand proof, part 1 (P-reduction).** Let P = {n ≥ 6}, X = U∖P. From Σσ ≤ |F|−1 and n_x − 5 ≤ d_F(x):
  |F[P]| ≥ 1 + Σ_{x∈X}(5 − n_x) + |F[X]| + Σ_{u∈P} σ_u.            (★)
In particular p := |P| ≥ 2. P is staircase-valid; if 2|F[P]| > (7−p)(p−1) the staircase route closes. This handles p = 7
(F ≠ ∅) and, together with the variant S = P ∪ {w} (n_w ∈ {4,5}), all but 10,338 of 11,999,615 minimal n-vectors;
the remainder have p ∈ {2,3,4} (checks/stair_route.py, stair_resid.py).
**Part 2 (p = 2, hand).** P = {u,v}, F[P] = {uv}, and (★) forces F[X] = ∅ (X is a G-clique K5) and n_x = 5 on X.
If u, v have distinct G-neighbours x ≠ x′ in X: u–v (F, r ≥ 4) + Hamilton x′…x path of K5 gives a 7-cycle with one F-edge.
Otherwise one of them, say u, has ≥ 4 F-neighbours x1, x5 ∈ X: u x1 x2 x3 x4 x5 u (F-edges ux1, ux5, r ≥ 3 each) is a
6-cycle of weight 8 with an SDR.
**Part 3 (all p ≥ 2) — explicit-witness case analysis (route (b), rev 3).** Sort U so that n is non-increasing,
P = {0,…,p−1}. Only the following facts are used: b_ij ∈ {0,1} (b = 1 ⇔ F-edge), Σn ≥ 36 + |F| (|C| ≥ 57),
n_i ≤ 5 + d_F(i), n sorted, n_P ≥ 6, n_X ≤ 5. They imply (★) in the weak form
  Σ_{x∈X}(5 − n_x) ≤ |F[P]| − 1 − |F[X]|                                                     (★w)
(h1 + Σ_{i∈P} h2_i). For each p ∈ {2,…,7} a binary decision tree over the 21 indicators b_ij (the split order prefers
pairs inside P or inside X) ends in one of two leaf types:
- *infeasible*: (★w) has negative right side even with every unknown P-pair counted as an F-edge (192 leaves);
- *explicit cycle*: a list c of L ∈ {4,…,7} distinct vertices whose L steps are all decided, with L + #F-steps = 8,
  and a fixed order of its F-steps such that the t-th F-step (t = 0,1,…) has n ≥ t + 3 at both ends for **every**
  integer vector n allowed at the leaf (n_P = 6 is the worst case; X deficits sorted with total ≤ the budget). By the
  sharp lemma the t-th F-step then has ≥ t + 1 external common neighbours, so greedy distinct realizers exist and the
  weight-8 cycle lemma gives a C8 (5,967 leaves; 20 cycle shapes (L, F-order)).
p ≤ 1 is excluded directly: then Σn ≤ 35 + d_F(0) ≤ 35 + |F|.
Leaf counts: p = 2: 15, p = 3: 280, p = 4: 1403, p = 5: 1057, p = 6: 1153, p = 7: 2251 (total 6,159).
The trees are generated by tools/w70lib.py + checks/w70tree_gen.py (pickles checks/w70tree_p{p}.pkl) and re-verified
by the independent script checks/w70tree_verify.py (re-derives every leaf: split structure, infeasibility, cycle
simplicity, weight 8, and the SDR order over the exhaustively enumerated n-region; also matches the leaf counts of the
generated Lean modules). The tree for p = 2 coincides with the Part 2 hand argument up to the choice of cycles.
This is a case analysis with explicit witnesses, not a search over graphs; it is formalised as K4D11.W70P{p}_{kk}
(76 generated modules), K4D11.W70Abs (abstract Lemma W70) and K4D11.W70Graph (`w70_refute`: the cell (7,0) at Δ = 11
from C8-freeness, via no3T_master_ineq, card_extNbrs_add_scoreF_eq, the sharp lemma and c2k_of_simpleCycle_2k_list).
**W70 is CLOSED** (Lean, standard axioms, native, Neon review pending). The partial structural argument
(families C1/C3, 436 residual vectors, checks/resid_fam.py) is kept only as context: W70 is closed by the
explicit-witness case trees above, not by a structural classification.
Build note: leaves are split at ≤ 100 per module (≤ 50 per theorem); a first 280-leaf layout of W70P3_00 peaked at
1287 MiB VmHWM and was discarded (see audit/README_NOTES.md).
(Uniform-threshold variant, requiring n ≥ f+2 at every F-endpoint of an f-F-edge cycle, fails on exactly 5 vectors,
checks/w70u.py; the SDR order form is genuinely needed there.)

## 4. Cell (3,4) — closed by hand
**Accounting.** C_in + Σ n_x ≤ e(G[U]) + Σ(11 − deg_U(x) − s_x) = 33 − e(G[U]) − Σ s_x. Violation |C| ≥ 57 ⇒
e(H−U) ≥ 24 + e(G[U]) + Σ s_x. Components of H−U are C8-free (subgraphs of G); with T = 4 the compositions give
e(H−U) ≤ max{24 (one 9-vertex component, Lemma B), 21+3 (K7 + K3), 10+10, 10+3+3, 3·4} = 24. Hence e(H−U) = 24, G[U]
is empty, all s_x = 0, so n_x = 11 for every x ∈ U, and H−U contains a 7-clique K of C-edges (Lemma B or K7+K3).

**HC7-3.** K7 minus ≤ 3 edges is Hamilton-connected. *Proof.* J = K7 − M, |M| ≤ 3, ends a ≠ b, R = V ∖ {a, b}.
Choose o ∈ R with ao ∈ J; if M − a (the M-edges not at a) has exactly 3 edges, choose o incident to one of them. This is
possible: a misses ≤ 3 of the 5 vertices of R; and if |M − a| = 3 then no M-edge is at a, so every o ∈ R is a neighbour
of a, and every M-edge has an end in R (its ends lie in R ∪ {b}). Apply HC6+ (K4D12 §3A) to J − a = K6 − (M − a) with
ends o, b: the only exceptions are 3 missing edges forming a triangle or a 3-star inside V ∖ {a, o, b}, excluded by the
choice of o. Prefixing a to the Hamilton o–b path of J − a gives a Hamilton a–b path of J. ∎

**8-vertex lemma.** A C8-free graph on 8 vertices has ≤ 22 edges. *Proof.* If e ≥ 23 and δ ≥ 4, D8 (K4D12 §2) gives a C8.
Otherwise some x has deg ≤ 3, so e(K − x) ≥ 20 = 21 − 1 and deg x ≥ 2 (e(K−x) ≤ 21). K − x = K7 minus ≤ 1 edge is
Hamilton-connected (HC7-3); two neighbours of x joined by a Hamilton path of K − x close a C8. ∎

**Lemma B.** A C8-free graph K on ≤ 9 vertices with ≥ 24 edges has exactly 9 vertices, exactly 24 edges, and contains K7.
*Proof.* n ≤ 7 gives ≤ 21 edges; n = 8 gives ≤ 22 (8-vertex lemma). So n = 9. Let x have minimum degree δ.
- δ ≥ 5 ⇒ K − x has minimum degree ≥ 4 on 8 vertices ⇒ C8 by D8. So δ ≤ 4, and e(K−x) ≥ 20; by the 8-vertex lemma
  e(K−x) ≤ 22, so δ ≥ 2.
- If K − x has minimum degree ≥ 4, D8 gives a C8. So some y has deg_{K−x}(y) ≤ 3. Let J = K − x − y (7 vertices),
  A = N(x) ∩ J, B = N(y) ∩ J. Then e(J) ≥ 24 − δ − 3 ≥ 17, so J is not K6 + pendant (16 edges) and Lemma 7A gives (P6), (AH).
- (AH): if |A| ≥ 4, two vertices of A are joined by a Hamilton path of J, which closes through x to a C8. So |A| ≤ 3, |B| ≤ 3.
- **x ~ y.** If a ∈ A, b ∈ B, a ≠ b, (P6) gives a 6-vertex a–b path in J and x–a…b–y–x is a C8. So A = ∅, B = ∅, or
  A = B = {c}. A = ∅ means deg x = 1 < 2; B = ∅ means deg_K y = 1 < δ. So A = B = {c}, deg x = deg y = 2 and
  e(J) = e(K) − 3 ≥ 21: J = K7 and e(K) = 24.
- **x ≁ y.** e(J) = e(K) − |A| − |B| ≥ 18, so J = K7 minus ≤ 3 edges is Hamilton-connected (HC7-3). Two vertices of A
  would close a C8 through x, so deg x = |A| ≤ 1 < 2: contradiction. ∎
Cross-checks: SAT (checks/exc8.py) ex(9,C8) ≤ 24; checks/ex9k7.py "24 edges, C8-free, no K7" UNSAT; the Afzaly–McKay
extremal graph c8_n9e24 (checks/external/c8_n9e24.s6) has 9 vertices, 24 edges, clique number 7, no C8.

**Closure.** An outside vertex v ∉ K with two G-neighbours p ≠ p′ in K closes a C8 (Hamilton p–p′ path of K7, 7 vertices,
plus v). So every v ∉ K has ≤ 1 G-neighbour in K. Take x ∈ U (x ∉ K). x has ≤ 1 C-neighbour in K; let a be a C-neighbour of
x outside U ∪ K. Strong cliqueness of xa against the 21 C-edges of K forces N_K(x) ∪ N_K(a) to be a vertex cover of K7
(≥ 6 vertices), but it has ≤ 2. So n_x ≤ 1 < 11. ∎
*Lean route (shorter, same ingredients).* Lean takes the 7-set K (from a 7-vertex component with ≥ 21 edges or Lemma B
in a 9-vertex one) and applies the generalised cell-(4,3) count `K4D11.cell_gen` (Lemma 7A non-pendant ⇒ no C-edge at U
avoids K; |U × K| = 21; ≤ Δ outer edges otherwise): |C| ≤ e(H−U) + 7|U| + Δ ≤ 24 + 21 + 11 = 56.

## 5. Cell (2,5) — closed by hand
Violation needs one component K of H−U with ≥ 35 C-edges on 10 or 11 vertices (other compositions ≤ 31). K is C8-free.
(a) e > ⌊n²/4⌋ (25 or 30), so by weak pancyclicity (KGLow.pancyclic_le_cycle_of_edges_gt) K has no cycle of length ≥ 8.
(b) n = 10: Erdős–Gallai (KGLow.erdos_gallai_cycle_edges_le, d = 8): 2e ≤ 7·9 ⇒ e ≤ 31. ✗
(c) n = 11: a vertex of degree ≤ 3 leaves 10 vertices, ≥ 32 edges, no cycle ≥ 8 ✗ (b). So δ ≥ 4. A cut vertex (or
disconnection) splits K into sides of ≥ 5 vertices each (counting the cut vertex), giving e ≤ C(5,2)+C(7,2) = 31 or
C(6,2)+C(6,2) = 30 ✗. So K is 2-connected with δ ≥ 4 and Dirac (KGLow.dirac_two_connected_cycle) gives a cycle of length
≥ min(11, 8) = 8 ✗. ∎
External agreement (verified 2026-11-30 from https://users.cecs.anu.edu.au/~bdm/data/extremal.html, Afzaly–McKay,
saved as checks/external/extremal.html): ex(9,C8) = 24, ex(10,C8) = 27, ex(11,C8) = 31. Not used in any proof.

## 6. Cell (4,3), dense (a component with e0 ≥ 16)
Non-pendant: C-edges meeting U go only into K0, |C| ≤ 21 + 28 = 49. Pendant: |C avoid U| = 16, |C| ≤ 16 + 7·4 + 11 = 55 ≤ 56 (Lean `cell_gen`, CellGen.lean; the earlier "16 + 40" was a Δ = 12 carry-over, Neon #265 N-m2).
The K4D12 Lean lemma cell43_bound must be refined to keep these two sub-cases separate.

## 7. Cell (4,3), sparse 13 ≤ e_out ≤ 15 — closed by hand
|C| ≤ 38 + |F| − S + e_out; violation ⇒ |F| ≥ 4 + S, so G[U] ≤ 2 edges, all n ≥ 6, r ≥ 4 on F-pairs. A C4 in F gives
a C8. K5+K3 (e_out = 13) forces F = K4 ⊇ C4. The only remaining configuration is **P3***: G[U] = path x−y−z + isolated w,
S = 0, C_in = 2, e_out = 15, n = (10, 9, 10, 11). Refutation: N^ext(w) has 11 vertices = all of w's ext G-neighbours;
r_xw ≥ 8, r_yw ≥ 7, r_zw ≥ 8, r_xz ≥ 8; inside N^ext(w), |N^ext(x)∩N^ext(y)| ≥ 8 + 7 − 11 = 4. Distinct
r1 ∈ N(x)∩N(y), r2 ∈ N(y)∩N(w), r3 ∈ N(w)∩N(z), r4 ∈ N(z)∩N(x) give the C8 x r1 y r2 w r3 z r4. ∎

## 8. Cell (5,T ≤ 2) with e(H−U) ≤ 7 — Lemma W5, closed by hand
|C| ≤ C_in + Σ n_x + e_out ≤ (10 − |F|) + Σ n_x + 7, n_x ≤ 7 + d_F(x). With σ_x := 7 + d_F(x) − n_x ≥ 0, violation gives
Σ σ_x ≤ |F| − 5. Hence |F| ≥ 5, and since at most C(4,2) = 6 F-edges avoid x, d_F(x) ≥ |F| − 6, so
n_x ≥ 7 + d_F(x) − (|F| − 5) ≥ 6 for every x.
So U is staircase-valid and 2|F| ≥ 10 > 8 = (7−5)(5−1): the staircase route gives a C8. ∎
(Script: checks/stair_route.py "W5 eout=7 fails 0"; checks/w5.py bad = 0.)
T = 2 with e(H−U) ≥ 8 forces a single 5-vertex component Q (4-vertex components have ≤ 6 edges, two 3-vertex ones ≤ 6).

## 9. Cell (5,2) with a 5-vertex component Q carrying 8–10 C-edges — closed by hand (Lemma Q)
Setting: H − U = Q ∪ W, W = vertices with no C-edge to Q ∪ W; D = C[Q], |D| ∈ {8,9,10}, so D ⊇ K5 minus ≤ 2 edges.
With σ_x := 7 + d_F(x) − n_x, violation gives Σ n_x ≥ 47 + |F| − 10, i.e. **Σ σ_x ≤ |F| − 2**.
**Cover fact.** For a C-edge xa, x ∈ U, a ∈ W, and any D-edge pq: strong cliqueness forces a G-edge between {x,a} and {p,q};
so N_Q(x) ∪ N_Q(a) is a vertex cover of D, hence has ≥ 3 vertices (independence number of D is 2).
**Q-path facts** (D ⊇ K5 − 2 edges; checks/qpaths.py). (P34) Any distinct p, p′ ∈ Q are joined by D-paths with exactly
3 and exactly 4 vertices: ≤ 2 missing edges kill ≤ 2 of the 3 middle candidates, and ≤ 4 of the 6 ordered middle pairs.
(PH) A Hamilton p–p′ path of D exists unless D has a vertex w of degree 2 and {p,p′} = N_D(w): of the 6 orderings of the
3 middle vertices, a missing edge at p or p′ kills 2, a missing edge among the middle kills 4, and only two missing edges
sharing a middle vertex w kill all 6. (H) Hence for any S, T ⊆ Q with |S|, |T| ≥ 3 there are p ∈ S, p′ ∈ T, p ≠ p′,
with a Hamilton p–p′ path: take p ∈ S ∖ N_D(w), p′ ∈ T ∖ {p}.
**Closing rule.** An outside-Q path with j vertices from v to v′ plus a Q-path with 8 − j vertices from p ∈ N_Q(v) to
p′ ∈ N_Q(v′), p ≠ p′, is a C8; by (P34) this works for j ∈ {4,5} whenever such p ≠ p′ exist, and for j = 3 via (H).
**Lemma Q.** If G[U] contains a path x–y–z (x ≠ z) with n_x, n_z ≥ 3, then G has a C8.
*Proof.* Write W(v) for the C-neighbours of v in W and A_v = N_Q(v). C-neighbours in Q lie in A_v.
- W(x) = ∅: then |A_x| ≥ 3. If also W(z) = ∅, |A_z| ≥ 3 and x–y–z (j = 3) closes by (H). If c ∈ W(z): when N_Q(c) ≠ ∅,
  x–y–z–c (j = 4) with p′ ∈ N_Q(c), p ∈ A_x ∖ {p′}; when N_Q(c) = ∅, A_z is a cover (≥ 3) and x–y–z closes by (H).
- W(z) = ∅: symmetric.
- a ∈ W(x), c ∈ W(z), a ≠ c: if N_Q(a), N_Q(c) are non-empty and not both the same singleton, a–x–y–z–c (j = 5).
  If N_Q(a) = N_Q(c) = {p}: A_z ∪ {p} is a cover, so A_z ∖ {p} ≠ ∅ and a–x–y–z (j = 4) closes with p, p′ ∈ A_z ∖ {p}.
  If N_Q(a) = ∅: A_x is a cover; if N_Q(c) ≠ ∅ use x–y–z–c (j = 4), else A_z is a cover too and x–y–z closes by (H).
  N_Q(c) = ∅ is symmetric.
- W(x) = W(z) = {a}: x, z each have ≥ 2 C-neighbours in Q, so |A_x|, |A_z| ≥ 2. If N_Q(a) ≠ ∅, a–x–y–z (j = 4) with
  p ∈ N_Q(a), p′ ∈ A_z ∖ {p}. If N_Q(a) = ∅, A_x and A_z are covers and x–y–z closes by (H). ∎
(Lemma Q uses neither Δ nor strong cliqueness among U–W edges; it holds even with n_x, n_z ≥ 2 by SAT, not needed.)
**Closure of the cell.** (i) |F| ≤ 4: G[U] has ≥ 6 edges, so some y has two G-neighbours x, z, and
n_x ≥ 7 − (|F| − 2) ≥ 5: Lemma Q. (ii) |F| ≥ 5: Σσ ≤ |F| − 2 ≤ 8. A vertex with n ≤ 2 costs σ ≥ 5 + d_F ≥ 5, so at most
one exists, ℓ. If G[U − ℓ] has a 2-path, its ends have n ≥ 3: Lemma Q. Otherwise G[U − ℓ] is a matching, every vertex of
U − ℓ has d_F ≥ 2 inside U − ℓ, so a vertex of U − ℓ with n ≤ 5 would cost σ ≥ 4 more (total ≥ 9 > 8); hence all four
have n ≥ 6, and F[U − ℓ] ⊇ K4 minus a matching ⊇ C4: four F-edges with realizers ≥ 4 give a C8. If there is no ℓ and
G[U] has no 2-path, G[U] is a matching, every d_F ≥ 3, a vertex with n ≤ 5 costs ≥ 5, so at most one exists; the other
four have n ≥ 6 and span a C4 of F as before. If there is no ℓ and G[U] has a 2-path, Lemma Q applies. ∎
Checks: checks/q52_reduce.py (5,255 vectors, bad = 0); independent SAT model checks/qsat.py (sound relaxation: U, Q,
a pool of W-representatives, strong-clique pairs, deg ≤ 11, n_x, lazy C8 clauses) is UNSAT for all 17 (pattern, D) cases
(checks/qsweep_m2.log), and Lemma Q's hypotheses alone are UNSAT for all D types (checks/lemq3.log, lemq5.py); sanity
runs (n = 0, 1) are SAT, so the model is not trivially inconsistent.

## 10. Lean route for §§7–9 (rev 4, 2026-11-30 21:51 PST; native, Neon review pending)
The Lean modules follow §§7–9 with three simplifications, all checked by hand:
- **(5,2), no low vertex (`Cell52`).** From Σ n_x ≥ 37 + |F| and n_x ≤ 7 + d_F(x): a vertex ℓ with n_ℓ ≤ 2 gives
  37 + |F| ≤ 2 + 28 + 2|F| − d_F(ℓ), i.e. |F| ≥ 7 + d_F(ℓ), but |F| ≤ d_F(ℓ) + |F[U − ℓ]| ≤ d_F(ℓ) + 6. So every n_x ≥ 3,
  and the case split of §9 reduces to: a 2-path x–y–z in G[U] ⇒ Lemma Q; else G[U] is a matching, every d_F ≥ 3, two
  vertices with n ≤ 5 would force |F| ≥ 6 + d_F(ℓ₁) + d_F(ℓ₂) ≥ 12 > 10, so four vertices have n ≥ 6 and (generated
  23-leaf tree `c4_of_matching`) span a 4-cycle of F; realizer sets of size ≥ 4 give distinct r₁..r₄ and a C₈.
- **Lemma Q (`QClose`, `LemmaQ`).** Organised as: if |A_x| ≥ 3 (or |A_z| ≥ 3), close x–y–z by (H) when A_z ≠ ∅, else
  W(z) ≠ ∅ and for c ∈ W(z) the cover gives |A_c| ≥ 3 and c–z–y–x closes (j = 4). Otherwise |A_x|, |A_z| ≤ 2, so
  W(x), W(z) ≠ ∅ and every a ∈ W(x) (c ∈ W(z)) has A_a ≠ ∅ by the cover; with a ≠ c, c–z–y–x–a (j = 5) or, if
  A_c ⊆ {p}, z–y–x–a (j = 4) with p′ ∈ A_z ∖ {p} from the cover; if W(x) = W(z) = {a}, z–y–x–a with |A_z| ≥ 2.
  The Q-path facts are proved on Fin 5 by generated trees (`QFin`, `tools/gen_q5.py`, 81 leaves) and transported
  (`QTrans`); (H) is used in the form "from p, a Hamilton path ends at p₁ or p₂" for distinct p, p₁, p₂.
- **Sparse (4,3) (`Cell43S`).** Σ n_x ≥ 36 + |F| and n_x ≤ 8 + d_F(x) give |F| ≥ 4 (so e(G[U]) ≤ 2) and
  n_x ≥ 12 + d_F(x) − |F| ≥ 12 − |F[U − x]| ≥ 9 for all x. A generated 42-leaf tree (`tools/gen_s43.py`) over the six
  pairs: ≥ 3 G-edges contradict e(G[U]) ≤ 2; otherwise there is a 4-cycle a b c d of U with all steps non-adjacent
  (realizers ≥ 7 each) or with exactly one adjacent step ab and ¬ac, ¬bc (then R(a,c) ∩ R(b,c) ⊆ N(c), size
  ≥ 7 + 7 − 11 = 3, realizes ab). This covers P3* without computing n exactly.
- **HC7 (`HC7Base`, `HC7S_0..3`, `HC7Fin`).** The 263-leaf tree of `tools/gen_hc7.py` is cut into 5 subtrees
  (60/43/66/65/29 leaves) in 4 modules of ≤ 100 leaves.
