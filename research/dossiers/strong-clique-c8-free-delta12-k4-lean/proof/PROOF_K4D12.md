# PROOF_K4D12: C₈-free strong cliques, ω′₂ ≤ 7(Δ − 3) at Δ = 12 (k = 4)

**Label: native, Neon review pending.** Written by the coordinating session on 2026-11-30 (~17:25–17:40 PST), with no agy model.
[Updated 2026-12-03, Neon #244 MINOR-2: this line predates §3A/§4A.] The finite lemmas once marked **[computer-checked]** now have
hand reductions (§3A, §4A; see §6 for exactly what is hand-proved) and are proved unconditionally in Lean (`src/K4D12`).

Target: every C₈-free graph G with maximum degree ≤ 12 and every strong clique C ⊆ E(G) satisfy |C| ≤ 63 = 7(12 − 3).
Since #237 covers Δ ≥ 13, this would extend the bound to Δ ≥ 12. Stability and uniqueness at Δ = 12 are **out of scope**:
cell (|U|, T) = (2, 5) is tight at exactly 63 (in the table (3, 4) is also at 63 = 36 + h(4) with h(4) = 27, though
ex(9, C₈) = 24 leaves slack 3 there), so uniqueness would need an extra equality analysis.

Notation is as in `k4d13/PROOF_K4D13.md` §1.1. H = (V, C). By CCKP 4.3 + Tutte–Berge (`KGen.tutte_berge_exists_strongClique`)
there is U ⊆ V with |U| + T ≤ 7, where T = Σ_K ⌊|K|/2⌋ over the components K of H − U, and
|C| ≤ (C-edges meeting U) + e(H − U) ≤ 12|U| + e(H − U).

## 1. Cell map at Δ = 12 (36 cells, |U| + T ≤ 7)

| Cells | Naive bound | Status at Δ = 12 |
|---|---|---|
| T ≤ 2, \|U\| ≤ 4 (15 cells) | 4·12 + 10 = 58 | closed (strict deficit, as in #237 Lemma 6.1) |
| T = 3, \|U\| ≤ 3 (4 cells) | 36 + 21 = 57 | closed |
| T = 3, \|U\| = 4 (1 cell) | 48 + 21 = 69 | **obstruction O2**, closed in §3 using Lemma 7A (§3A; Lean `L7P6`/`L7AH`) |
| T = 4, \|U\| ≤ 2 (3 cells) | 24 + 29 = 53 | closed (#237 table h, h(4) = 29) |
| T = 4, \|U\| = 3 (1 cell) | 36 + 29 = 65 | **obstruction O1**, closed in §2 (needs h(4) ≤ 27) |
| T = 5, \|U\| ≤ 2 (3 cells) | 24 + 39 = 63 | closed, **tight** (h(5) = 39 from CPW) |
| T = 6, \|U\| ≤ 1; T = 7 (3 cells) | 12 + 42 = 54; 56 | closed |
| T ≤ 2, \|U\| ∈ {5, 6, 7} (6 cells, Wall 2; (5, 0), (5, 1) already meet the naive bound 60, 63 ≤ 63, and are routed through Wall 2 uniformly) | NO-3T staircase | all sub-cases close except two equality cases, **obstruction O3**, closed in §4 |

The Wall-2 arithmetic (`checks/wall2_arith_d12.py`, using #226's `baseZ`, `betaIZ`, `betaIIZ` at k = 4, Δ = 12, δ = 0)
fails in exactly two sub-cases, both with **equality** in the strict-average hypothesis
`(7 − m)(m − 1) < 2·|complEdges G S|`:
- **W2-a:** d = 2 (|U| = 5), T = 2, b = 0 (U fully staircase-valid): base = 8 = (7 − 5)(5 − 1).
- **W2-b:** d = 0 (|U| = 7), T = 0, b = 2, j = 1 (prefix S of size m = 5): L = 8 = (0 + 2)(5 − 1).

All other (d, T, b, j) have strict inequality.

## 2. O1: h(4) ≤ 27, i.e. C₈-free graphs on ≤ 9 vertices have ≤ 27 edges

**Lemma 2.1.** Let K be a C₈-free graph on n ≤ 9 vertices. Then e(K) ≤ 27. (The truth is 24 for n = 9: K₇·K₃.)

*Proof.* Suppose e(K) ≥ 28. Then n ≥ 8, since C(7, 2) = 21. We use #226's `KGLow.dirac_two_connected_cycle`: a 2-connected
graph with minimum degree ≥ s ≥ 2 has a cycle of length ≥ min(n, 2s).
- **(D8)** An 8-vertex graph with minimum degree ≥ 4 is 2-connected, because every component of a graph with minimum
  degree ≥ 3 on ≤ 7 vertices has ≥ 4 vertices, so after deleting any one vertex it stays connected. So by Dirac it has a
  cycle of length ≥ 8, i.e. a C₈.
- **n = 8:** e ≥ 28 forces K = K₈, which has minimum degree 7, so (D8) gives a C₈.
- **n = 9:** let x have minimum degree δ_K. If δ_K ≥ 5, then K − x has minimum degree ≥ 4, so (D8) gives a C₈. If δ_K ≤ 4,
  then e(K − x) ≥ 24. If K − x has minimum degree ≥ 4, use (D8). Otherwise some y has degree ≤ 3 in K − x. Then
  e(K − x − y) ≥ 21, so K − x − y = K₇ and y has exactly 3 neighbours in it. Two of them, joined by a Hamilton path of the
  K₇ and closed through y, form a C₈. ∎

**Corollary 2.2.** The table h₁₂ = (0, 3, 10, 21, 27, 39, 42, 56) bounds e(K) for a C₈-free component with ⌊|K|/2⌋ = t:
- t ≤ 3: from #226's CPW;
- t = 4: Lemma 2.1;
- t ≥ 5: from CPW.

h₁₂ is superadditive for a + b ≤ 7 (finite check, as for `h_D13_superadd`). So for |U| = 3, T = 4 we get
|C| ≤ 36 + 27 = 63. ∎

## 3. O2: cell |U| = 4, T = 3

Exactly one component K₀ of H − U has ⌊|K₀|/2⌋ = 3. If every component has t ≤ 2, then e(H − U) ≤ 5T = 15 and
|C| ≤ 48 + 15 = 63. If |K₀| = 6, then e ≤ 15 likewise. So assume |K₀| = 7, all other components are singletons (the set W), and
e₀ := |C[K₀]| ≥ 16. Let J := G[K₀] ⊇ H₀ := C[K₀], so e(J) ≥ 16. For y ∉ K₀ put B_y := N_G(y) ∩ K₀.

Facts:
- **(F1) cover:** if yz ∈ C with y, z ∉ K₀, then B_y ∪ B_z is a vertex cover of H₀. This is strong-cliqueness against
  each edge of H₀; y, z ∉ K₀, so the only possible contacts are G-adjacencies.
  - Since H₀ misses ≤ 5 edges of K₇, it has no independent 4-set, so |B_y ∪ B_z| ≥ 4.
  - If H₀ = K₆ + pendant, its independence number is 2, so |B_y ∪ B_z| ≥ 5.
- **(F2) one outside vertex:** if b ≠ b′ ∈ B_y and J has a Hamilton b–b′ path, then G has a C₈ (y plus 7 vertices).
- **(F3) two adjacent outside vertices:** if y ~ z, b ∈ B_y, b′ ∈ B_z, b ≠ b′, and J has a b–b′ path on exactly 6
  vertices, then G has a C₈.

**Lemma 7A [hand proof in §3A; case coverage cross-checked by `checks/lemma7a_hand.py`; original exhaustive check `checks/lemma7a.py`, 27,896 labeled graphs].** Let J be a graph on 7 vertices with
≥ 16 edges. Then J ≅ K₆ + pendant vertex (v pendant at c; 42 labeled graphs), or:
- **(P6)** every two distinct vertices are joined by a path on exactly 6 vertices; and
- **(AH)** every 4 vertices contain two joined by a Hamilton path of J.

Moreover, every J with ≥ 18 edges is Hamilton-connected. In the pendant case, the only pair without a 6-vertex path is {v, c}.

**Proposition 3.1.** In this cell |C| ≤ 52 ≤ 63.

*Proof.* **Non-pendant J.** Let yz ∈ C with y ∈ U and z ∈ U ∪ W.
- If both B_y and B_z are non-empty, then since |B_y ∪ B_z| ≥ 4 there are b ∈ B_y, b′ ∈ B_z with b ≠ b′. By (P6) and
  (F3) this gives a C₈.
- Otherwise one of them, say B_z, is empty, and |B_y| ≥ 4. By (AH) and (F2) this gives a C₈.

So C has no edge from U to U ∪ W, and every C-edge meeting U goes into K₀. By (AH) and (F2), |B_u| ≤ 3, so
|C| ≤ 21 + 4·3 = 33.

**Pendant J.** Then H₀ = J (because 16 ≤ e₀ ≤ e(J) = 16).
- A set B_y with no Hamilton pair is either a subset of the K₆-part or a subset of {v, c}.
- For a C-edge yz as above:
  - (F1) gives |B_y ∪ B_z| ≥ 5.
  - By (P6) for the pairs other than {v, c} and by (F3), one side is empty. So the other side is "big": it contains
    ≥ 5 of the 6 K₆-vertices.
- Two distinct big vertices y₁, y₂ give a C₈: y₁–x₁–x₂–x₃–y₂–x₄–x₅–x₆–y₁ through the K₆-part, choosing x₁, x₆ ∈ B₁ and
  x₃, x₄ ∈ B₂ \ {x₁, x₆}. So there is at most one big vertex β, and every C-edge from U to U ∪ W meets β.
- Hence |C| ≤ e₀ + Σ_u |B_u| + 12 ≤ 16 + 24 + 12 = 52. ∎

## 4. O3: the two Wall-2 equality cases

**Lemma 4.1 [hand proof in §4A; cross-checked by `checks/star5_hand.py` and `checks/star5_classification.py`].** Let F be a graph on a 5-set S with ≥ 4 edges. Suppose
the {1, 2}-weighted K_S (weight 2 on F-edges) has no cycle of length L ∈ [3, 5] and weight exactly 8, i.e. no 4-cycle of
F-edges and no 5-cycle with exactly 3 F-edges. Then e(F) = 4 and F = K₁,₄. (With ≥ 5 edges this is #226's strict-average lemma.)

**W2-b** (|U| = 7, T = 0, staircase-valid prefix S = (u₀, …, u₄), S* = (u₀, …, u₃), j = 1).
- The NO-3T bound gives 2e(F[S*]) ≥ 8, so e(F[S*]) ≥ 4, where F = complEdges.
- If e(F[S]) ≥ 5, #226's strict-average lemma plus `Staircase_Realize_Low` gives a C₈.
- Otherwise e(F[S]) = e(F[S*]) = 4, so u₄ is isolated in F[S] and F[S] is not a star. Lemma 4.1 then gives a weight-8
  cycle, and `Staircase_Realize_Low` gives a C₈. ∎

**W2-a** (|U| = 5, T ≤ 2, U staircase-valid).
- The master inequality gives 8 ≤ 2e(F) − 2Σ slackE.
  - e(F) ≥ 5 gives a C₈ as above.
  - So e(F) = 4, Σ slackE = 0, and by Lemma 4.1, F = K₁,₄: U = Q ∪ {z}, where Q is a K₄ of G and z has no G-neighbour in U.
- Direct accounting (not via `no3T_master_ineq`, which uses C_in ≤ e(G[U]) without recording equality):
  - |C| ≤ |C_in| + Σ_x |N_x^ext| + e(H − U), with |N_x^ext| = 12 − deg_{G[U]}(x) − slackE(x).
  - This gives |C| ≤ |C_in| + (60 − 12 − 0) + 10 = |C_in| + 58.
  - So |C| ≥ 64 forces |C_in| = 6, i.e. all six Q-edges are in C. With slackE(z) = 0, z also has |N_z^ext| = 12 C-neighbours
    outside U.
- Every C-neighbour w of z is adjacent to ≥ 3 vertices of Q. This is strong-cliqueness of zw against the six C-edges of Q,
  since z has no neighbour in Q.
- Take three of them, w₁, w₂, w₃. Choose
  - q_d ∈ N(w₂) ∩ N(w₃),
  - q_c ∈ N(w₂) \ {q_d},
  - q_a ∈ N(w₁) \ {q_c, q_d},
  - q_b the remaining vertex of Q.

  Then z–w₁–q_a–q_b–q_c–w₂–q_d–w₃–z is a C₈. ∎

## 5. Assembly

All 36 cells are closed (§1–§4), so |C| ≤ 63 for every C₈-free G with Δ(G) ≤ 12. Combined with #237 this gives Δ ≥ 12. ∎

## 3A. Hand proof of Lemma 7A (native, Neon review pending)

Write J = K₇ − M with |M| ≤ 5 (M = missing edges). "Path" means a path of J.

**HC5.** K₅ minus ≤ 1 edge is Hamilton-connected. *Proof.* For endpoints a, b and R = the other 3 vertices: if the
missing edge lies in R, its ends p, r and the third vertex q give a–p–q–r–b; if it is at a (a r missing), use a–p–r–q–b
or a–q–r–p–b (needs only ap or aq); if it is ab or at b, symmetric. ∎

**HC6+.** Let J′ = K₆ − M′, |M′| ≤ 3, a ≠ b, R′ = V(J′) − {a, b} (4 vertices), M_R = M′ ∩ (R′ choose 2). Then J′ has a
Hamilton a–b path unless M′ = M_R is a triangle in R′ or a 3-star centred in R′ (its leaves = the other 3 vertices of R′);
in those two cases it has none. *Proof.* A Hamilton a–b path is a–σ–b with σ a Hamilton path of K₄ − M_R on R′ whose first
vertex is a J′-neighbour of a and last a J′-neighbour of b. Let A, B ⊆ R′ be those neighbour sets;
|R′ − A| + |R′ − B| ≤ 3 − |M_R|.
- |M_R| = 0: K₄ is Hamilton-connected; pick p ∈ A, then p′ ∈ B − {p} (fails only if A = B = {p}, i.e. 6 missing edges).
- |M_R| = 1 (xy missing, z, w the others): K₄ − xy has a Hamilton path between every pair except {z, w}. A misses ≤ 2,
  so |A| ≥ 2. If A meets {x, y} take p there and p′ ∈ B − {p}; else A = {z, w}, B = R′, take p = z, p′ = x.
- |M_R| = 2, matching {xy, zw}: K₄ − M_R is the 4-cycle x z y w; Hamilton paths join exactly the cycle-adjacent pairs.
  One of A, B is R′ and the other misses ≤ 1 vertex; take p′ ∈ B and p ∈ A among the two cycle-neighbours of p′.
- |M_R| = 2, path {xy, yz}: y has only the neighbour w, so the Hamilton paths are y–w–x–z and y–w–z–x (endpoint pairs
  {y, z}, {y, x}). If y ∈ A, put y first and end in B ∩ {x, z} (B misses ≤ 1); otherwise B = R′, A ⊇ {x, z}: symmetric.
- |M_R| = 3: three edges on 4 vertices form a triangle, a 3-star or a P₄. Triangle (+ isolated w): no two triangle
  vertices can be consecutive in σ, impossible with 3 of them among 4 positions. Star at r: r has no neighbour in R′,
  but every vertex of σ has one. P₄ x–y–z–w missing: K₄ − M_R is the path z–x–w–y, and A = B = R′, so a–z–x–w–y–b. ∎

**Lemma 7A, part (P6).** Fix a ≠ b. *Shortcut A:* if some o ∉ {a, b} has J − o satisfying HC6+ for (a, b) (i.e. M − o has
≤ 3 edges and is not one of the two exceptions), its Hamilton a–b path is a 6-vertex a–b path in J.
- |M| ≤ 3: take o ∈ R = V − {a, b} incident to an M-edge if possible; then M − o has ≤ 2 edges; otherwise every M-edge
  meets {a, b}, so M − o is not inside R − o and is no exception.
- |M| = 4: some o ∈ R has deg_M(o) ≥ 1 (only ab avoids R). If M − o (3 edges) is an exception, it lies in R − o and
  deg_M(o) = 1; re-choose o as a triangle vertex (removes 2) or the star centre (removes 3).
- |M| = 5: Shortcut A fails only if no o ∈ R has deg_M(o) ≥ 3 and every o of degree 2 leaves an exception. These
  configurations are, up to isomorphism, the seven residual cases R1–R7 and the pendant case E (M = 5-star at a
  missing every vertex except b, so a's only J-neighbour is b and every path from a starts a–b: no 6-vertex a–b path). Explicit paths (vertices 0–6, M listed):

| case | M | pair | 6-vertex path |
|---|---|---|---|
| R1 | 01 02 03 04 05 | 0,1 | 0 6 2 3 4 1 |
| R2 | 01 02 03 04 15 | 0,1 | 0 5 2 3 4 1 |
| R3 | 01 02 03 04 56 | 0,1 | 0 5 2 3 4 1 |
| R4 | 01 02 03 04 56 | 0,5 | 0 6 1 2 3 5 |
| R5 | 01 02 03 14 15 | 0,1 | 0 4 2 3 6 1 |
| R6 | 01 02 03 14 56 | 0,1 | 0 4 2 3 5 1 |
| R7 | 01 02 03 45 46 | 0,4 | 0 5 1 2 3 4 |
| E  | 01 02 03 04 05 | 0,6 | none (0 is pendant at 6): J = K₆ + pendant |

`checks/lemma7a_hand.py` (4) runs over all 27,896 · 21 labeled (M, pair) and confirms each is Shortcut A, isomorphic to one
of R1–R7 (path re-verified after transport), or isomorphic to E (exactly 42 labeled instances). The written cases are
therefore exhaustive.

**Lemma 7A, part (AH)** (non-pendant J, i.e. Δ(M) ≤ 4; S a 4-set). *Shortcut B:* x ∈ S, s ∈ S − {x}, t a J-neighbour of x
with t ≠ s, and J − x satisfies HC6+ for (s, t): then s…t–x is a Hamilton path of J with both ends in S. *Shortcut C:*
x ∉ S, s ∈ S a J-neighbour of x, J − {x, s} misses ≤ 1 edge, q ≠ s a J-neighbour of x, s₂ ∈ S − {s, q}: HC5 gives a
Hamilton q–s₂ path of J − {x, s}, so s–x–q…s₂ is a Hamilton path of J with ends s, s₂ ∈ S. Residual cases:

| case | M | S | Hamilton path |
|---|---|---|---|
| A1 | 01 02 03 04 56 | 1 2 3 4 | 1 3 4 5 0 6 2 |
| A2 | 01 02 12 34 56 | 3 4 5 6 | 3 0 5 1 6 2 4 |
| A3 | 01 02 13 24 56 | 3 4 5 6 | 3 0 5 1 2 6 4 |
| A4 | 01 02 13 45 46 | 2 3 5 6 | 2 1 4 0 5 6 3 |

`checks/lemma7a_hand.py` (5) confirms every labeled (M, S) with |M| ≤ 5, Δ(M) ≤ 4 is Shortcut B, Shortcut C, or
isomorphic to A1–A4 (path re-verified). **Pendant split:** Δ(M) = 5 with |M| ≤ 5 forces M = 5-star, J = K₆ + pendant.
"Moreover" (≥ 18 edges ⇒ Hamilton-connected) is not used downstream.

**Lean form.** The Lean proof (`L7Base`, `L7P6_00..07`, `L7AH_00..07`, `L7Gen`) follows the same principle without
iso-class transport: it fixes the pair (P6: a, b = 0, 1 after an equivalence `W ≃ Fin 7`) or the 4-set (AH: 0..3), then
splits on adjacency bits of J (`by_cases`, generated by `tools/gen_l7.py`, 875 + 983 leaves), closing each leaf by an
explicit path, by six known non-edges contradicting 16 ≤ |E(J)| (`miss6`), or by the degree hypothesis. No `decide` on
graphs; `decide` only on concrete `Fin 7` data.

## 4A. Hand proof of Lemma 4.1 (native, Neon review pending)

A cycle of weight 8 with L ∈ [3, 5] is a 4-cycle of F-edges (L = 4, weight 2·4) or a Hamilton cycle of K_S with exactly
3 F-edges (L = 5, 3·2 + 2·1); triangles weigh ≤ 6. So assume F is C₄-free with no Hamilton cycle having exactly 3 F-edges.
ex(5, C₄) = 6, so 4 ≤ e(F) ≤ 6, and the C₄-free graphs on 5 vertices with ≥ 4 edges are (up to isomorphism)
K₁,₄, P₅, chair, paw + K₁, K₃ + K₂ (4 edges); C₅, bull, cricket, tadpole (5 edges); butterfly (6 edges).
Each except K₁,₄ has a Hamilton cycle with exactly 3 F-edges (a..e = 0..4):

| F | edges | Hamilton cycle (3 F-edges) |
|---|---|---|
| P₅ | 01 12 23 34 | 0 1 2 4 3 |
| chair | 01 02 03 34 | 1 0 3 4 2 |
| paw + K₁ | 01 12 02 23 | 0 1 2 3 4 |
| K₃ + K₂ | 01 12 02 34 | 0 1 2 3 4 |
| C₅ | 01 12 23 34 04 | 0 1 2 4 3 |
| bull | 01 12 02 03 14 | 3 0 1 2 4 |
| cricket | 01 12 02 23 24 | 0 1 2 3 4 |
| tadpole | 01 12 02 23 34 | 0 1 2 4 3 |
| butterfly | 01 02 12 23 24 34 | 0 2 1 3 4 |

K₁,₄ survives: it has no C₄ and every Hamilton cycle passes the centre once, using exactly 2 F-edges. Hence F = K₁,₄
(and e(F) = 4). ∎ `checks/star5_hand.py` confirms the class list is complete, every witness, and the star exception.
The Lean proof (`Star5Base`, `Star5_A`, `Star5_B`, `Star5`) is a generated adjacency-bit case tree (`tools/gen_star5.py`,
174 leaves, split by `tools/split_star5.py`) with each leaf closed by an explicit weighted cycle or the star conclusion.

## 6. Status

All lemmas have hand arguments (§2–§4A), with one qualification (Neon #244 MINOR-1): in §3A the shortcuts HC5, HC6+, A, B, C and
every residual witness (R1–R7, E, A1–A4) are hand-proved, but that no other |M| = 5 configuration escapes the shortcuts is checked
by `checks/lemma7a_hand.py` (all 27,896 labeled graphs), not by hand. Lean proves Lemma 7A unconditionally (`L7P6`/`L7AH`, kernel
case trees) and does not use §3A. The whole proof is in Lean
(`src/K4D12`, 35 modules, headline `K4D12.c8free_strongClique_le_d12`). Stability and uniqueness at Δ = 12 are **not**
proved (out of scope). Native, Neon review pending.
