# Adversarial Critique: Target Theorem 1D ($\Delta \ge 7$) Proof & `LD7` Lean 4 Plan

- **Date:** 2026-11-29 (PST)
- **Reviewer:** Fresh, independent, adversarial critique session (`LD7CRIT`; read-only outside `STRC6/ld7/CRITIQUE_1D.md(+.sha256)` and `/tmp/ld7crit/`; zero Lean runs, zero LRAT, zero installs/git/web/sends/posts; zero touches to `W=29`, `memacct.py`, the guard, `LTS189`, `STRC6/ld3|ld8|ld10|cckp43`).
- **Inputs Audited:**
  - Human proof: [PROOF_1D_D7.md](file:///workspace/research/STRC6/ld7/PROOF_1D_D7.md) (`sha256sum -c PROOF_1D_D7.md.sha256`: `OK`)
  - Lean 4 plan: [PLAN_1D.md](file:///workspace/research/STRC6/ld7/PLAN_1D.md) (`sha256sum -c PLAN_1D.md.sha256`: `OK`)
  - Read-only verified baselines: `STRC6/cckp43/src/CCKP43/*.lean`, `STRC6/ld3/src/LD3/*.lean`, `STRC6/ld10/src/LD10/*.lean`, `STRC6/ld8/src/LD8/*.lean`, [PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md), [PROOF_1B_D10.md](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md), [PROOF_1C_D8.md](file:///workspace/research/STRC6/ld8/PROOF_1C_D8.md), [CRITIQUE_1B.md](file:///workspace/research/STRC6/ld10/CRITIQUE_1B.md), [CRITIQUE_1C.md](file:///workspace/research/STRC6/ld8/CRITIQUE_1C.md), pinned Mathlib `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib`.
  - Background: [ROUTES.md](file:///workspace/research/STRC6/d67/ROUTES.md), [PDREV.md](file:///workspace/research/STRC6/d6/PDREV.md) (never trusting `/tmp/d67/` or `/tmp/ld7plan/`; every finite claim independently re-derived and tested under `/tmp/ld7crit/`).

*(Written incrementally item by item per [BRIEF_LD7CRIT.md](file:///workspace/research/STRC6/BRIEF_LD7CRIT.md). Attacking the highest-risk `|U| ≤ 2` arguments first.)*

---
## 1. Adversarial Audit of Barriers 2 & 3 (`|U| ∈ {0, 1, 2}`: Lemmas D5–D11)

Because the `|U| ≤ 2` bounds were tight at $\Delta = 8$, we attacked Barriers 2 and 3 first, checking every inequality, case split, 6-cycle distinctness proof, and non-$H$ $G$-edge interaction line by line, and testing every finite claim via independent Python brute force and PySAT (`Glucose4`) in `/tmp/ld7crit/test_b2_b3.py` (`ulimit -v 1200000`, `nice -n 19`, `timeout 300`, `rc = 0`).

### 1.1 Line-by-Line Audit of Lemmas D5–D9 (Barrier 2: `|U| ∈ {0, 1}`)
- **Lemma D5 (`extR3_nbhd_edges_le`, `PROOF_1D_D7.md:179–198`):**
  - Part (1): For $S_0 \subseteq N_F(v)$ with $|S_0| = 4$, $v \notin N_F(v)$ gives $|C_0| = |\{v\} \cup S_0| = 5$ and $|E(F[C_0])| = 4 + |E(F[S_0])| \le 7$, hence $|E(F[S_0])| \le 3$. **SOUND.**
  - Part (2): $F[N_F(v)]$ is $P_5$-free (`LD8.c6free_neighbor_p5free`). Connected component $K$ on $m$ vertices: $m \in \{1, 2\}$ trivial; $m = 3 \implies \le 3$ (equality iff $K_3$); $m = 4 \implies \le 3$ by Part (1); $m \ge 5, P_4$-free $\implies \le m - 1$ by verified `LD8.conn_p4free_edges_le_pred` (`LD8/P5FreeConn.lean:89`, confirmed takes `5 ≤ Fintype.card W`); $m \ge 5$ with $P_4$ $(a, b, c, d) \implies$ every $z \in V(K) \setminus S_0$ has $\deg_K(z) = 1$ into $\{b, c\}$ by connectivity + $P_5$-freeness, so $|E(K)| = |E(K[S_0])| + (m - 4) \le 3 + m - 4 = m - 1$. **SOUND.**
  - Part (3): Every connected component satisfies $|E(K_i)| \le m_i$, with $|E(K_i)| \le m_i - 1$ unless $K_i \cong K_3$ ($m_i = 3$). Thus $3 \nmid d \implies |E(F[N])| \le d - 1$ (covers $d \in \{1, 2, 4, 5, 7\}$), and $d = 6 \implies |E(F[N])| \le 5 \lor F[N] \cong 2K_3$. **SOUND.**
- **Lemma D6 (`extR3_nr_indep` & `extR3_k3_cap`, `L200–208`):**
  - Part (1): Distinct $x, y \in A(r)$ with $xy \in E(F)$ plus $z \in A(r) \setminus \{x, y\}$ yield $\{v, r, x, y, z\}$ ($5$ pairwise distinct vertices) with $vx, vy, vz, rx, ry, rz, xy \in E(F)$, matching verified `LD8.ContainsF2` (`LD8/ExtR3.lean:171`) verbatim at `(a, b, c, d, e) = (v, r, x, y, z)`. **SOUND.**
  - Part (2): Triangle $T = \{x, y, z\} \subseteq N$ and $x, y \in A(r)$ give $8$ distinct edges on $\{v, r, x, y, z\}$, contradicting `IsExtR3Free F`. **SOUND.**
- **Lemma D7 (`c6free_p3_clique_nr_bound`, `L213–221`):**
  - Distinct $r_1, r_2 \in Q$ with $w_1 \in A(r_1), w_2 \in A(r_2)$ ($w_1 \neq w_2$) plus common $R$-neighbor $r_3 \in R \setminus \{r_1, r_2\}$ form simple $C_6$ $(v, w_1, r_1, r_3, r_2, w_2, v)$ (6 pairwise distinct vertices, 6 $F$-edges). Splitting $|Q^+| \le 1$ vs. $|Q^+| \ge 2$ yields $\sum_{r \in Q} |A(r)| \le \max(|Q|, M)$ unconditionally. **SOUND.**
- **Lemma D8 (`c6free_extR3_card_edges_le_h7`, `L227–268`) & Theorem D9 (`L269–274`):**
  - Every $(t, d)$ branch checked at $\Delta = 7$:
    - $t \in \{0, 1, 2\}$ trivial / `ExtR3`-free; $t = 3$ delegates directly to verified `LD8.c6free_card_edges_le_h8` (`≤ 14`).
    - $t = 4$ ($n \le 9$, target `18`): $d \le 4$ (`≤ 18`); $d = 5$ (`|E(R)| ≤ 2 → 5+4+7+2 = 18`; `|E(R)| = 3 → R ≅ K_3`, $|A(u)| \le 3$, Lemma D7 gives `e(N,R) ≤ 3`, total `15`); $d = 6$ (`2K_3 → 6+6+4+1 = 17`; `|E(N)| = 0 → 6+0+7+1 = 14`; `1 ≤ |E(N)| ≤ 5 → e(N, R) ≤ 6` via Lemma D6(1) + Tool (2) disjointness, total `6+5+6+1 = 18`); $d = 7$ (`r = 0 → 13`; `r = 1`: `|A| ≤ 5 → 18` or `|A| ≥ 6 → LD8.c6free_R_card_one_p3free → 7+3+7 = 17`).
    - $t = 5$ ($n \le 11$, target `25`): $d \le 4$ (`≤ 22`); $d = 5$ (`|E(R)| ≤ 5 → 5+4+11+5 = 25`; `r = 4, |E(R)| = 6 → K_4`, Lemma D7 gives `4`, total `19`; `r = 5, |E(R)| ∈ {6, 7}`: max-deg $k \in \{3, 4\}$, $Q = N_R(r_0)$ is a $P_3$-clique with $|A(u)| \le 4$, so $\sum_Q |A| \le 4$; $k = 4 \implies 9+5+7 = 21$; $k = 3$ forces $|E(R)| = 6$ via verified `LD8.classify_five_vert_ge7_edges` since both `IsK4Pendant` and `IsK2Join3K1` have a degree-4 vertex; $\deg_R(r_4) \ge 1 \implies 9+10+6 = 25$; $\deg_R(r_4) = 0 \implies R' \cong K_4$, Lemma D7 gives `4`, total `9+9+6 = 24`); $d = 6$ (`2K_3`: `|E(R)| ≤ 5 → 25`, `|E(R)| = 6 → K_4 → 22`; `|E(N)| ≤ 5`: `|E(R)| ≤ 4 → 25`, `|E(R)| ∈ {5, 6} → r = 4`, $R$ is a 4-vertex $P_3$-clique with $|A(u)| \le 4$, Lemma D7 gives `4`, total `21`); $d = 7$ (`7+6+9+3 = 25`).
    - Note for Lean plan (`PLAN_1D.md`): the Tool (2) disjointness property (`A(r_1) ∩ A(r_2) = ∅` when `|A(r_1)| ≥ 3, |A(r_2)| ≥ 2`) is a **local `have`** inside `LD8.c6free_bipartite_NR_bound` (`LD8/CaseU_Le2_Tools.lean:35`), NOT a public lemma; `LD7/ExtR3_Nbhd.lean` must factor it as a small public helper (~35 lines) for both `CaseU01_D7` and `CaseU2_K4K4`.
  - Superadditivity and monotonicity of $h_7 = (0, 3, 7, 14, 18, 25)$ verified on all pairs $a + b \le 5$; $|U| = 0 \implies 25$, $|U| = 1 \implies 7 + 18 = 25$. **SOUND.**

### 1.2 Line-by-Line Audit of Lemma D10 & Theorem D11 (Barrier 3: `|U| = 2`)
- **Lemma D10 (`c6free_extR3_le7_ge12_is_K4dotK4`, `L286–319`):**
  - Case 1 ($n = 6$): $d \le 3 \implies \le 9$; $d = 4 \implies |A(r_1)| \le 3 \implies \le 10$ or $|A(r_1)| = 4 \implies$ Lemma D6(1) $\implies 8$; $d = 5 \implies \le 9$.
  - Case 2 ($n = 7, d \le 3$): $\le 10$.
  - Case 3 ($n = 7, d = 4, r = 2$): $|E(N)| = 0 \implies 4+0+5+1 = 10$; $|E(N)| \ge 1 \implies$ Lemma D6(1) + Tool (2) disjointness give $e(N, R) \le 4$, forcing exact equality $|E(N)| = 3, e(N, R) = 4, r_1 r_2 \in E(F)$, $(|A(r_1)|, |A(r_2)|) \in \{(3, 1), (2, 2)\}$. Subcase $(3, 1)$ forces $F[N]$ to be a star centered at $x \in N \setminus A(r_1)$ with $\deg_F(x) = 4 = \Delta(F)$, hence $r_2 x \notin E(F)$, $r_2 a \in E(F)$ ($a \in A(r_1)$), yielding simple $C_6$ $(v_0, a, r_2, r_1, b, x, v_0)$. Subcase $(2, 2)$ proves every edge $xy \in E(F[N])$ meeting $A(r_1) \cup A(r_2)$ equals $A(r_1)$ or $A(r_2)$ (via $(v_0, y, x, r_1, r_2, w_2, v_0)$), giving $|E(F[N])| \le 2 < 3$ in both $A(r_1) = A(r_2)$ (`1 + 1`) and $A(r_1) \neq A(r_2)$ (`2 + 0`).
  - Case 4 ($n = 7, d = 5, r = 1$): $|A| \le 2 \implies \le 11$; $|A| = 4 \implies$ `LD8.c6free_R_card_one_p3free` gives $|E(N)| \le 2 \implies \le 11$; $|A| = 5 \implies$ Lemma D6(1) $\implies 10$; $|A| = 3 \implies |E(N)| = 4$, $A$ independent, $xy \notin E$ via $(v_0, a_3, r_1, a_1, x, y, v_0)$, and pigeonhole $\deg_A(b) \ge 2$ gives $(v_0, a_3, r_1, a_2, b, a_1, v_0)$.
  - Case 5 ($n = 7, d = 6, r = 0$): $|E(N)| \ge 6 \implies$ Lemma D5(3) forces $F[N] \cong 2K_3$, $|E(F)| = 12$, $F \cong K_4 \cdot K_4$. **SOUND.**
- **Theorem D11 (`case_U_eq_2_d7`, `L324–344`):**
  - Step 1: $2 h_7(t) \le 7t$ for $t \in \{0, 1, 2\}$ forces a unique $t_{C_0} = 3$ component $C_0$ ($|C_0| \le 7, |E(H[C_0])| = |E(H - U)| \ge 12$).
  - Step 2: Lemma D10 gives $H[C_0] \cong K_4 \cdot K_4$ (`12` edges); exact edge identity $|S| + |E(H[U])| = \deg_H(u_1) + \deg_H(u_2) + 12$ forces $|E(H[U])| = 0$ and $\deg_H(u_i) = 7 = \deg_G(u_i) \implies N_H(u_i) = N_G(u_i)$ (so $u_1 u_2 \notin E(G)$ and $|N_H(u_i) \cap I_0| = 7 - |N_G(u_i) \cap C_0|$).
  - Step 3: $\deg_G(v_0) \le 7$ with $6$ $H$-neighbors in $T_1 \cup T_2$ gives WLOG $u_2 v_0 \notin E(G)$; simple $C_6$ $(u_2, a, a', v_0, b', b, u_2)$ gives WLOG $N_G(u_2) \cap T_2 = \emptyset$, hence $|N_G(u_2) \cap C_0| \le 3$ and $|N_H(u_2) \cap ((V \setminus U) \setminus T_2)| \ge 4 \ge 2$; verified **`LD10.u4_k3_claimA_nonempty_C0_nbr`** (`LD10/CaseU4_K3.lean:381`, confirmed directly NOT to assume $|U| = 4$ or edgelessness outside $T_2$) yields a contradiction. **SOUND.**

### 1.3 Independent Brute-Force & PySAT Results (`/tmp/ld7crit/test_b2_b3.py`)
- **Lemma D5 (`d = 1..6` exact brute force over all $2^{\binom{d}{2}}$ graphs + `d = 7` PySAT):** Exact maxima `(0, 1, 3, 3, 4, 6, 6)`, connected maxima `≤ d - 1` for $d \neq 3$, `0` non-$2K_3$ graphs at $d = 6, |E| = 6$. **PASS.**
- **Lemma D7 (`P_3`-clique cap):** Exhaustive brute force across all subset tuples for $|N| \in \{3, 4, 5\}, |Q| \in \{1, 2, 3\}$: `0` violations. **PASS.**
- **Lemma D8 (`t = 4, 5`) & Lemma D10 adversarial counterexample search (PySAT `Glucose4`, forbidding only `C_6`, `F_1`, `F_2`):**
  - `n = 6`: exact max `9` (`|E| ≥ 10` UNSAT, `< 12`).
  - `n = 7`: `|E| ≥ 13` UNSAT; ALL **`70/70`** labeled models of `|E| ≥ 12` are exact $K_4 \cdot K_4$ (`deg_seq = (3,3,3,3,3,3,6)`).
  - `n = 8, Δ ≤ 7`: `|E| ≥ 15` UNSAT.
  - `n = 9, Δ ≤ 7`: exact max `15` (`|E| ≥ 16` UNSAT, well below $h_7(4) = 18$).
  - `n = 9, d = 6, r = 2, |E(N)| ≥ 1, e(N, R) ≥ 7`: UNSAT (confirms the `PDREV`-sensitive $d = 6$ subcase).
  - `n = 11, Δ ≤ 7` (all max degrees $d \in \{5, 6, 7\}$): `|E| ≥ 26` UNSAT (no counterexample to $h_7(5) = 25$).
  - All `210` 6-edge and `30` 7-edge `ExtR3`-free 5-vertex graphs (all `30` 7-edge have $k = 4$) and all `7` 4-vertex graphs with `5..6` edges verified against every intermediate assertion of Lemma D8: **`0` failures**.

---

## 2. Adversarial Audit of Barrier 1 (`|U| = 5` for $\Delta \ge 7$: Lemmas D1–D2, Theorem D3, Corollary D4)

### 2.1 Line-by-Line Audit (`PROOF_1D_D7.md` §2, `L70–170`)
- **Lemma D1 (`twoK2_C6` & `twoK2_trigger`, `L74–86`):** 6-cycle $(a_1, b_1, y, b_2, a_2, x)$ has 6 pairwise distinct vertices across disjoint $U, I_0$ and 6 $G$-edges (chords allowed); Step 5 wrapper via `LD3.step5_bipartite_C6_common_nbrs` gives $|S_{a_1}^0 \cap S_{a_2}^0| \ge 2$ and $|S_{b_1}^0 \cap S_{b_2}^0| \ge 1$ whenever $\max(g(a_1), g(a_2)) + 3 \le \Delta$ and $\max(g(b_1), g(b_2)) + 2 \le \Delta$ (`≤ 4, ≤ 5` at $\Delta \ge 7$). **SOUND.**
- **Lemma D2 (`u5_algebraic_d7`, `L92–142`):** Every branch of Subcases 1 ($|N| = 4$), 2 ($|N| = 3$), and 3 ($|N| = 2$, Orderings (i)–(iii)) checked line by line. **SOUND**, with two minor prose nits:
  1. `L106` parenthetical: writes "(hence $f(a) \le 3$ since $2f(a) \le f(a) + f(b) \le 7$)"; `f(a) ≤ 3` actually comes directly from $4 f(a) \le f(a) + f(b) + f(x_3) + f(x_4) \le 15$ (not from $f(a) + f(b) \le 7$, which follows *after* $f(a) \le 3, f(b) \le 4$). *(Minor prose nit; mathematically true.)*
  2. `L134` vertex ordering: writes "$(c, r_i, b, a)$ satisfies **(2K2₇)** ($\max(2, f(b)) \le 5$, $\max(f(r_i), f(a)) \le 4$)", which swaps the two pairs relative to **(2K2₇)**'s asymmetric order on `L97` ($\max(f(a_1), f(a_2)) \le 4, \max(f(b_1), f(b_2)) \le 5$); the exact ordered witness is $(r_i, c, a, b)$. *(Minor prose/Lean note; valid by Lemma D1 symmetry.)*
  *(Note also that `L108`'s branch $f(x_3) \ge 5$ is vacuously unreachable since $|E_{\mathrm{in}}| = 0 \implies d_a = d_b = 3 \implies \sum f \ge 16 > 15$, making the implication trivially valid.)*
- **Theorem D3 (`L148–158`) & Corollary D4 (`L160–166`):** Verified directly against `LD3/CaseU5_Accounting.lean:57, 208, 415` (`6 ≤ Δ` and `7 ≤ Δ`, `u5_p3weak_trigger` takes `Ma + Mb + 3 ≤ Δ + dc` and closes `h1, h2, h3` cleanly at $\Delta \ge 7$), `LD8/CaseU5_SumExact.lean:235` (`u5_case_B_card_one_p3u` already proves `≤ 4, ≤ 5`), `LD8/ExtR3.lean:117, 202, 307`, and `LD8/FiveVertGe7.lean:336`. Zero circularity. **SOUND.**

### 2.2 Independent Brute-Force Results (`/tmp/ld7crit/test_b1_u5.py`)
- Exhaustively enumerated all $2^{10} = 1{,}024$ labeled 5-vertex graphs and all `205,184` labeled $(G[U], e)$ tuples (`|B| = 0`: `100`, `|B| = 1`: `1,510`, `|B| ≥ 2`: `203,574`), executing EVERY branch and intermediate assertion of Lemma D2 across ALL `443,385` `min e_c` tie-breaking choices and verifying `LD3.u5_p3weak_trigger` arithmetic at $\Delta = 7$: **`0` failures**. **PASS.**

---
## 3. Adversarial Audit of Barrier 4 (`|U| = 3` for $\Delta \ge 7$: Lemmas D12–D13, Theorem D14)

### 3.1 Line-by-Line Audit (`PROOF_1D_D7.md` §5, `L352–412`)
- **Lemma D12 (`u3_has_triangle_d7`, `L360–381`):**
  - Confirmed directly in `LD10/CaseU4_K3.lean:560, 725` that `u4_k3_claimC_Uge2_clique` and `u4_k3_claimD_card_le_two_and_other_le_two` require **only** `Disjoint U T` and $T$ a triangle in $H$ (no $|U| = 4$ or edgeless-complement hypothesis).
  - Exact edge partition $|S| = |E(H[U])| + \sum_{u \in U} |N_H(u) \cap (V \setminus U)| + |E(H - U)|$, using $|N_H(u) \cap (V \setminus U)| + d_H(u) \le 7$, $|N_H(u) \cap (V \setminus U)| + d_G(u) \le 7$, and $|N_H(w) \cap (V \setminus U)| \le |N_G(w) \cap T| + 1$ for $w \notin U_{\ge 2}$.
  - All three cases $|U_{\ge 2}| \in \{0, 1, 2\}$ checked (subtraction-free): `|U_ge2| = 0 → ≤ 15 + 7 = 22`; `|U_ge2| = 1 → |E(H[U])| ≤ d_H(u_1) + 1 → ≤ 16 + 7 = 23`; `|U_ge2| = 2 → u_1 u_2 ∈ E(G) → d_G(u_1) + d_G(u_2) = |E(G[U])| + 1 ≥ |E(H[U])| + 1`, `|N_G(w_0) ∩ T| ≤ 2 → ≤ 16 + 7 = 23`. **SOUND.**
- **Lemma D13 (`u3_trifree_dichotomy_d7`, `L387–400`):**
  - Step 1: Every triangle-free component with $t_C \le 1$ has $\le 2 t_C$ edges, so $|E(H - U)| \ge 5$ forces a unique component $W$ with $t_W = 2$ ($|W| \in \{4, 5\}$, $|E(H[W])| = |E(H - U)| \ge 5$, all other components edgeless).
  - Step 2 ($\Delta(H[W]) \ge 3$): $A := N_{H[W]}(x_0)$ is independent in $H[W]$ by triangle-freeness, so $T := W \setminus A$ ($|T| \le 2$) covers all edges of $H[W]$; extending $T$ inside $W$ ($|W| \ge 4 \ge 2$) to $T'$ of size $2$ gives $5$-vertex cover $U' := U \cup T'$ with $|E(H - U')| = 0$, closed directly by Theorem D3 (`case_U_eq_5_d7_of_del0`). Zero circularity.
  - Step 3 ($\Delta(H[W]) \le 2$): Handshake $10 \le 2|E(H[W])| \le 2|W| \le 10$ forces $|W| = 5$, $|E(H[W])| = 5$, $2$-regular; explicit $5$-cycle extraction $(w_0, w_1, w_2, w_3, w_4, w_0)$ verified (every non-edge check justified: $w_1 w_4 \notin E$ by triangle-freeness, $w_2 w_4 \notin E$ else $\deg_{H[W]}(w_3) = 0$); `LD8.hasP5In_no_common_ext_nbr` forbids consecutive $C_5$-neighbors for every $u \in U$, giving $c_u \le 2$; exact degree saturation $|S| + |E(H[U])| = \sum_{u \in U} \deg_H(u) + 5 \le 26$ forces $|E(H[U])| = 0$ and $N_H(u) = N_G(u)$ ($G[U] = 3K_1$); verified `LD3.u4_triple_inter_bound` (`LD3/CaseU4.lean:271`, no $|U| = 4$ hypothesis) gives $|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge 5 - c_{u_3} \ge 3$, triggering `LD3.K33_contains_C6`. **SOUND.**
- **Theorem D14 (`case_U_eq_3_d7`, `L402–407`):** Exhaustive dispatch ($\Delta \ge 8 \to$ `LD8.case_U_eq_3_d8`; $\Delta = 7$: $|E(H - U)| \le 4 \implies |S| \le 25$; $|E(H - U)| \le h_7(2) = 7$ via Corollary D4 + Lemma D8; split on existence of a triangle in $H - U \to$ Lemma D12 vs. Lemma D13). **SOUND.**

### 3.2 Independent Brute-Force Results (`/tmp/ld7crit/test_b4_u3.py`)
- Exhaustively tested all `162` `(G[U], H[U] ≤ G[U], valid U_ge2)` configurations for Lemma D12: exact max `|S| ≤ 23 ≤ 25`, `0` failures.
- Exhaustively tested all `64` 4-vertex and `1,024` 5-vertex labeled graphs for Lemma D13 (`n = 4`: `7` $K_3$-containing, `0` other; `n = 5`: `521` $K_3$-containing, `70` tri-free with $\Delta \ge 3$ and $\tau \le 2$, `12` $C_5$ with exact 5-cycle extraction verified, `0` unclassified) and confirmed $\alpha(C_5) = 2$: **`0` failures**. **PASS.**

---
## 4. Adversarial Audit of Barrier 5 (`|U| = 4` for $\Delta \ge 7$: Lemmas D15–D17, Theorem D18)

### 4.1 Line-by-Line Audit (`PROOF_1D_D7.md` §6, `L415–555`)
- **§6.1 Exact $C_0$ Split (`L419–430`):** $\sum t_C = 0 \implies C_0 = \emptyset$; $\sum t_C = 1 \implies$ `LD10.exists_unique_comp_k3_or_le_two` yields either $K_3$ (closed verbatim by verified `LD10.case_U_eq_4_k3_killer` at `7 ≤ Δ`, confirmed `LD10/CaseU4_K3.lean:812`) or $|E(H[C_0'])| \le 2$: `0` edges $\to C_0 = \emptyset$; `1` edge $\to$ shrink $C_0$ to the 2 endpoints (`|C_0| = 2`, `|E(H[C_0])| = 1`); `2` edges $\to$ `LD8.exists_p3_of_card_le_three_edges_ge_two_ld8` (`LD8/CaseU4_Cases_D8.lean:333`) gives $C_0 = \{p, q, r\}$ with $pq, qr \in E(H)$. `LD3.k3_u4_accounting` (`LD3/CaseU4.lean:124`) gives $|E(G[U])| + m_{\mathrm{ex}} + e \le 2 + |E(H[C_0])|$ at $\Delta = 7, |S| \ge 26$. **SOUND.**
- **Lemma D15 (`u4_le1_edge_algebraic_d7`, `L437–457`):** Shifted $B_{\mathrm{ok}}$ argument ($c_x \le 2$, $|E| + e \le 3$, threshold $d_x + c_x + 2e_x \le 4$) verified line by line: $|B| \ge 1$ by handshake; $|B| = 1 \implies$ `P3+u` with $\le 4, \le 4$; $|B| \ge 2 \implies B_{\mathrm{ok}} \neq \emptyset$ (every $x \in B \setminus B_{\mathrm{ok}}$ has $e_x \ge 1$, else $|E| + e \ge 4 > 3$), tie-breaker `4 * (d_x + c_x) + (3 - e_x)` exact since $e_x \le 2$ on $B_{\mathrm{ok}}$, Orderings (i)–(iii) all yield $M_a + M_b \le d_c + c_c + 4$, $M_a \le 3$, $M_b \le 4$, triggering `LD8.p3_plus_u_trigger` or `LD3.u4_triple_inter_bound` + `LD3.P3_weak_C6` cleanly at $\Delta = 7$. **SOUND.**
- **Lemma D16 (`u4_p3_rules_sound`, Rules M1–M4 and P1–P6, `L464–490`):**
  - M1, M2, M3, M4 (`comp_tri_C6` via $(a, z, b, x, c, y, a)$ with $|S_a^0 \cap S_b^0| \ge 3$, $|S_a^0 \cap S_c^0|, |S_b^0 \cap S_c^0| \ge 2$): all $r_x^{C_0}$-safe and vertex-distinct.
  - P1 ($(u, p, q, r, v, w, u)$), P2 ($(a, p, q, r, b, w, a)$), P4 ($(a, b, c, d, y, x, a)$), P5 ($(a_1, w, a_2, b_2, x, b_1, a_1)$), P6 ($(a, b, w, u, y, x, a)$ valid regardless of whether $au \in E(G)$): all 6 vertices pairwise distinct across disjoint $U, C_0, I_0$ and all 6 edges in $G$.
  - **P3 (`$r_u^{C_0}$`-safe):** $m_u = N_G(u) \cap C_0 = \emptyset \implies$ BOTH $c_u = 0$ AND $r_u^{C_0} = 0$, giving exact $|N_u^0| + d_u + e_u = 7$. Every $w \in N_u^0$ missing $q$ must hit BOTH $p$ and $r$ (strong-cliquehood of $uw \in S$ against $pq, qr \in S$); two distinct such $w_1, w_2$ form simple $C_6$ $(u, w_1, p, q, r, w_2, u)$, so $|N_u^0 \cap N_G(q)| + 1 \ge |N_u^0|$. Disjointness of $\{p, r\} \subseteq C_0$, $N_G(q) \cap U$, and $N_u^0 \cap N_G(q) \subseteq I_0$ gives $2 + c_q + |N_u^0| \le \deg_G(q) + 1 \le 8$, hence $1 + c_q \le d_u + e_u$ (completely subtraction-free and immune to non-$H$ $G$-edges). **SOUND.**
- **Lemma D17 (`u4_p3_symbolic_d7`, All 9 Graphs, `L495–547`) & Theorem D18 (`L548–551`):** The 9 classes cover all $1 + 6 + 15 + 20 + 15 = 57$ labeled 4-vertex graphs with $|E| \le 4$. Every single subcase of Graphs 1–9 checked line by line (including Graph 2 Subcases 2A–2C and Graph 7's `P6` on $(p_1, p_0, p_2)$, which holds symmetrically whether $c_{p_1} = 3$ or $c_{p_2} = 3$). **SOUND.**

### 4.2 Independent Brute-Force Results (`/tmp/ld7crit/test_b5_u4.py`)
- **Lemma D15:** Exhaustively checked all `17,820` labeled $(G[U], e, c)$ tuples across every `B_ok` tie-breaking maximizer (`B1: 324`, `Ord1: 14,004`, `Ord2: 3,456`, `Ord3: 36`): **`0` failures**.
- **Lemmas D16–D17:** Exhaustively executed the exact 9-graph symbolic proof across all `57` labeled 4-vertex graphs (`|E| ≤ 4`) and all **`2,539,520`** labeled `(G[U], e, m_0, m_1, m_2, m_3)` mask tuples, confirming only Rules M1–M4 and P1–P6 are invoked (all 10 rules exercised, zero P7): **`0` failures**. **PASS.**

---
## 5. Exhaustive Audit of All $\Delta \ge 8$ Barriers & Sharpness at $\Delta = 7, 8$

### 5.1 Exhaustive Audit of Every $\Delta \ge 8$ Site in `PROOF_1A` / `PROOF_1B_D10` / `PROOF_1C_D8` & `LD3` / `LD10` / `LD8`
Running `rg` over all `hΔ` and `≤ Δ` sites across `STRC6/ld3/src/LD3/*.lean`, `STRC6/ld10/src/LD10/*.lean`, and `STRC6/ld8/src/LD8/*.lean` confirms `PROOF_1D_D7.md` §1.3 is **100% exhaustive (`0` missed barriers)**:
- **Reused verbatim ($\Delta$-free or already `≤ 7`):** `LD3.matchingNumber_le_five`, `LD3.tutte_berge_exists`, `LD3/CommonC6.lean`, `LD3.k3_u4_accounting`, `LD3.u4_triple_inter_bound`, `LD3.step4_u5_accounting`, `LD3.case_U5_compl_maxdeg_le_one` (`6 ≤ Δ`), `LD3.u5_p3weak_trigger` (`7 ≤ Δ`), `LD10/CaseU5_SumBound.lean`, `LD10/CaseU4_K3.lean` (`case_U_eq_4_k3_killer` at `7 ≤ Δ`, `u4_k3_claimA..D`), `LD8/CommonP3u.lean`, `LD8/P5FreeConn.lean`, `LD8/P5Free.lean`, `LD8/CaseU_Le2_Tools.lean`, `LD8/ExtR3.lean`, `LD8/FiveVertGe7.lean`, `LD8/CaseU5_SumExact.lean` (`u5_case_B_card_one_p3u` already proves `≤ 4, ≤ 5`), `LD8.c6free_card_edges_le_h8` (`t = 3`), and `LD8/CaseU4_Cases_D8.lean` (4-vertex/P3 extraction helpers).
- **All $\Delta \ge 8$ barriers explicitly listed and closed in `PROOF_1D_D7.md`:**
  1. `LD8/CaseU5_{N43,N2,D8}.lean` (`8 ≤ Δ`) $\to$ **Barrier 1 (`|U| = 5`, §2)**
  2. `LD8/CaseU_Le2_D8.lean` (`8 ≤ Δ`, `|U| ∈ {0, 1}`) $\to$ **Barrier 2 (`|U| ∈ {0, 1}`, §3)**
  3. `LD8/CaseU_Le2_D8.lean` (`8 ≤ Δ`, `|U| = 2`) $\to$ **Barrier 3 (`|U| = 2`, §4)**
  4. `LD8/CaseU3_{Tools,D8}.lean` (`8 ≤ Δ`) $\to$ **Barrier 4 (`|U| = 3`, §5)**
  5. `LD8/CaseU4_{Algebra_D8,D8}.lean` (`8 ≤ Δ`) $\to$ **Barrier 5 (`|U| = 4`, §6)**
  6. `LD8/Main.lean` & `LD8/Sanity.lean` (`8 ≤ Δ` wrappers; `hairyK5Delta_*` helpers already take `5 ≤ Δ`) $\to$ re-wrapped in `LD7/Main.lean` & `LD7/Sanity.lean`.
- **Acyclicity confirmed:** Barrier 1 (`|U| = 5`) $\to$ Corollary D4 (`IsExtR3Free`) $\to$ Barriers 2, 3, 4; Barrier 5 (`|U| = 4`) is completely independent. Zero circularity.

### 5.2 Sharpness Verification (Hairy $K_5$ at $\Delta = 7$ and $\Delta = 8$) & Concrete Graph Checks (`/tmp/ld7crit/test_sharpness_and_graphs.py`)
- **$\Delta = 7$ (`hairyK5Delta_d7 7`):** $|V| = 5(7 - 3) = 20$ ($5$ core vertices of deg `7` + `15` pendant leaves of deg `1`), exact $\Delta(G) = 7$, $|S| = \binom{5}{2} + 15 = 25 = 5(7) - 10$, exact simple-cycle DFS `has_C6 = False`, exact line-graph BFS $\max \operatorname{dist}_{L(G)} = 2$ across all $25 \times 25$ edge pairs. **PASS.**
- **$\Delta = 8$ (`hairyK5Delta_d7 8`):** $|V| = 5(8 - 3) = 25$ ($5$ core + `20` leaves), exact $\Delta(G) = 8$, $|S| = 10 + 20 = 30 = 5(8) - 10$, `has_C6 = False`, $\max \operatorname{dist}_{L(G)} = 2$. **PASS.** (Also verified identically for all $\Delta \in \{5..12\}$.)
- **Sanity S5 witness `k4dotK4Witness7` (`Fin 7`):** Confirmed exact `12` edges, degree sequence `(6, 3, 3, 3, 3, 3, 3)`, `IsC6Free = True`, and `IsExtR3Free = True` (all $\binom{7}{5} = 21$ 5-sets have $\le 7$ edges and contain neither $F_1$ nor $F_2$). **PASS.**
- **Concrete graph-level Rule P3 check:** Exhaustively tested all $2^8 = 256$ edge extensions on $6$ vertices (`u`, `C₀ = P₃`, `w₁, w₂ ∈ N_u^0`, arbitrary non-$H$ $G$-edges including `pr, w₁w₂`): across all `24` valid $C_6$-free strong-clique extensions, `0` violations of `w₁ q ∈ E ∨ w₂ q ∈ E`. **PASS.**

---
## 6. Adversarial Audit of the Lean 4 Plan (`PLAN_1D.md`)

### 6.1 Direct Verification of Every Cited Mathlib & Upstream Declaration (`/tmp/ld7crit/check_plan_decls.py`)
Every declaration cited in `PLAN_1D.md` §3 and §4.1–4.2 was verified directly against `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib` and `STRC6/{cckp43,ld3,ld10,ld8}/src/`:
- **Pinned Mathlib (`0df444a3`): `46/46` exact `file:line` & type matches** (all `Data/Finset/Card.lean` [`L66..814`, zero `card_eq_five`], `Data/Finset/Max.lean` [`L528, 534`], `Algebra/BigOperators/Group/Finset/Basic.lean` [`L49, 104, 144, 747 (@[to_additive] sum_erase_add), 973`], `Algebra/Order/BigOperators/Group/Finset.lean` [`L108 (@[to_additive] sum_le_sum), 242 (@[to_additive] sum_le_card_nsmul)`], `SetTheory/Cardinal/Finite.lean:45`, `Data/Set/Card.lean:628`, `Combinatorics/SimpleGraph/{Basic,Finite,DegreeSum,Maps,LineGraph,Metric,Connectivity/Connected}.lean`).
- **Read-only upstream `CCKP43` / `LD3` / `LD10` / `LD8`: `79/79` exact `file:line` & signature matches:**
  - `CCKP43/Defs.lean`: `3/3` (`:30, 79, 511`)
  - `LD3/*.lean`: `23/23` (`Defs`, `TutteBergeEasy`, `TutteBerge`, `CommonC6`, `CaseU4`, `CaseU5_Accounting`)
  - `LD10/*.lean`: `12/12` (`CaseU5_SumBound`, `CaseU4_K3` — confirmed `claimA`, `claimC`, `claimD` require only `Disjoint U C₀` and `H[C₀] ≅ K₃`, and `case_U_eq_4_k3_killer` takes `7 ≤ Δ`)
  - `LD8/*.lean`: `41/41` (`CommonP3u`, `P5FreeConn`, `P5Free`, `CaseU_Le2_Tools`, `CaseU_Le2_D8`, `CaseU5_SumExact`, `CaseU5_N43`, `CaseU5_N2`, `ExtR3`, `FiveVertGe7`, `CaseU3_D8`, `CaseU4_Cases_D8`, `CaseU4_D8` — note `LD8.CaseU4_Cases_D8` transitively imports `LD10.CaseU5_SumBound` via `LD8.CaseU4_Tools_D8`).
- **One hidden local-lemma trap caught (`MAJOR-2`):** `LD8/CaseU_Le2_Tools.lean:35` (`hA_disj`, Tool (2) disjointness) is a local `have`, NOT an exported lemma, and `LD8/P5Free.lean:45` (`card_edgeFinset_eq_sum_components`) is `private`. Both must be provided in `LD7` without editing `LD8`.

### 6.2 Compliance Checklist Against `BRIEF_LD7CRIT.md`
- **Signature faithfulness (`LD7` vs. `PROOF_1D_D7.md`):** All 18 lemmas/theorems (D1–D18) and 3 headline theorems match `PROOF_1D_D7.md` 1-to-1; see `MAJOR-2` regarding omitted `U4P3Ctx` fields and `MINOR-3` regarding `hTB` in `Main.lean`.
- **Upstream read-only discipline:** Strictly enforces zero edits to `CCKP43`, `LD3`, `LD10`, `LD8` (pre- and post-replay `HASHES.sha256` checks); all new code in namespace `LD7` with `_d7` names.
- **Targeted imports & hygiene:** Zero `import Mathlib`, zero `Mathlib.Tactic.*`, zero `interval_cases`, zero `native_decide`, zero large-type `decide`, zero `sorry`/`admit`/`axiom`/`set_option`/`local instance`/`#eval`/`#reduce`; Gate 3 greps comments and docstrings too.
- **`DecidableRel` / `DecidableEq` instance diamond (`LD10/CRITIQUE_1B.md MAJOR-1`):**
  - `LD7/Main.lean` replicates verified `LD8/Main.lean:15–96` verbatim (pure-Mathlib public theorems outside `open scoped Classical`, bridging caller's `[DecidableRel G.Adj]` via `convert (G.degree_le_maxDegree v).trans hmax; rfl`). **CLEAN.**
  - `LD7/Sanity.lean` declares computable `DecidableRel` **only** on `hairyK5Delta_d7` and declares **zero** `DecidableRel` instance on `k4dotK4Witness7`, proving `k4dotK4_nonvacuity_d7` inside `section ClassicalSanity; open scoped Classical` with `degree_lt_card_verts` and propositional `ext` for `edgeFinset.card = 12`. **CLEAN.**
- **Headline statement purity & non-vacuity:** `c6free_strongClique_le_d7`, `c6free_strongClique_le_maxDegree_d7`, `c6free_strongClique_le_fin_d7` use 100% pure Lean/Mathlib head symbols and accept caller's `[DecidableRel G.Adj]`; sharpness & non-vacuity verified by S1–S5 (`∀ Δ ≥ 7`, concrete `Δ = 7` [`Fin 20`, `25`], concrete `Δ = 8` [`Fin 25`, `30`], `Fin 0`, and `k4dotK4Witness7` [`Fin 7`, `12`]).
- **Module LOC (`≤ ~420`) & Memory (`≤ ~250 MB`) Calibration:** Direct apples-to-apples calibration against verified `LD8` (`BUILD_REPORT.md` & `VERIFY_1C.md`) shows **five planned modules** (`ExtR3_Nbhd`, `CaseU01_D7`, `CaseU5_N2_D7`, `CaseU4_P3_Rules`, `Sanity`) substantially underestimate LOC (`~470–600 LOC` realistically) and `CaseU4_D7` holds heavy transitive `.olean`s during `~140 LOC` of `P₃` wiring. See **`MAJOR-1`** below.

---

## 7. Findings and Concrete Fixes

### BLOCKING Findings
*None (`0` BLOCKING findings).*

### MAJOR Findings

#### `MAJOR-1`: Five Planned Modules Will Breach `≤ ~420 LOC` (and Risk `≤ ~250 MB` RSS) Calibrated Against Verified `LD8` — Promote Upfront Splits (19 → 25 Modules)
- **Location:** [PLAN_1D.md §2.3–2.4, §3.1–3.2, Risk R1 (lines 212–439, 502)](file:///workspace/research/STRC6/ld7/PLAN_1D.md#L259-L285).
- **Problem:** Comparing directly against exact measured LOC and `.olean` sizes in verified `LD8` (`STRC6/ld8/BUILD_REPORT.md`):
  1. **`ExtR3_Nbhd` (est. `~370` LOC):** `LD8/P5FreeConn.lean:196–377` (Case 2 alone) is `182` LOC; `LD8/P5Free.lean:45–163` (`card_edgeFinset_eq_sum_components` is `private`) is `119` LOC; adding `d = 6` `2K₃` extraction (`~55`), `extR3_four_set_edges_le_three` (`~25`), `extR3_nr_indep` (`~50`), `extR3_k3_cap` (`~45`), `c6free_p3_clique_nr_bound` (`~60`), and missing public Tool (2) disjointness (`~45`) totals **`~550–600` LOC**.
  2. **`CaseU01_D7` (est. `~370` LOC):** Verified `LD8/CaseU_Le2_D8.lean` (with zero $P_3$-clique or `ExtR3` subcases) is already `318` LOC; adding `t = 4` (`~190`), `t = 5` (`~250`), and `h7`/`delGraph_edges_le_h7`/`case_U_le_1_d7` (`~100`) totals **`~510–580` LOC**.
  3. **`CaseU5_N2_D7` (est. `~340` LOC):** Verified `LD8` needed `418` LOC (`LD8/CaseU5_N2.lean`, `11 s`, `2.1 MB` `.olean`, Ordering (ii) only) + `100` LOC (`LD8/CaseU5_D8.lean:16–114`, Ordering (iii) only) for the simpler $\Delta = 8$ proof; `LD7`'s richer `|N| = 2` proof realistically totals **`~480–560` LOC**, while also pulling in `4.3 MB` of unused `LD8.CaseU5_{N43,N2}` `.olean`s just for `~75` lines of helpers.
  4. **`CaseU4_P3_Rules` (est. `~360` LOC) & `CaseU4_D7` (est. `~140` LOC):** `CaseU4_P3_Rules` packs `U4P3Ctx` + `card_nbr_p3` + `c_q` sum + 10 rules (incl. `~70`-LOC `P3`) + `FourVertClass` + 9-graph `classify_four_vert_le4` (`~150`) = **`~470–510` LOC**. Meanwhile `CaseU4_D7` does `~140` LOC of `C₀` normalization + `U4P3Ctx` assembly + 9-branch dispatch while loading both `LD8.CaseU4_D8` (`4.47 + 4.44 + 2.23 MB` transitive `.olean`s) and `LD10.CaseU4_K3` (`2.4 MB`).
  5. **`Sanity` (est. `~350` LOC):** Verified `LD8/Sanity.lean:1–263` (`hairyK5Delta` + S1–S4) is already `263` LOC; adding `k4dotK4Witness7` with fully structural (zero large-`decide`) proofs of `IsC6Free` (`~50`), `IsExtR3Free` (`~100`), explicit 12-edge `Finset` card (`~35`), and `k4dotK4_nonvacuity_d7` (`~25`) totals **`~470–500` LOC**.
- **Concrete Fix:** Promote the Risk R1 splits upfront (from `19` to `25` modules, every single module comfortably `≤ ~350` LOC and `≤ ~235 MB`):
  1. Split `ExtR3_Nbhd` $\to$ **`LD7/ExtR3_Nbhd.lean`** (`~320` LOC: Lemma D5) + **`LD7/ExtR3_Tools.lean`** (`~220` LOC: Lemmas D6–D7 + public `c6free_nr_disjoint_of_ge3_ge2`).
  2. Split `CaseU01_D7` $\to$ **`LD7/CaseU1_D7.lean`** (`~260` LOC: `h7`, `t = 4`) + **`LD7/CaseU0_D7.lean`** (`~310` LOC: `t = 5`, `delGraph_edges_le_h7`, `case_U_le_1_d7`).
  3. Split `CaseU5_N2_D7` $\to$ **`LD7/CaseU5_N2_Ord2_D7.lean`** (`~270` LOC) + **`LD7/CaseU5_N2_Ord3_D7.lean`** (`~240` LOC); optionally inline the `~75` lines of `two_le_nonEdgeCount_of_nonAdj` / `u5_N2_extract_AB` / `u5_degIn_le*` helpers to avoid loading `4.3 MB` of `LD8.CaseU5_{N43,N2}` `.olean`s.
  4. Split `CaseU4_P3_Rules` $\to$ **`LD7/CaseU4_P3_Rules.lean`** (`~320` LOC) + **`LD7/CaseU4_Classify.lean`** (`~170` LOC: `FourVertClass` + `classify_four_vert_le4`); move `U4P3Ctx` construction + 9-branch dispatch into **`LD7/CaseU4_P3_D7.lean`** (`~95` LOC, importing NEITHER `LD10.CaseU4_K3` NOR `LD8.CaseU4_D8`), leaving **`LD7/CaseU4_D7.lean`** as a `~50`-LOC thin dispatcher (matching `LD8/CaseU4_D8.lean` at `37` LOC).
  5. Split `Sanity` $\to$ **`LD7/Sanity.lean`** (`~265` LOC: S1–S4 `hairyK5Delta_d7` + `empty_graph_nonvacuity_d7`) + **`LD7/Sanity_K4K4.lean`** (`~210` LOC: S5 `k4dotK4_nonvacuity_d7`, importing `LD7.CaseU2_K4K4`, with `#print axioms`).
  6. Update the DAG, `replay.sh` `MODS=(...)` (`25` modules), and Gate 1 total (`43 + 25 = 68` modules).

#### `MAJOR-2`: Omitted `U4P3Ctx` Fields Required by Rules `P1`–`P6` & Missing Public Tool (2) Disjointness Helper
- **Location:** [PLAN_1D.md lines 340, 349, 391–395](file:///workspace/research/STRC6/ld7/PLAN_1D.md#L391-L395).
- **Problem:**
  1. `structure U4P3Ctx` (`L391`) omits four fields strictly required by the proofs in Modules 13–16: (a) `hrx_le : ∀ x ∈ U, rxC₀ x ≤ (G.neighborFinset x ∩ C₀).card` (or the exact `k3_u4_accounting` definition `rxC₀ x = ((G.neighborFinset x \ H.neighborFinset x) ∩ C₀).card`), without which `m_u = ∅ → rxC₀ u = 0` inside Rule `P3` (`L395`) cannot be proved; (b) `hpq : p ≠ q`, `hpr : p ≠ r`, `hqr : q ≠ r`; (c) `hdisj_UC : Disjoint U C₀` and `hI₀ : I₀ = (Finset.univ \ U) \ C₀`; and (d) `hU_card : U.card = 4`. Also note `L395` writes `2 + c_q + (|N_u^0| - 1) ≤ G.degree q ≤ 7`; keep the Lean proof subtraction-free (`2 + c_q + |N_u^0| ≤ G.degree q + 1 ≤ 8`).
  2. `PLAN_1D.md:340, 349` assumes Tool (2) disjointness (`A(r₁) ∩ A(r₂) = ∅` for `|A(r₁)| ≥ 3, |A(r₂)| ≥ 2`) is exported by `LD8.CaseU_Le2_Tools`, whereas `hA_disj` (`LD8/CaseU_Le2_Tools.lean:35`) is a local `have` inside `c6free_bipartite_NR_bound`.
- **Concrete Fix:** Add the four missing fields to `U4P3Ctx` (and use the subtraction-free `2 + c_q + |N_u^0| ≤ 8` inequality in `u4_p3_rule_P3`), and export `c6free_nr_disjoint_of_ge3_ge2` in `LD7/ExtR3_Tools.lean` (`MAJOR-1`) for reuse by both `CaseU1_D7` and `CaseU2_K4K4`.

### MINOR Findings

#### `MINOR-1`: Minor Parenthetical Circularity in `PROOF_1D_D7.md:106` (Lemma D2 Subcase 1)
- **Location:** [PROOF_1D_D7.md line 106](file:///workspace/research/STRC6/ld7/PROOF_1D_D7.md#L106).
- **Problem:** Writes "(hence $f(a) \le 3$ since $2f(a) \le f(a) + f(b) \le 7$)", citing $f(a) + f(b) \le 7$ before $f(a) \le 3$ is derived.
- **Concrete Fix:** Derive $f(a) \le 3$ directly from $4 f(a) \le f(a) + f(b) + f(x_3) + f(x_4) \le 15$ (one `omega` step in `LD7/CaseU5_N43_D7.lean`). Zero impact on mathematical soundness.

#### `MINOR-2`: Asymmetric Pair Order in `PROOF_1D_D7.md:134` (`(2K2₇)` Witness)
- **Location:** [PROOF_1D_D7.md lines 97, 134](file:///workspace/research/STRC6/ld7/PROOF_1D_D7.md#L134).
- **Problem:** When $r_i a \notin E(G)$, `L134` lists the `(2K2₇)` witness as `(c, r_i, b, a)` (`max ≤ 5`, `max ≤ 4`), swapped relative to `L97` / `HasU52K2_d7`'s ordered signature (`max ≤ 4`, `max ≤ 5`).
- **Concrete Fix:** Instantiate `HasU52K2_d7` with `(r_i, c, a, b)` in `LD7/CaseU5_N2_Ord2_D7.lean`. Valid by Lemma D1 symmetry; zero impact on soundness.

#### `MINOR-3`: Pass `hTB` Directly in `LD7/Main.lean` (`PLAN_1D.md:56–65`)
- **Location:** [PLAN_1D.md lines 56–65](file:///workspace/research/STRC6/ld7/PLAN_1D.md#L56-L65).
- **Problem:** `c6free_strongClique_le_d7_cl` passes `(by omega)` to `case_U_eq_{2,3,4,5}_d7` while `H` is a `let`-binding (`let H := edgeInducedGraph G C hS.1`), risking `omega` failing to see through `let H` (cf. `LD3/Main.lean:45`) and adding glue before `LD8.case_U_eq_{3,4}_d8`.
- **Concrete Fix:** Give `case_U_eq_{2,3,4,5}_d7` the exact parameter `hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5` (matching verified `LD8/Main.lean:31–37` verbatim) and pass `hTB` directly in `LD7/Main.lean`.

#### `MINOR-4`: Tighten `replay.sh` Pre-Flight `.olean` Check (`PLAN_1D.md:484`)
- **Location:** [PLAN_1D.md line 484](file:///workspace/research/STRC6/ld7/PLAN_1D.md#L484).
- **Problem:** Checking only directory existence (`test -d /tmp/ld8/LD8`) does not detect an empty/partial upstream `.olean` folder.
- **Concrete Fix:** Check concrete sentinel files (`test -f /tmp/cckp43/CCKP43/Claim46_Main.olean`, `/tmp/ld3/LD3/TutteBerge.olean`, `/tmp/ld10/LD10/CaseU4_K3.olean`, `/tmp/ld8/LD8/Main.olean`) in `STRC6/ld7/replay.sh`.

---

Verdict: READY-AFTER-FIXES
