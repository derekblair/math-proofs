Write-up for Lean 4 formalization; NOT Lean-verified yet; no claim beyond cited verified inputs.

# Complete Proof of Target Theorem 1B: Strong Clique Number of $C_6$-Free Graphs for $\Delta \ge 10$

- **Date:** 2026-11-29 (PST)
- **Target Result (Theorem 1B, Tier 1 Pushdown):** Every finite simple $C_6$-free graph $G = (V, E)$ with maximum degree $\Delta(G) \le \Delta$ and $\Delta \ge 10$ satisfies
  $$\omega'_2(G) \le 5\Delta - 10 = (2k - 1)(\Delta - k + 1)\Big|_{k=3}.$$
- **Verified Baseline Built Upon (Read-Only):**
  - Human proof [ld3/PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md) (Theorem 1A: $\Delta \ge 11$) and its machine-verified Lean 4 formalization `LD3` (PR #204, [ld3/BUILD_REPORT.md](file:///workspace/research/STRC6/ld3/BUILD_REPORT.md), [ld3/VERIFY.md](file:///workspace/research/STRC6/ld3/VERIFY.md); all 10 modules verified with axioms strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$);
  - Upstream verified Corrected CCKP Lemma 4.3 (`CCKP43`, PR #188) and Mathlib `SimpleGraph.tutte` (pinned commit `0df444a3`, Lean `v4.33.1`).
- **Tier 1 Pushdown Design & Independent Audit Applied:**
  - [d6/PUSHDOWN_DESIGN.md](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md) (§D.1–§D.2 Tier 1: Lemmas `P10-A` and `P10-B`);
  - [d6/PDREV.md](file:///workspace/research/STRC6/d6/PDREV.md) (independent adversarial review, `Verdict: TIER1-OK-WITH-FIXES`, §2 & §4 statement list B1–B11 + Theorem 1B; **all** review fixes applied below: explicit hypothesis $E(H - U) = E(H[C_0])$ exposed from the $\sum t_C = 1$ dichotomy, ambient complement $I_0 := V \setminus (U \cup C_0)$ per Finding F7, exact non-double-counted edge bound on $E(H[W])$ in `P10-B`, and isolated module `LD10/CaseU4_K3.lean` in the companion Lean plan).
- **Companion Lean 4 Plan:** [PLAN_1B.md](file:///workspace/research/STRC6/ld10/PLAN_1B.md) (new package `LD10` importing unchanged verified `LD3` modules; zero edits to `STRC6/ld3/`).
- **Granularity & Integer Discipline:** Every new and strengthened lemma (`B1`–`B11`) is proved in full, subtraction-free in $\mathbb{N}$ (avoiding Lean truncated-subtraction hazards), with all non-$H$ $G$-edges ($E(G[U]) \setminus E(H[U])$, $E_G(U, C_0) \setminus E_H(U, C_0)$, $E_G(U, I_0) \setminus E_H(U, I_0)$, $E(G[I_0])$, $E_G(C_0, I_0)$) and every 6-cycle vertex-distinctness check written explicitly.

---

## 1. Exact Definitions, Statement of Theorem 1B, and Sharpness at $\Delta \ge 10$

### 1.1 Graph-Theoretic Definitions (Reused Verbatim from `PROOF_1A.md` §1.1)

All notation and definitions are reused verbatim from [ld3/PROOF_1A.md §1.1](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L22-L52):
- $G = (V, E)$ is a finite simple undirected graph, $N_G(v) := \{u \in V : uv \in E(G)\}$, $\deg_G(v) := |N_G(v)|$, and $\Delta(G) := \max(\{0\} \cup \{\deg_G(v) : v \in V\})$.
- $G$ is **$C_6$-free** (subgraph sense, chords allowed) if there is no simple cycle of length $6$ in $G$ (`¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6`).
- $S \subseteq E(G)$ is a **strong clique** of $G$ if every $e_1, e_2 \in S$ satisfy $\operatorname{StrongAdj}_G(e_1, e_2)$ ($\exists a \in e_1, \exists b \in e_2,\; a = b \lor ab \in E(G)$, equivalently $\operatorname{dist}_{L(G)}(e_1, e_2) \le 2$ by verified `CCKP43.strongAdj_iff_lineGraph_edist_le_two`).
- **Ambient spanning subgraph (Finding F7):** $H := (V, S)$ is the spanning subgraph of $G$ on the **same vertex set** $V$ with $uv \in E(H) \iff \{u, v\} \in S$. Thus $H \le G$, $E(H) = S$, $\deg_H(v) \le \deg_G(v) \le \Delta(G)$ for all $v \in V$, and vertices outside $\bigcup S$ are isolated vertices of $H$ (components of order $1$ with $t_C = 0$). No assumption is made that $H$ is an induced subgraph of $G$.
- $\mu(H)$ is the matching number of $H$; for $U \subseteq V$, $H - U := H[V \setminus U]$ (`LD3.delGraph H U`), $\mathrm{comp}(H - U)$ is its set of connected components, $t_C := \lfloor |V(C)| / 2 \rfloor$, and $o(H - U)$ is the number of odd components of $H - U$.
- $\overline{G[U]}$ is the simple complement graph of $G[U]$ on $U$, with degree $\bar{d}_x := |\{y \in U : y \neq x \land xy \notin E(G)\}|$.

### 1.2 Exact Statement of Target Theorem 1B

> **Theorem 1B ($C_6$-Free Strong Clique Bound for $\Delta \ge 10$).**  
> Let $\Delta \ge 10$ be an integer, let $G = (V, E)$ be a finite simple $C_6$-free graph with maximum degree $\Delta(G) \le \Delta$, and let $S \subseteq E(G)$ be any strong clique of $G$. Then
> $$|S| \le 5\Delta - 10.$$
> In particular, for every finite simple $C_6$-free graph $G$ with $\Delta(G) \ge 10$, $\omega'_2(G) \le 5\Delta(G) - 10$.

**Hypotheses NOT assumed:** Connectivity of $G$ or $H$, exact equality $\Delta(G) = \Delta$, maximality of $S$, vertex-inducedness of $H$ in $G$, or $V \neq \emptyset$. (When $V = \emptyset$, $S = \emptyset$ and $|S| = 0 \le 5\Delta - 10$ holds trivially since $\Delta \ge 10 \implies 5\Delta - 10 \ge 40$. Furthermore, since $\Delta \ge 10$, $5\Delta - 10 = 5(\Delta - 2)$ has zero $\mathbb{N}$-truncation.)

### 1.3 Sharpness Witness for Every $\Delta \ge 10$ (Including $\Delta = 10$)

The **hairy $K_5$** family $H_{3, \Delta}$ defined in [ld3/PROOF_1A.md §1.3](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L63-L73) is valid verbatim for every integer $\Delta \ge 5$, hence for **every $\Delta \ge 10$**:
- $|V(H_{3, \Delta})| = 5(\Delta - 3)$: a $5$-vertex core clique $A = \{a_0, \dots, a_4\}$ with $p := \Delta - 4 \ge 6$ pendant leaves attached to each $a_i$.
- $\Delta(H_{3, \Delta}) = \Delta$ (each $a_i$ has degree $4 + (\Delta - 4) = \Delta$; each leaf has degree $1$).
- $H_{3, \Delta}$ is $C_6$-free (every vertex on any simple cycle has degree $\ge 2$, forcing $V(C) \subseteq A$ and $|V(C)| \le 5 < 6$).
- $S := E(H_{3, \Delta})$ is a strong clique of size $\binom{5}{2} + 5(\Delta - 4) = 5\Delta - 10$, matching Theorem 1B with equality.
- **Concrete boundary instance $\Delta = 10$:** $H_{3, 10}$ has $|V| = 5(10 - 3) = 35$ vertices ($5$ core vertices + $30$ pendant leaves, $6$ per core vertex), exact maximum degree $\Delta(H_{3, 10}) = 10$, is $C_6$-free, and has strong clique $E(H_{3, 10})$ of size $10 + 30 = 40 = 5(10) - 10$.

*(Contextual threshold note: as verified in `ld3/CRITIQUE.md §2.1`, the bound $5\Delta - 10$ fails at $\Delta = 4$ via the $8$-vertex $C_6$-free graph $G_3$ / $F_{3,2,4}$ with $\Delta = 4$ and $\omega'_2 = 11 > 10$, and holds sharply for $\Delta = 5$ as certified separately; Theorem 1B lowers the large-$\Delta$ analytical threshold from $\Delta \ge 11$ to $\Delta \ge 10$.)*

---

## 2. Reused Verbatim Results from `PROOF_1A.md` (Already Lean-Verified in `LD3`)

Every section and lemma of [ld3/PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md) outside the two $\Delta \ge 11$ barriers (Lemma 6.1(3) at $|U| = 4$ and Theorem 7.5 at $|U| = 5$) already holds **verbatim** for $\Delta \ge 10$ and is already Lean-verified in the unchanged `LD3` package (`STRC6/ld3/src/LD3/*.lean`):

| `PROOF_1A.md` Citation | Verified `LD3` Declaration | Mathematical Content | Sharpest Valid $\Delta$ | Status at $\Delta \ge 10$ |
|---|---|---|---|---|
| [§2 Lemma 2.1](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L79-L82) | `LD3.matchingNumber_le_five` (`Defs.lean:146`) | $\mu(H) \le 5$ (via `CCKP43.cckp_lemma43_card_le` at $k = 3$) | All $\Delta \ge 1$ | **Reused verbatim** |
| [§3 Prop. 3.1 – Cor. 3.4](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L96-L162) | `LD3.tutte_berge_exists` (`TutteBerge.lean:265`) | $\exists U \subseteq V,\; |U| + \sum_{C \in \mathrm{comp}(H-U)} t_C = \mu(H) \le 5$ (via Mathlib `SimpleGraph.tutte` + $(q-2)$-apex reduction) | All $\Delta \ge 1$ | **Reused verbatim** |
| [§4 Lemma 4.1](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L172-L174) | `LD3.K33_contains_C6` (`CommonC6.lean:17`) | Disjoint $X, Y$ with $|X|, |Y| \ge 3$ and complete $G$-edges $\implies \neg \mathrm{IsC6Free}\; G$ | All $\Delta \ge 1$ | **Reused verbatim** |
| [§4 Lemma 4.2](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L178-L188) | `LD3.P3_weak_C6` (`CommonC6.lean:46`) | Weak $P_3$ closure ($|S_a \cap S_b \cap S_c| \ge 1$, $|S_c \cap S_b| \ge 2$, $|S_c \cap S_a| \ge 3$) $\implies \neg \mathrm{IsC6Free}\; G$ | All $\Delta \ge 1$ | **Reused verbatim** |
| [§4 Lemma 4.3](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L192-L214) | `LD3.step5_bipartite_C6_common_nbrs` (`CommonC6.lean:124`) | Step 5 on ANY $I_0$ disjoint from $U$: $uv \notin E(G) \implies \min(|N_u^0|, |N_v^0|) \le |S_u^0 \cap S_v^0| + 1$ | All $\Delta \ge 1$ | **Reused verbatim** |
| [§4 Prop. 4.4](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L218-L221) | `LD3.card_inter_tri_bound` (`CommonC6.lean:248`) | $|S_c \cap S_a| + |S_c \cap S_b| \le |S_c| + |S_a \cap S_b \cap S_c|$ | All $\Delta \ge 1$ | **Reused verbatim** |
| [§5 Lemmas 5.1–5.4, Thm. 5.5](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L231-L305) | `LD3.case_U_le_3` (`KST.lean:242`, **takes `hΔ : 10 ≤ Δ`**) | KST tangent-line bounds $h = (0, 3, 10, 17, 26, 36)$ + superadditivity $\implies |U| \le 3 \implies |S| \le 5\Delta - 10$ | **$\Delta \ge 10$** ($46 \le 50$, $36 \le 40$, $27 \le 30$, $20 \le 20$) | **Reused verbatim** |
| [§6.1 Subcase 4.0](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L315-L319) | `LD3.delGraph_edges_zero_of_compHalfSum_zero` (`TutteBergeEasy.lean:279`) | $|U| = 4, \sum t_C = 0 \implies |E(H - U)| = 0 \implies |S| \le 4\Delta \le 5\Delta - 10$ | **$\Delta \ge 10$** ($40 \le 40$) | **Reused verbatim** |
| [§6.2 Lemma 6.1(1)–(2)](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L327-L352) | `LD3.k3_u4_accounting` (`CaseU4.lean:124`) | Exact $r_x^{C_0}$-safe $|U| = 4$ identities: $|S_x^0| + d_x + c_x \le \Delta$, $|N_x^0| + d_x + c_x + e_x = \Delta + r_x^{C_0}$, $|S| + |E(G[U])| + m_{\mathrm{ex}} + e = 4\Delta + |E(H[C_0])|$ | All $\Delta \ge 1$ | **Reused verbatim** |
| [§6.2 Lemma 6.2](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L357-L365) | `LD3.u4_triple_inter_bound` (`CaseU4.lean:271`) | Triple-intersection bound on $I_0$: $\Delta + d_{u_3} + c_{u_3} \le |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| + \max(g(u_3), g(u_1)) + \max(g(u_3), g(u_2)) + 2$ | All $\Delta \ge 1$ | **Reused verbatim** |
| [§7.1 Lemma 7.1](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L392-L411) | `LD3.step4_u5_accounting` (`CaseU5_Accounting.lean:57`) | Exact $|U| = 5$ vertex-cover accounting: $|S_x| + d_x \le \Delta$, $|N_x| + d_x + e_x = \Delta$, $|S| + 10 + m_{\mathrm{ex}} + e = 5\Delta + m_G$, $2m_G = \sum_{x \in U} \bar{d}_x$ | All $\Delta \ge 2$ | **Reused verbatim** |
| [§7.2 Lemma 7.2](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L415-L426) | `LD3.case_U5_compl_maxdeg_le_one` (`CaseU5_Accounting.lean:208`, **takes `hΔ : 6 ≤ Δ`**) | Case 7A ($\Delta(\overline{G[U]}) \le 1$): explicit $4$-edge Hamiltonian path + $z \in S_u \cap S_v$ gives $C_6$ | **$\Delta \ge 6$** | **Reused verbatim** |
| [§7.3 Lemma 7.3](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L432-L445) | `LD3.u5_p3weak_trigger` (`CaseU5_Accounting.lean:415`, **takes `hΔ : 7 ≤ Δ`**) | $M_a + M_b + 3 \le \Delta + d_c$ with $d_c \le 2, f(a) \le f(b), \Delta \ge 7 \implies C_6$ via `P3_weak_C6` | **$\Delta \ge 7$** | **Reused verbatim** |

Thus, exactly **two** barriers separate Theorem 1A ($\Delta \ge 11$) from Theorem 1B ($\Delta \ge 10$):
1. **Case $|U| = 4$, $\sum t_C = 1$:** At $\Delta = 10$, the budget $|E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(H[C_0])|) \le 12 - \Delta = 2$ allows $|E(G[U])| + e = 2$ only when $|E(H[C_0])| = 3$ (i.e., $H[C_0] \cong K_3$). Section 3 below eliminates $H[C_0] \cong K_3$ unconditionally for all $\Delta \ge 7$ (**Lemma P10-B**, Lemmas B1–B6 and Theorem B7), dropping the residual $|E(H[C_0])| \le 2$ budget back to $\le 11 - \Delta \le 1$ so Subcases 4.1A ($\Delta \ge 8$) and 4.1B ($\Delta \ge 10$) close verbatim (**Theorem B8**).
2. **Case $|U| = 5$, $\sum t_C = 0$:** `PROOF_1A` Theorem 7.5 proved $M_a + M_b \le d_c + 8$ (needing $\Delta \ge 11$ in Lemma 7.3), losing $+1$ strictly in one sub-branch (`|B| ≥ 2`, $\bar{d}_c = 2$, $f(a) < f(c) \le f(b)$). Section 4 below retains $+|E_{\mathrm{in}}|$ in Lemma 7.4 (**Lemma P10-A**, Lemmas B9–B10), tightening the bound to $M_a + M_b \le d_c + 7$ across all branches and closing $|U| = 5$ for all $\Delta \ge 10$ (**Theorem B11**).

---

## 3. Case $|U| = 4$: Complete Proof of Lemma P10-B ($K_3$-Killer for $\Delta \ge 7$) and Resolution for $\Delta \ge 10$

Throughout this section, let $G = (V, E)$ be a finite simple $C_6$-free graph with $\deg_G(v) \le \Delta$ for all $v \in V$, let $S \subseteq E(G)$ be a strong clique of $G$, and let $H := (V, S)$ be its ambient spanning subgraph on $V$ ($H \le G$, $E(H) = S$). Arbitrary non-$H$ edges of $G$ are permitted everywhere on $V$.

### 3.1 Structural Dichotomy at $\sum t_C = 1$ (Explicit $E(H - U) = E(H[C_0])$)

**Lemma B1 (`exists_unique_comp_k3_or_le_two`, Structural Dichotomy at $\sum t_C = 1$).**  
*Let $H = (V, E(H))$ be a finite simple graph and let $U \subseteq V$ satisfy $\sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)| / 2 \rfloor = 1$. Then there exists a subset $C_0 \subseteq V$ such that:*
1. *$U \cap C_0 = \emptyset$, $|C_0| \le 3$, $|E(H[C_0])| \le 3$, and $|E(H - U)| = |E(H[C_0])|$;*
2. ***(Explicit $E(H - U) = E(H[C_0])$)*** *for all $x, y \in V$, if $x \notin U$, $y \notin U$, and $xy \in E(H)$, then $x \in C_0$ and $y \in C_0$ (equivalently, setting the ambient complement $I_0 := V \setminus (U \cup C_0)$, no edge of $H$ has both endpoints in $I_0$ and no edge of $H$ crosses between $C_0$ and $I_0$);*
3. *either $|E(H[C_0])| \le 2$, OR there exist pairwise distinct vertices $p, q, r \in V$ such that $C_0 = \{p, q, r\}$ and $pq, qr, rp \in E(H)$ (i.e., $H[C_0] \cong K_3$).*

*Proof.*
1. By verified `LD3.exists_unique_comp_of_compHalfSum_one` ([ld3/PROOF_1A.md §6.2](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L323), `LD3/CaseU4.lean:33–120`), $\sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)| / 2 \rfloor = 1$ yields a subset $C_0 \subseteq V$ (the vertex set of the unique component with $t_C = 1$) satisfying $U \cap C_0 = \emptyset$, $|C_0| \le 3$, $|E(H[C_0])| \le 3$, and $|E(H - U)| = |E(H[C_0])|$.
2. Because $U \cap C_0 = \emptyset$, every vertex $v \in C_0$ lies in $V \setminus U$, giving an injection $\iota : C_0 \hookrightarrow V \setminus U$ and hence an induced injection $\mathrm{Sym2.map}\;\iota : E(H[C_0]) \hookrightarrow E(H - U)$. Thus the image $E_{C_0}^{\mathrm{img}} := (\mathrm{Sym2.map}\;\iota)(E(H[C_0]))$ is a subset of $E(H - U)$ with $|E_{C_0}^{\mathrm{img}}| = |E(H[C_0])| = |E(H - U)|$. By finite set cardinality equality (`Finset.eq_of_subset_of_card_le`), $E_{C_0}^{\mathrm{img}} = E(H - U)$. Now let $x, y \in V$ satisfy $x \notin U$, $y \notin U$, and $xy \in E(H)$. Then $\{x, y\} \in E(H - U) = E_{C_0}^{\mathrm{img}}$, so there exist $a, b \in C_0$ with $\{a, b\} = \{x, y\}$, forcing $x \in C_0$ and $y \in C_0$.
3. Since $|E(H[C_0])| \le 3$, either $|E(H[C_0])| \le 2$ or $|E(H[C_0])| = 3$. Assume $|E(H[C_0])| = 3$. By the simple-graph bound $|E(H[C_0])| \le \binom{|C_0|}{2}$, if $|C_0| \le 2$ then $|E(H[C_0])| \le \binom{2}{2} = 1 < 3$, contradiction; combined with $|C_0| \le 3$, this forces $|C_0| = 3$. Hence there exist pairwise distinct $p, q, r \in V$ with $C_0 = \{p, q, r\}$. Because $H$ is loopless, every edge of $H[C_0]$ connects two distinct vertices of $\{p, q, r\}$ and therefore lies in the $3$-element set $T_3 := \{\{p, q\}, \{q, r\}, \{r, p\}\}$ (identifying unordered pairs on $C_0$). Since $E(H[C_0]) \subseteq T_3$ and $|T_3| \le 3 = |E(H[C_0])|$, finite subset-cardinality equality gives $E(H[C_0]) = T_3$, so $pq, qr, rp \in E(H)$. $\square$

---

### 3.2 Claims A–D for $H[C_0] \cong K_3$ (Lemmas B2–B6)

For Lemmas B2–B6 and Theorem B7, fix the following **$K_3$-hypothesis**:
- $G = (V, E)$ is finite simple $C_6$-free, $S \subseteq E(G)$ is a strong clique of $G$, and $H := (V, S)$ is its ambient spanning subgraph ($H \le G$, $E(H) = S$);
- $U, C_0 \subseteq V$ are disjoint ($U \cap C_0 = \emptyset$);
- $p, q, r \in V$ are pairwise distinct ($p \neq q$, $p \neq r$, $q \neq r$) with $C_0 = \{p, q, r\}$ and $pq, qr, rp \in E(H)$ (so $\{p, q\}, \{q, r\}, \{r, p\} \in S$, and every pair of distinct vertices in $C_0$ is adjacent in both $H$ and $G$);
- Define the **ambient complement** on $V$ (Finding F7):
  $$I_0 := V \setminus (U \cup C_0).$$
  Then $U, C_0, I_0$ are pairwise disjoint and $U \cup C_0 \cup I_0 = V$.
- For every $x \in U$, define
  $$N_x^0 := N_H(x) \cap I_0, \qquad S_x^0 := N_G(x) \cap I_0, \qquad C_x := N_G(x) \cap C_0,$$
  noting $N_x^0 \subseteq S_x^0$ (since $H \le G$), and define the high-$I_0$-degree set
  $$U_{\ge 2} := \{u \in U : |N_u^0| \ge 2\}.$$

*(Helper fact `k3_adj_of_ne`: for any $x, y \in C_0 = \{p, q, r\}$ with $x \neq y$, we have $xy \in E(H) \subseteq E(G)$. Helper fact `exists_third_in_k3`: for any distinct $p', q' \in C_0$, $|(C_0 \setminus \{p'\}) \setminus \{q'\}| = 3 - 2 = 1$, so there exists $r' \in C_0$ with $r' \neq p'$ and $r' \neq q'$. Helper fact `exists_distinct_mem_of_card_union_ge_two`: if finite sets $A, B$ are both nonempty and $|A \cup B| \ge 2$, then there exist $a \in A$ and $b \in B$ with $a \neq b$ — proof: if $|B| \ge 2$, pick any $a \in A$ and $b \in B \setminus \{a\}$; if $|B| = 1$, write $B = \{b\}$, then $|A \cup \{b\}| \ge 2$ forces $A \setminus \{b\} \neq \emptyset$, so pick $a \in A \setminus \{b\}$.)*

---

**Lemma B2 (`u4_k3_claimA_nonempty_C0_nbr`, P10-B Claim A).**  
*Under the $K_3$-hypothesis, for every $u \in U_{\ge 2}$, we have $C_u \neq \emptyset$ (equivalently $1 \le |N_G(u) \cap C_0|$).*

*Proof.* Assume for contradiction that $C_u = \emptyset$, so $up, uq, ur \notin E(G)$.

1. **Every $w \in N_u^0$ satisfies $|N_G(w) \cap C_0| \ge 2$:** Let $w \in N_u^0$, so $w \in I_0$ and $\{u, w\} \in E(H) = S$. For any two distinct vertices $a, b \in C_0$, the edge $\{a, b\}$ lies in $E(H) = S$. Because $u \in U$, $w \in I_0$, $a, b \in C_0$, and $U, C_0, I_0$ are pairwise disjoint, $\{u, w\} \cap \{a, b\} = \emptyset$. By $\operatorname{StrongAdj}_G(\{u, w\}, \{a, b\})$, at least one of $ua, ub, wa, wb$ belongs to $E(G)$. Since $C_u = \emptyset$, we have $ua \notin E(G)$ and $ub \notin E(G)$, forcing $wa \in E(G)$ or $wb \in E(G)$.
   Now suppose for contradiction that $|N_G(w) \cap C_0| \le 1$. Then $|C_0 \setminus (N_G(w) \cap C_0)| = 3 - |N_G(w) \cap C_0| \ge 2$, so there exist distinct $a, b \in C_0 \setminus (N_G(w) \cap C_0)$. Neither $wa$ nor $wb$ belongs to $E(G)$, contradicting the preceding sentence! Hence $|N_G(w) \cap C_0| \ge 2$ for every $w \in N_u^0$.

2. **Construction of $C_6$:** Since $u \in U_{\ge 2}$, we have $|N_u^0| \ge 2$, so pick distinct $w_1, w_2 \in N_u^0 \subseteq I_0$.
   - Since $|N_G(w_1) \cap C_0| \ge 2 \ge 1$, pick $p' \in N_G(w_1) \cap C_0$.
   - Since $|(N_G(w_2) \cap C_0) \setminus \{p'\}| \ge 2 - 1 = 1$, pick $q' \in (N_G(w_2) \cap C_0) \setminus \{p'\}$. Then $p', q' \in C_0$ with $p' \neq q'$.
   - By `exists_third_in_k3`, pick $r' \in C_0$ with $r' \neq p'$ and $r' \neq q'$.
   - **Vertex distinctness:** $u \in U$; $w_1, w_2 \in I_0$ with $w_1 \neq w_2$; $p', r', q' \in C_0$ pairwise distinct; since $U, I_0, C_0$ are pairwise disjoint, the six vertices $(u, w_1, p', r', q', w_2)$ are pairwise distinct.
   - **Edges in $G$:** $u w_1 \in E(H) \subseteq E(G)$, $w_1 p' \in E(G)$, $p' r' \in E(G)$ (`k3_adj_of_ne`), $r' q' \in E(G)$ (`k3_adj_of_ne`), $q' w_2 \in E(G)$, and $w_2 u \in E(H) \subseteq E(G)$.
   Thus $(u, w_1, p', r', q', w_2, u)$ is a simple $C_6$ in $G$, contradicting $C_6$-freeness of $G$. Hence $C_u \neq \emptyset$. $\square$

---

**Lemma B3 (`u4_k3_claimB_unique_C0_nbr`, P10-B Claim B).**  
*Under the $K_3$-hypothesis, suppose $u \in U_{\ge 2}$ satisfies $C_u = \{p\}$ (for $C_0 = \{p, q, r\}$ with $p, q, r$ pairwise distinct). Then there exists $q_u \in \{q, r\}$ such that for every $w \in N_u^0$,*
$$w q_u \in E(G) \qquad \text{and} \qquad N_G(w) \cap \{q, r\} = \{q_u\}.$$

*(By symmetry of $C_0 = \{p, q, r\}$, the lemma applies verbatim whenever $C_u = \{p'\}$ for any $p' \in C_0$, taking $\{q', r'\} = C_0 \setminus \{p'\}$.)*

*Proof.*
1. **Every $w \in N_u^0$ is $G$-adjacent to $q$ or $r$:** Let $w \in N_u^0$, so $w \in I_0$ and $\{u, w\} \in E(H) = S$. Since $u \in U$, $w \in I_0$, $q, r \in C_0$, and $U, C_0, I_0$ are pairwise disjoint, $\{u, w\} \cap \{q, r\} = \emptyset$. By $\operatorname{StrongAdj}_G(\{u, w\}, \{q, r\})$, at least one of $uq, ur, wq, wr$ belongs to $E(G)$. Since $C_u = \{p\}$ and $p \neq q, p \neq r$, we have $uq \notin E(G)$ and $ur \notin E(G)$. Hence $wq \in E(G) \lor wr \in E(G)$.

2. **No distinct $w_1, w_2 \in N_u^0$ satisfy $w_1 q \in E(G)$ and $w_2 r \in E(G)$:** Suppose for contradiction that $w_1, w_2 \in N_u^0$ are distinct with $w_1 q \in E(G)$ and $w_2 r \in E(G)$.
   - **Vertex distinctness:** $u \in U$; $w_1, w_2 \in I_0$ with $w_1 \neq w_2$; $q, p, r \in C_0$ pairwise distinct; since $U, I_0, C_0$ are pairwise disjoint, $(u, w_1, q, p, r, w_2)$ are pairwise distinct.
   - **Edges in $G$:** $u w_1 \in E(H) \subseteq E(G)$, $w_1 q \in E(G)$, $qp \in E(H) \subseteq E(G)$, $pr \in E(H) \subseteq E(G)$, $r w_2 \in E(G)$, and $w_2 u \in E(H) \subseteq E(G)$.
   Thus $(u, w_1, q, p, r, w_2, u)$ is a simple $C_6$ in $G$, contradicting $C_6$-freeness.

3. **Uniform choice of $q_u \in \{q, r\}$:** Since $|N_u^0| \ge 2$, pick distinct $w_0, w_1 \in N_u^0$. By step (1) on $w_0$, either $w_0 q \in E(G)$ or $w_0 r \in E(G)$.
   - *Subcase $w_0 q \in E(G)$:* Set $q_u := q$. For every $w \in N_u^0 \setminus \{w_0\}$, step (2) applied to $(w_0, w)$ yields $wr \notin E(G)$, and then step (1) forces $wq \in E(G)$. In particular, $w_1 \in N_u^0 \setminus \{w_0\}$ satisfies $w_1 q \in E(G)$; applying step (2) to $(w_1, w_0)$ then yields $w_0 r \notin E(G)$. Therefore **every** $w \in N_u^0$ satisfies $wq \in E(G)$ and $wr \notin E(G)$, i.e., $N_G(w) \cap \{q, r\} = \{q\}$.
   - *Subcase $w_0 r \in E(G)$:* Symmetrically (swapping the roles of $q$ and $r$), set $q_u := r$; every $w \in N_u^0$ satisfies $wr \in E(G)$ and $wq \notin E(G)$, i.e., $N_G(w) \cap \{q, r\} = \{r\}$. $\square$

---

**Lemma B4 (`u4_k3_claimC_Uge2_clique`, P10-B Claim C).**  
*Under the $K_3$-hypothesis, $U_{\ge 2}$ is a clique in $G[U]$: for all distinct $u, v \in U_{\ge 2}$, $uv \in E(G)$.*

*Proof.* Assume for contradiction that $u, v \in U_{\ge 2}$ are distinct and $uv \notin E(G)$.

1. **Common $G$-neighbor in $I_0$:** Because $U \cap I_0 = \emptyset$, $u, v \in U$ are distinct, and $uv \notin E(G)$, verified Lemma 4.3(3) (`LD3.step5_bipartite_C6_common_nbrs`) gives
   $$\min(|N_u^0|, |N_v^0|) \le |S_u^0 \cap S_v^0| + 1.$$
   Since $u, v \in U_{\ge 2}$, we have $|N_u^0| \ge 2$ and $|N_v^0| \ge 2$, whence $2 \le |S_u^0 \cap S_v^0| + 1$, i.e., $1 \le |S_u^0 \cap S_v^0|$. Pick any $x \in S_u^0 \cap S_v^0$ (so $x \in I_0$, $ux \in E(G)$, and $vx \in E(G)$; note $x$ need not belong to $N_u^0$ or $N_v^0$ and may even be isolated in $H$).

2. **Case split on $|C_u \cup C_v|$:** By Lemma B2 (Claim A), both $C_u$ and $C_v$ are nonempty, so $|C_u \cup C_v| \ge 1$.
   - *Subcase $|C_u \cup C_v| \ge 2$:* By `exists_distinct_mem_of_card_union_ge_two`, pick $p' \in C_u$ and $q' \in C_v$ with $p' \neq q'$, and by `exists_third_in_k3`, pick $r' \in C_0 \setminus \{p', q'\}$.
     - **Vertex distinctness:** $u, v \in U$ distinct; $p', r', q' \in C_0$ pairwise distinct; $x \in I_0$; $U, C_0, I_0$ pairwise disjoint $\implies (u, p', r', q', v, x)$ are pairwise distinct.
     - **Edges in $G$:** $u p' \in E(G)$ ($p' \in C_u$), $p' r' \in E(G)$, $r' q' \in E(G)$, $q' v \in E(G)$ ($q' \in C_v$), $v x \in E(G)$ ($x \in S_v^0$), $x u \in E(G)$ ($x \in S_u^0$).
     Thus $(u, p', r', q', v, x, u)$ is a simple $C_6$ in $G$, contradiction!
   - *Subcase $|C_u \cup C_v| = 1$:* Since $C_u, C_v \subseteq C_u \cup C_v$ are nonempty and $|C_u \cup C_v| = 1$, there exists $p' \in C_0$ such that $C_u = C_v = \{p'\}$. Write $C_0 \setminus \{p'\} = \{q', r'\}$ with $p', q', r'$ pairwise distinct. Applying Lemma B3 (Claim B) to $v \in U_{\ge 2}$ with $C_v = \{p'\}$ produces $q_v \in \{q', r'\}$ (so $q_v \in C_0$ and $q_v \neq p'$) such that $w q_v \in E(G)$ for all $w \in N_v^0$. Because $|N_v^0| \ge 2$, we have $|N_v^0 \setminus \{x\}| \ge 1$, so pick $y \in N_v^0 \setminus \{x\}$. Then $y \in I_0$, $y \neq x$, $vy \in E(H) \subseteq E(G)$, and $y q_v \in E(G)$.
     - **Vertex distinctness:** $u, v \in U$ distinct; $x, y \in I_0$ distinct; $q_v, p' \in C_0$ distinct; $U, I_0, C_0$ pairwise disjoint $\implies (u, x, v, y, q_v, p')$ are pairwise distinct.
     - **Edges in $G$:** $ux \in E(G)$ ($x \in S_u^0$), $xv \in E(G)$ ($x \in S_v^0$), $vy \in E(H) \subseteq E(G)$, $y q_v \in E(G)$ (Claim B on $v$), $q_v p' \in E(G)$ (`k3_adj_of_ne`), $p' u \in E(G)$ ($p' \in C_u$).
     Thus $(u, x, v, y, q_v, p', u)$ is a simple $C_6$ in $G$, contradiction!

In both subcases we contradict $C_6$-freeness; therefore $uv \in E(G)$. $\square$

---

**Lemma B5 (`u4_k3_claimD_pair_distinct_C0_nbrs`, P10-B Claim D1).**  
*Under the $K_3$-hypothesis, for all distinct $u_1, u_2 \in U_{\ge 2}$, there exist distinct vertices $p', q' \in C_0$ such that $p' \in C_{u_1}$ and $q' \in C_{u_2}$.*

*Proof.* By Lemma B2 (Claim A), both $C_{u_1}$ and $C_{u_2}$ are nonempty, so by `exists_distinct_mem_of_card_union_ge_two` it suffices to show $|C_{u_1} \cup C_{u_2}| \ge 2$. Assume for contradiction that $|C_{u_1} \cup C_{u_2}| \le 1$. Then there exists $p' \in C_0$ with $C_{u_1} = C_{u_2} = \{p'\}$. Write $C_0 \setminus \{p'\} = \{q', r'\}$ with $p', q', r'$ pairwise distinct.
- Apply Lemma B3 (Claim B) to $u_1$: there exists $q_1 \in \{q', r'\}$ with $x q_1 \in E(G)$ for all $x \in N_{u_1}^0$.
- Apply Lemma B3 (Claim B) to $u_2$: there exists $q_2 \in \{q', r'\}$ with $y q_2 \in E(G)$ for all $y \in N_{u_2}^0$.
- Since $|N_{u_1}^0| \ge 2 \ge 1$, pick $x \in N_{u_1}^0 \subseteq I_0$; since $|N_{u_2}^0| \ge 2$, $|N_{u_2}^0 \setminus \{x\}| \ge 1$, so pick $y \in N_{u_2}^0 \setminus \{x\} \subseteq I_0$. Then $x \neq y$, $u_1 x, u_2 y \in E(H) \subseteq E(G)$, $x q_1 \in E(G)$, and $y q_2 \in E(G)$.
- Split on $q_1 = q_2$ vs. $q_1 \neq q_2$:
  - *If $q_1 = q_2$:* Consider $(u_1, p', u_2, y, q_1, x)$.
    - **Vertex distinctness:** $u_1 \neq u_2 \in U$; $p' \neq q_1 \in C_0$; $y \neq x \in I_0$; $U, C_0, I_0$ pairwise disjoint $\implies$ all $6$ distinct.
    - **Edges in $G$:** $u_1 p' \in E(G)$ ($p' \in C_{u_1}$), $p' u_2 \in E(G)$ ($p' \in C_{u_2}$), $u_2 y \in E(H) \subseteq E(G)$, $y q_1 \in E(G)$ (since $q_1 = q_2$), $q_1 x \in E(G)$, $x u_1 \in E(H) \subseteq E(G)$.
    This forms a simple $C_6$ in $G$, contradiction!
  - *If $q_1 \neq q_2$:* By Lemma B4 (Claim C), $u_1 u_2 \in E(G)$; by `k3_adj_of_ne`, $q_1 q_2 \in E(G)$. Consider $(u_1, x, q_1, q_2, y, u_2)$.
    - **Vertex distinctness:** $u_1 \neq u_2 \in U$; $x \neq y \in I_0$; $q_1 \neq q_2 \in C_0$; $U, I_0, C_0$ pairwise disjoint $\implies$ all $6$ distinct.
    - **Edges in $G$:** $u_1 x \in E(H) \subseteq E(G)$, $x q_1 \in E(G)$, $q_1 q_2 \in E(G)$, $q_2 y \in E(G)$, $y u_2 \in E(H) \subseteq E(G)$, $u_2 u_1 \in E(G)$ (Claim C).
    This forms a simple $C_6$ in $G$, contradiction!

Hence $|C_{u_1} \cup C_{u_2}| \ge 2$, yielding distinct $p' \in C_{u_1}$ and $q' \in C_{u_2}$. $\square$

---

**Lemma B6 (`u4_k3_claimD_card_le_two_and_other_le_two`, P10-B Claims D2 & D3).**  
*Under the $K_3$-hypothesis:*
1. *(Claim D2)* $|U_{\ge 2}| \le 2$;
2. *(Claim D3)* *if $|U_{\ge 2}| = 2$, then for every $w \in U \setminus U_{\ge 2}$, $|N_G(w) \cap C_0| \le 2$ (and consequently $|N_H(w) \cap C_0| \le 2$).*

*Proof.*
1. **Proof of $|U_{\ge 2}| \le 2$:** Assume for contradiction that $|U_{\ge 2}| \ge 3$. Pick pairwise distinct $u_1, u_2, u_3 \in U_{\ge 2}$. By Lemma B5 (Claim D1) on $u_1, u_2$, pick distinct $p' \in C_{u_1}$ and $q' \in C_{u_2}$, and by `exists_third_in_k3`, pick $r' \in C_0 \setminus \{p', q'\}$. By Lemma B4 (Claim C), $u_2 u_3 \in E(G)$ and $u_3 u_1 \in E(G)$.
   - **Vertex distinctness:** $u_1, u_2, u_3 \in U$ pairwise distinct; $p', r', q' \in C_0$ pairwise distinct; $U \cap C_0 = \emptyset \implies (u_1, p', r', q', u_2, u_3)$ are pairwise distinct.
   - **Edges in $G$:** $u_1 p' \in E(G)$, $p' r' \in E(G)$, $r' q' \in E(G)$, $q' u_2 \in E(G)$, $u_2 u_3 \in E(G)$, $u_3 u_1 \in E(G)$.
   Thus $(u_1, p', r', q', u_2, u_3, u_1)$ is a simple $C_6$ in $G$, contradiction!
2. **Proof of Claim D3:** Assume $|U_{\ge 2}| = 2$, and let $w \in U \setminus U_{\ge 2}$. Write $U_{\ge 2} = \{u_1, u_2\}$ with $u_1 \neq u_2$; since $w \notin U_{\ge 2}$, the three vertices $u_1, u_2, w \in U$ are pairwise distinct. Assume for contradiction that $|N_G(w) \cap C_0| \ge 3$. Since $N_G(w) \cap C_0 \subseteq C_0$ and $|C_0| = 3$, finite subset-cardinality equality gives $N_G(w) \cap C_0 = C_0$, so $wz \in E(G)$ for every $z \in C_0$. By Lemma B5 (Claim D1) on $u_1, u_2$, pick distinct $p' \in C_{u_1}$ and $q' \in C_{u_2}$, and pick $r' \in C_0 \setminus \{p', q'\}$. By Lemma B4 (Claim C), $u_1 u_2 \in E(G)$.
   - **Vertex distinctness:** $u_1, u_2, w \in U$ pairwise distinct; $q', r', p' \in C_0$ pairwise distinct; $U \cap C_0 = \emptyset \implies (u_1, u_2, q', w, r', p')$ are pairwise distinct.
   - **Edges in $G$:** $u_1 u_2 \in E(G)$ (Claim C), $u_2 q' \in E(G)$ ($q' \in C_{u_2}$), $q' w \in E(G)$ ($q' \in C_0 = N_G(w) \cap C_0$), $w r' \in E(G)$ ($r' \in C_0 = N_G(w) \cap C_0$), $r' p' \in E(G)$ (`k3_adj_of_ne`), $p' u_1 \in E(G)$ ($p' \in C_{u_1}$).
   Thus $(u_1, u_2, q', w, r', p', u_1)$ is a simple $C_6$ in $G$, contradiction! Therefore $|N_G(w) \cap C_0| \le 2$, and since $H \le G$ implies $N_H(w) \cap C_0 \subseteq N_G(w) \cap C_0$, $|N_H(w) \cap C_0| \le 2$. $\square$

---

### 3.3 Exact Non-Double-Counted Edge Bound (Theorem B7 — Lemma P10-B, Valid for All $\Delta \ge 7$)

**Theorem B7 (`case_U_eq_4_k3_killer`, Lemma P10-B).**  
*Assume the $K_3$-hypothesis with $|U| = 4$, $\Delta \ge 7$, $\deg_G(v) \le \Delta$ for all $v \in V$, and the **explicit $E(H - U) = E(H[C_0])$ hypothesis**: for all $x, y \in V$, if $x \notin U$, $y \notin U$, and $xy \in E(H)$, then $x \in C_0$ and $y \in C_0$. Then*
$$|S| = |E(H)| \le \max(2\Delta + 10,\; \Delta + 18,\; 25) \le 5\Delta - 10.$$
*(Specifically, in subtraction-free branch form: $|U_{\ge 2}| = 2 \implies |S| \le 2\Delta + 10$; $|U_{\ge 2}| = 1 \implies |S| \le \Delta + 18$; $|U_{\ge 2}| = 0 \implies |S| \le 25$; and in all three branches $|S| + 10 \le 5\Delta$ for all $\Delta \ge 7$.)*

*Proof.* Set $W := U \setminus U_{\ge 2}$. Because $U_{\ge 2} \subseteq U$ and $|U| = 4$, we have $|U_{\ge 2}| + |W| = 4$, and $V = U_{\ge 2} \sqcup W \sqcup C_0 \sqcup I_0$ is a pairwise disjoint partition of $V$. Define five pairwise disjoint edge subsets of $E(H) = S$:
1. $E_1 := \{e \in E(H) : \exists u \in U_{\ge 2},\; u \in e\}$ (all $H$-edges incident to $U_{\ge 2}$);
2. $E_2 := \{e \in E(H) : \forall x \in e,\; x \in W\}$ (all $H$-edges inside $W$ — **counted once, NOT double-counted!**);
3. $E_3 := \{e \in E(H) : (\exists w \in W,\; w \in e) \land (\exists z \in C_0,\; z \in e)\}$ (all $H$-edges between $W$ and $C_0$);
4. $E_4 := \{e \in E(H) : (\exists w \in W,\; w \in e) \land (\exists z \in I_0,\; z \in e)\}$ (all $H$-edges between $W$ and $I_0$);
5. $E_5 := \{e \in E(H) : \forall x \in e,\; x \in C_0\}$ (all $H$-edges inside $C_0$).

**Covering verification ($E(H) \subseteq E_1 \cup E_2 \cup E_3 \cup E_4 \cup E_5$):** Let $e = \{x, y\} \in E(H)$ (so $xy \in E(H)$).
- If $x \in U_{\ge 2}$ or $y \in U_{\ge 2}$, then $e \in E_1$.
- Otherwise $x \notin U_{\ge 2}$ and $y \notin U_{\ge 2}$.
  - If $x \in W$ and $y \in W$, then $e \in E_2$.
  - If $x \in W$ and $y \notin W$, then $y \notin U = U_{\ge 2} \cup W$, so $y \in C_0 \cup I_0$; hence $e \in E_3$ (if $y \in C_0$) or $e \in E_4$ (if $y \in I_0$). Symmetrically if $x \notin W$ and $y \in W$, $e \in E_3 \cup E_4$.
  - Otherwise $x \notin U$ and $y \notin U$. By the **explicit hypothesis $E(H - U) = E(H[C_0])$**, $x \in C_0$ and $y \in C_0$, so $e \in E_5$.

Hence $|S| = |E(H)| \le |E_1| + |E_2| + |E_3| + |E_4| + |E_5|$ (in fact with equality, since $E_1, \dots, E_5$ are pairwise disjoint). We bound each term:
- **$|E_1| \le |U_{\ge 2}| \cdot \Delta$:** Every $e \in E_1$ lies in $\bigcup_{u \in U_{\ge 2}} \{\{u, v\} : v \in N_H(u)\}$, so
  $$|E_1| \le \sum_{u \in U_{\ge 2}} |N_H(u)| = \sum_{u \in U_{\ge 2}} \deg_H(u) \le \sum_{u \in U_{\ge 2}} \deg_G(u) \le |U_{\ge 2}| \cdot \Delta.$$
- **$|E_2| \le \binom{|W|}{2}$:** $E_2$ is in bijection with $E(H[W])$, so the simple-graph bound gives $|E_2| = |E(H[W])| \le \binom{|W|}{2}$ (explicitly: $1$ for $|W| = 2$, $3$ for $|W| = 3$, $6$ for $|W| = 4$).
- **$|E_3| \le \sum_{w \in W} |N_H(w) \cap C_0|$:** Every $e \in E_3$ lies in $\bigcup_{w \in W} \{\{w, z\} : z \in N_H(w) \cap C_0\}$, giving $|E_3| \le \sum_{w \in W} |N_H(w) \cap C_0|$. Always $|N_H(w) \cap C_0| \le |C_0| = 3$, and when $|U_{\ge 2}| = 2$, Lemma B6(2) (Claim D3) sharpens this to $|N_H(w) \cap C_0| \le 2$ for every $w \in W$.
- **$|E_4| \le |W|$:** Every $e \in E_4$ lies in $\bigcup_{w \in W} \{\{w, z\} : z \in N_H(w) \cap I_0\}$. Since $w \in W = U \setminus U_{\ge 2}$ implies $|N_H(w) \cap I_0| \le 1$, we get $|E_4| \le \sum_{w \in W} |N_H(w) \cap I_0| \le |W|$.
- **$|E_5| \le 3$:** Since $H$ is loopless and $C_0 = \{p, q, r\}$, $E_5 \subseteq \{\{p, q\}, \{q, r\}, \{r, p\}\}$, so $|E_5| \le 3$.

By Lemma B6(1) (Claim D2), $|U_{\ge 2}| \in \{0, 1, 2\}$. Checking all three cases with $\Delta \ge 7$:
1. **$|U_{\ge 2}| = 2$, $|W| = 2$:** $|E_1| \le 2\Delta$, $|E_2| \le \binom{2}{2} = 1$, $|E_3| \le 2 \cdot 2 = 4$ (by Claim D3), $|E_4| \le 2$, $|E_5| \le 3$, so
   $$|S| \le 2\Delta + 1 + 4 + 2 + 3 = 2\Delta + 10.$$
   Since $\Delta \ge 7$, $(2\Delta + 10) + 10 = 2\Delta + 20 \le 2\Delta + 3\Delta = 5\Delta$, i.e., $|S| \le 5\Delta - 10$.
2. **$|U_{\ge 2}| = 1$, $|W| = 3$:** $|E_1| \le \Delta$, $|E_2| \le \binom{3}{2} = 3$, $|E_3| \le 3 \cdot 3 = 9$, $|E_4| \le 3$, $|E_5| \le 3$, so
   $$|S| \le \Delta + 3 + 9 + 3 + 3 = \Delta + 18.$$
   Since $\Delta \ge 7$, $(\Delta + 18) + 10 = \Delta + 28 \le \Delta + 4\Delta = 5\Delta$, i.e., $|S| \le 5\Delta - 10$.
3. **$|U_{\ge 2}| = 0$, $|W| = 4$:** $|E_1| = 0$, $|E_2| \le \binom{4}{2} = 6$, $|E_3| \le 4 \cdot 3 = 12$, $|E_4| \le 4$, $|E_5| \le 3$, so
   $$|S| \le 0 + 6 + 12 + 4 + 3 = 25.$$
   Since $\Delta \ge 7$, $25 + 10 = 35 \le 5\Delta$, i.e., $|S| \le 5\Delta - 10$.

In all three cases $|S| \le \max(2\Delta + 10, \Delta + 18, 25) \le 5\Delta - 10$. $\square$

---

### 3.4 Full Resolution of $|U| = 4$ for $\Delta \ge 10$ (Theorem B8)

**Theorem B8 (`case_U_eq_4_d10`, Replacement for `PROOF_1A` Theorem 6.3 at $\Delta \ge 10$).**  
*Let $\Delta \ge 10$, let $G = (V, E)$ be a finite simple $C_6$-free graph with $\deg_G(v) \le \Delta$ for all $v \in V$, let $S \subseteq E(G)$ be a strong clique of $G$, and let $H := (V, S)$. If $U \subseteq V$ satisfies $|U| = 4$ and $\sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)| / 2 \rfloor \le 1$, then*
$$|S| \le 5\Delta - 10.$$

*Proof.* Split on $\sum_{C \in \mathrm{comp}(H - U)} t_C \in \{0, 1\}$:
- **Subcase 4.0 ($\sum_{C} t_C = 0$):** By `LD3.delGraph_edges_zero_of_compHalfSum_zero`, $|E(H - U)| = 0$, so
  $$|S| = |E(H)| \le \sum_{x \in U} \deg_H(x) + 0 \le 4\Delta.$$
  Since $\Delta \ge 10$, $4\Delta + 10 \le 5\Delta$, i.e., $|S| \le 5\Delta - 10$.
- **Subcase 4.1 ($\sum_{C} t_C = 1$):** Apply Lemma B1 to obtain $C_0 \subseteq V$ disjoint from $U$ with $|C_0| \le 3$, $|E(H[C_0])| \le 3$, $|E(H - U)| = |E(H[C_0])|$, the explicit edge-containment property ($x, y \notin U \land xy \in E(H) \implies x, y \in C_0$), and the dichotomy:
  - **Branch 1 ($H[C_0] \cong K_3$):** Since $\Delta \ge 10 \ge 7$, Theorem B7 (`case_U_eq_4_k3_killer`) directly gives $|S| \le 5\Delta - 10$.
  - **Branch 2 ($|E(H[C_0])| \le 2$):** Assume for contradiction that $|S| \ge 5\Delta - 9$, i.e., $5\Delta \le |S| + 9$. Apply verified Lemma 6.1 (`LD3.k3_u4_accounting`) on $U, C_0$ with ambient complement $I_0 := V \setminus (U \cup C_0)$, obtaining:
    1. $c_x \le 3$, $|S_x^0| + d_x + c_x \le \Delta$, and $|N_x^0| + d_x + c_x + e_x = \Delta + r_x^{C_0} \ge \Delta$ for all $x \in U$;
    2. $|S| + |E(G[U])| + m_{\mathrm{ex}} + e = 4\Delta + |E(H[C_0])|$.

    Combining (2) with $5\Delta \le |S| + 9$ and $|E(H[C_0])| \le 2$ (subtraction-free in $\mathbb{N}$):
    $$5\Delta + |E(G[U])| + m_{\mathrm{ex}} + e \le |S| + 9 + |E(G[U])| + m_{\mathrm{ex}} + e = 4\Delta + |E(H[C_0])| + 9 \le 4\Delta + 11,$$
    so $\Delta + |E(G[U])| + m_{\mathrm{ex}} + e \le 11$. Because $\Delta \ge 10$, this forces
    $$|E(G[U])| + e \le 1.$$
    Therefore either $|E(G[U])| = 0 \land e \le 1$, or $|E(G[U])| = 1 \land e = 0$. Both subcases close **verbatim** as in [ld3/PROOF_1A.md Theorem 6.3](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L372-L380) using verified Lemma 6.2 (`LD3.u4_triple_inter_bound`) and Lemma 4.1 (`LD3.K33_contains_C6`):
    - *Subcase 4.1A ($|E(G[U])| = 0, e \le 1$):* Pick pairwise distinct $u_1, u_2, u_3 \in U$ with $e_{u_1} = e_{u_2} = e_{u_3} = 0$, ordered so $c_{u_1}, c_{u_2} \le c_{u_3} \le 3$. Lemma 6.2 yields $\Delta + c_{u_3} \le |Y| + 2c_{u_3} + 2$, i.e., $\Delta \le |Y| + c_{u_3} + 2 \le |Y| + 5$, where $Y := (S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0) \subseteq I_0$. For $\Delta \ge 10$, $|Y| \ge 10 - 5 = 5 \ge 3$, so `K33_contains_C6` on $\{u_1, u_2, u_3\}$ and $Y$ contradicts $C_6$-freeness.
    - *Subcase 4.1B ($|E(G[U])| = 1, e = 0$):* Let $vw$ be the unique edge of $G[U]$, let $u_1, u_2 \in U \setminus \{v, w\}$ be the other two vertices, and set $u_3 := v$. Then $e_{u_1} = e_{u_2} = e_{u_3} = 0$, $d_{u_1} = d_{u_2} = 0$, $d_{u_3} = 1$, $u_3 u_1, u_3 u_2 \notin E(G)$, and $c_{u_1}, c_{u_2}, c_{u_3} \in \{0, 1, 2, 3\}$. Since $\max(1 + c_{u_3}, c_{u_1}) + \max(1 + c_{u_3}, c_{u_2}) \le c_{u_3} + 6$, Lemma 6.2 gives $\Delta + 1 + c_{u_3} \le |Y| + c_{u_3} + 8$, i.e., $\Delta \le |Y| + 7$. For $\Delta \ge 10$, $|Y| \ge 10 - 7 = 3$, so `K33_contains_C6` on $\{u_1, u_2, v\}$ and $Y$ contradicts $C_6$-freeness. $\square$

---

## 4. Case $|U| = 5$: Complete Proof of Lemma P10-A and Resolution for $\Delta \ge 10$

Throughout this section, let $G = (V, E)$ be a finite simple graph and let $U \subseteq V$ have $|U| = 5$. Recall from [ld3/PROOF_1A.md §7.1](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L392-L411) (`LD3/CaseU5_Accounting.lean`):
- $d_x := |N_G(x) \cap U| \in \{0, 1, 2, 3, 4\}$ and $\bar{d}_x := |\{y \in U : y \neq x \land xy \notin E(G)\}| = 4 - d_x$ (`LD3.complDegIn G U x`);
- For any function $e : V \to \mathbb{N}$, $f(x) := d_x + e_x$;
- For any $A, B \subseteq V$, define the **ordered non-edge count**
  $$\mathrm{nonEdgeCount}_G(A, B) := \sum_{x \in A} |\{y \in B : y \neq x \land xy \notin E(G)\}|.$$
  Note that $\mathrm{nonEdgeCount}_G(A, B) = \mathrm{nonEdgeCount}_G(B, A)$, $\mathrm{nonEdgeCount}_G(A, A) = 2|E(\overline{G}[A])|$ (in particular $\mathrm{nonEdgeCount}_G(U, U) = \sum_{x \in U} \bar{d}_x = 2m_G$), and $\mathrm{nonEdgeCount}_G(A, A) \le |A|(|A| - 1) = 2\binom{|A|}{2}$.

### 4.1 Strengthened Complement-Neighborhood Double Counting (Lemma B9 — P10-A Part (a))

**Lemma B9 (`u5_compl_nbr_sum_bound_strong`, P10-A Part (a) — Replacement for `PROOF_1A` Lemma 7.4).**  
*Let $G = (V, E)$ be a finite simple graph, let $U \subseteq V$ have $|U| = 5$, let $e_x : V \to \mathbb{N}$, and let $m_G \in \mathbb{N}$ satisfy $2m_G = \sum_{x \in U} \bar{d}_x$ and $\sum_{x \in U} e_x + 1 \le m_G$. Let $c \in U$, and set $N := \{y \in U : y \neq c \land cy \notin E(G)\}$ (so $|N| = \bar{d}_c \le 4$) and $E_{\mathrm{in}} := E(\overline{G[U]}[N])$ (so $2|E_{\mathrm{in}}| = \mathrm{nonEdgeCount}_G(N, N)$). Then*
$$\sum_{x \in N} f(x) + e_c + |E_{\mathrm{in}}| + 1 \le 4|N| + \binom{4 - |N|}{2},$$
*or equivalently in division-free $\mathbb{N}$-form (used directly in Lean 4):*
$$2\sum_{x \in N} f(x) + 2e_c + \mathrm{nonEdgeCount}_G(N, N) + 2 \le 8|N| + 2\binom{4 - |N|}{2}.$$

*Proof.* Set $R := (U \setminus \{c\}) \setminus N$. Then $U = \{c\} \sqcup N \sqcup R$ is a pairwise disjoint partition of $U$, so $|R| = 4 - |N|$, and no non-edge joins $c$ to $R$ ($\mathrm{nonEdgeCount}_G(\{c\}, R) = 0$), while every vertex of $N$ is a non-neighbor of $c$ ($\mathrm{nonEdgeCount}_G(\{c\}, N) = |N|$) and $\mathrm{nonEdgeCount}_G(\{c\}, \{c\}) = 0$.

1. **Ordered-pair partition of $2m_G$:** Expanding $\mathrm{nonEdgeCount}_G(U, U)$ across $U = \{c\} \sqcup N \sqcup R$ by additivity in both arguments and symmetry $\mathrm{nonEdgeCount}_G(A, B) = \mathrm{nonEdgeCount}_G(B, A)$ yields:
   $$2m_G = \mathrm{nonEdgeCount}_G(U, U) = 2|N| + \mathrm{nonEdgeCount}_G(N, N) + 2\,\mathrm{nonEdgeCount}_G(N, R) + \mathrm{nonEdgeCount}_G(R, R),$$
   and similarly
   $$\sum_{x \in N} \bar{d}_x = \mathrm{nonEdgeCount}_G(N, U) = |N| + \mathrm{nonEdgeCount}_G(N, N) + \mathrm{nonEdgeCount}_G(N, R).$$
2. **Exact identity retaining $+\mathrm{nonEdgeCount}_G(N, N) = 2|E_{\mathrm{in}}|$:** Doubling the second identity and subtracting (in exact additive form) from the first gives
   $$2m_G + \mathrm{nonEdgeCount}_G(N, N) = 2\sum_{x \in N} \bar{d}_x + \mathrm{nonEdgeCount}_G(R, R).$$
   Since $\mathrm{nonEdgeCount}_G(R, R) \le |R|(|R| - 1) = 2\binom{4 - |N|}{2}$ (exact equality for $|R| \in \{0, 1, 2, 3, 4\}$), we obtain
   $$2m_G + \mathrm{nonEdgeCount}_G(N, N) \le 2\sum_{x \in N} \bar{d}_x + 2\binom{4 - |N|}{2}.$$
3. **Eliminating $\bar{d}_x$ and $m_G$:** For every $x \in N \subseteq U$, $d_x + \bar{d}_x = 4$, so $\sum_{x \in N} d_x + \sum_{x \in N} \bar{d}_x = 4|N|$, hence
   $$2\sum_{x \in N} d_x + 2m_G + \mathrm{nonEdgeCount}_G(N, N) \le 8|N| + 2\binom{4 - |N|}{2}.$$
   Because $c \notin N$ and $N \subseteq U \setminus \{c\}$, we have $\sum_{x \in N} e_x + e_c + 1 \le \sum_{x \in U} e_x + 1 \le m_G$, so doubling gives
   $$2\sum_{x \in N} e_x + 2e_c + 2 \le 2m_G.$$
   Adding the last two inequalities and canceling $2m_G$ from both sides yields
   $$2\sum_{x \in N} (d_x + e_x) + 2e_c + \mathrm{nonEdgeCount}_G(N, N) + 2 \le 8|N| + 2\binom{4 - |N|}{2},$$
   which is the claimed division-free inequality; dividing by $2$ (using $\mathrm{nonEdgeCount}_G(N, N) = 2|E_{\mathrm{in}}|$) gives $\sum_{x \in N} f(x) + e_c + |E_{\mathrm{in}}| + 1 \le 4|N| + \binom{4 - |N|}{2}$. $\square$

---

### 4.2 Tight Bound $M_a + M_b \le d_c + 7$ Across All Branches (Lemma B10 — P10-A Part (b))

**Lemma B10 (`u5_subcase_B_card_one_d10` & `u5_subcase_B_card_ge_two_d10`, P10-A Part (b)).**  
*Under the hypotheses of Lemma B9, define $B := \{x \in U : \bar{d}_x \ge 2\}$. Assume $B \neq \emptyset$, and let $c \in B$ minimize $e_c$ over $B$ (i.e., $\forall v \in B,\; e_c \le e_v$). Set $N := \{y \in U : y \neq c \land cy \notin E(G)\}$ (so $|N| = \bar{d}_c \in \{2, 3, 4\}$ and $d_c = 4 - |N| \in \{0, 1, 2\}$). Then there exist distinct $a, b \in N$ with $f(a) \le f(b)$ such that, setting $M_a := \max(f(c), f(a))$ and $M_b := \max(f(c), f(b))$,*
$$M_a + M_b \le d_c + 7.$$

*Proof.* Choose distinct $a, b \in N$ minimizing $f$ on $N$ (`exists_two_min_image`), so $f(a) \le f(b)$ and $f(b) \le f(x)$ for every $x \in N \setminus \{a, b\}$. Split into two exhaustive cases on $|B| \in \{1, 2, 3, 4, 5\}$:

#### Case 1: $|B| = 1$ (so $B = \{c\}$, `u5_subcase_B_card_one_d10`)

Every $x \in U \setminus \{c\}$ has $\bar{d}_x \le 1$. In particular, every $x \in N$ has $c$ as a non-neighbor in $U$, forcing $\bar{d}_x = 1$ and $d_x = 3$. Writing $R := (U \setminus \{c\}) \setminus N$ ($|R| = 4 - |N|$), we have
$$2m_G = \bar{d}_c + \sum_{x \in N} \bar{d}_x + \sum_{r \in R} \bar{d}_r \le |N| + |N| + (4 - |N|) = |N| + 4,$$
and $\sum_{x \in N} e_x + e_c + 1 \le \sum_{x \in U} e_x + 1 \le m_G$. Checking all three values of $|N| \in \{2, 3, 4\}$:
1. **$|N| = 2$ ($d_c = 2$, need $M_a + M_b \le 9$):** $2m_G \le 6 \implies m_G \le 3 \implies e_a + e_b + e_c \le 2$, with $d_a = d_b = 3$, $f(c) = 2 + e_c$, $f(a) = 3 + e_a$, $f(b) = 3 + e_b$.
   - If $e_c \le 1$: $f(c) \le 3 \le f(a), f(b)$, so $M_a + M_b = 6 + e_a + e_b \le 8 \le 9$.
   - If $e_c = 2$: $e_a = e_b = 0$, so $f(c) = 4 > 3 = f(a) = f(b)$, giving $M_a + M_b = 4 + 4 = 8 \le 9$.
2. **$|N| = 3$ ($d_c = 1$, need $M_a + M_b \le 8$):** $2m_G \le 7 \implies m_G \le 3 \implies \sum_{x \in N} e_x + e_c \le 2$, with $d_x = 3$ for all $x \in N$. Pick the third vertex $x_3 \in N \setminus \{a, b\}$; by minimality of $a, b$, $e_a \le e_b \le e_{x_3}$, so $3(e_a + e_b) \le 2(e_a + e_b + e_{x_3}) \le 4 \implies e_a + e_b \le 1$. Also $f(c) = 1 + e_c \le 3 \le f(a), f(b)$, so $M_a + M_b = 6 + e_a + e_b \le 7 \le 8$.
3. **$|N| = 4$ ($d_c = 0$, need $M_a + M_b \le 7$):** $2m_G \le 8 \implies m_G \le 4 \implies \sum_{x \in N} e_x + e_c \le 3$, with $d_x = 3$ for all $x \in N$. Pick distinct $x_3, x_4 \in N \setminus \{a, b\}$; by minimality, $e_a \le e_b \le e_{x_3}, e_{x_4}$, so $2(e_a + e_b) \le e_a + e_b + e_{x_3} + e_{x_4} \le 3 \implies e_a + e_b \le 1$. Also $f(c) = e_c \le 3 \le f(a), f(b)$, so $M_a + M_b = 6 + e_a + e_b \le 7$.

#### Case 2: $|B| \ge 2$ (`u5_subcase_B_card_ge_two_d10`)

First, identically to [ld3/PROOF_1A.md Theorem 7.5 Subcase 7B.2](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L488-L495) (`LD3/CaseU5_Algebra.lean:367–428`), partitioning $U = B \sqcup (U \setminus B)$ gives
$$2m_G = \mathrm{nonEdgeCount}_G(B, B) + \mathrm{nonEdgeCount}_G(B, U \setminus B) + \mathrm{nonEdgeCount}_G(U \setminus B, U) \le |B|(|B| - 1) + 2(5 - |B|).$$
Checking $|B| \in \{2, 3, 4, 5\}$ gives $2m_G \le 8, 10, 14, 20$, so $m_G \le 2|B|$ in all four cases. By minimality of $e_c$ over $B$, $|B| \cdot e_c \le \sum_{v \in B} e_v \le \sum_{v \in U} e_v < m_G \le 2|B|$, forcing
$$e_c \le 1.$$

Now apply Lemma B9 (in division-free form) to each of the three values $|N| \in \{2, 3, 4\}$:

1. **$|N| = 2$ ($d_c = 2$, $f(c) = 2 + e_c$, need $M_a + M_b \le 9$) — THE P10-A CRITICAL UPGRADE:**  
   Here $\binom{4 - 2}{2} = 1$, $N = \{a, b\}$, and Lemma B9 gives
   $$2(f(a) + f(b)) + 2e_c + \mathrm{nonEdgeCount}_G(N, N) + 2 \le 8(2) + 2(1) = 18,$$
   i.e.,
   $$2(f(a) + f(b)) + 2e_c + \mathrm{nonEdgeCount}_G(N, N) \le 16.$$
   In particular, $f(a) + f(b) + e_c \le 8$. Split into two exhaustive cases on $f(a)$:
   - *Subcase 2a ($f(a) \ge 1$):* Then $f(b) + e_c \le 8 - f(a) \le 7$. Checking the three orderings of $f(c) = 2 + e_c$ relative to $f(a) \le f(b)$:
     - $f(c) \le f(a)$: $M_a + M_b = f(a) + f(b) \le 8 \le 9$;
     - $f(a) < f(c) \le f(b)$: $M_a + M_b = (2 + e_c) + f(b) = 2 + (f(b) + e_c) \le 2 + 7 = 9$;
     - $f(b) < f(c)$: $M_a + M_b = 2(2 + e_c) = 4 + 2e_c \le 6 \le 9$ (since $e_c \le 1$).
   - *Subcase 2b ($f(a) = 0$):* Since $f(a) = d_a + e_a$ with $d_a, e_a \in \mathbb{N}$, this forces **$d_a = 0$** and **$e_a = 0$**.
     1. From $d_a + \bar{d}_a = 4$, we get $\bar{d}_a = 4 \ge 2$, so **$a \in B$**. By minimality of $e_c$ on $B$, $e_c \le e_a = 0$, hence **$e_c = 0$** (and $f(c) = 2$).
     2. Because $d_a = |N_G(a) \cap U| = 0$ and $b \in N \subseteq U$, we have **$ab \notin E(G)$** (and $a \neq b$). Since $a, b \in N$, the ordered pairs $(a, b)$ and $(b, a)$ both contribute to $\mathrm{nonEdgeCount}_G(N, N)$, forcing
        $$2 \le \mathrm{nonEdgeCount}_G(N, N)$$
        (equivalently $|E_{\mathrm{in}}| = 1$).
     3. Substituting $f(a) = 0$, $e_c = 0$, and $2 \le \mathrm{nonEdgeCount}_G(N, N)$ into $2(f(a) + f(b)) + 2e_c + \mathrm{nonEdgeCount}_G(N, N) \le 16$ gives
        $$2f(b) + 2 \le 16 \implies f(b) \le 7.$$
     4. Therefore $M_a = \max(2, 0) = 2$ and $M_b = \max(2, f(b)) \le 7$, yielding $M_a + M_b \le 2 + 7 = 9 = d_c + 7$!

2. **$|N| = 3$ ($d_c = 1$, $f(c) = 1 + e_c$, need $M_a + M_b \le 8$):**  
   Here $\binom{4 - 3}{2} = 0$. Pick $x_3 \in N \setminus \{a, b\}$, so $f(a) \le f(b) \le f(x_3)$. Lemma B9 gives $2(f(a) + f(b) + f(x_3)) + 2e_c + 2 \le 24$, i.e., $f(a) + f(b) + f(x_3) + e_c \le 11$.
   - $f(c) \le f(a)$: $3(f(a) + f(b)) \le 2(f(a) + f(b) + f(x_3)) \le 22 \implies f(a) + f(b) \le 7 \le 8$.
   - $f(a) < f(c) \le f(b)$: $2f(b) \le f(b) + f(x_3) \le 11 \implies f(b) \le 5$, so $M_a + M_b = (1 + e_c) + f(b) \le 2 + 5 = 7 \le 8$ (using $e_c \le 1$).
   - $f(b) < f(c)$: $M_a + M_b = 2(1 + e_c) \le 4 \le 8$.

3. **$|N| = 4$ ($d_c = 0$, $f(c) = e_c$, need $M_a + M_b \le 7$):**  
   Here $\binom{4 - 4}{2} = 0$. Pick distinct $x_3, x_4 \in N \setminus \{a, b\}$, so $f(a) \le f(b) \le f(x_3), f(x_4)$. Lemma B9 gives $2(f(a) + f(b) + f(x_3) + f(x_4)) + 2e_c + 2 \le 32$, i.e., $f(a) + f(b) + f(x_3) + f(x_4) + e_c \le 15$.
   - $f(c) \le f(a)$: $2(f(a) + f(b)) \le f(a) + f(b) + f(x_3) + f(x_4) \le 15 \implies f(a) + f(b) \le 7$.
   - $f(a) < f(c) \le f(b)$: $3f(b) \le f(b) + f(x_3) + f(x_4) \le 15 \implies f(b) \le 5$, so $M_a + M_b = e_c + f(b) \le 1 + 5 = 6 \le 7$.
   - $f(b) < f(c)$: $M_a + M_b = 2e_c \le 2 \le 7$.

In every branch of Case 1 and Case 2, $M_a + M_b \le d_c + 7$. $\square$

---

### 4.3 Full Resolution of $|U| = 5$ for $\Delta \ge 10$ (Theorem B11)

**Theorem B11 (`case_U_eq_5_d10`, Replacement for `PROOF_1A` Theorem 7.5 at $\Delta \ge 10$).**  
*Let $\Delta \ge 10$, let $G = (V, E)$ be a finite simple $C_6$-free graph with $\deg_G(v) \le \Delta$ for all $v \in V$, let $S \subseteq E(G)$ be a strong clique of $G$, and let $H := (V, S)$. If $U \subseteq V$ satisfies $|U| = 5$ and $\sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)| / 2 \rfloor = 0$, then*
$$|S| \le 5\Delta - 10.$$

*Proof.* Assume for contradiction that $|S| \ge 5\Delta - 9$ (i.e., $5\Delta \le |S| + 9$). By `LD3.delGraph_edges_zero_of_compHalfSum_zero`, $|E(H - U)| = 0$. Applying verified Lemma 7.1 (`LD3.step4_u5_accounting`) gives $|S_x| + d_x \le \Delta$ and $|N_x| + d_x + e_x = \Delta$ for all $x \in U$, $2m_G = \sum_{x \in U} \bar{d}_x$, and $|S| + 10 + m_{\mathrm{ex}} + \sum_{x \in U} e_x = 5\Delta + m_G$, whence $1 \le m_G$ and $\sum_{x \in U} e_x + 1 \le m_G$.

Set $B := \{x \in U : \bar{d}_x \ge 2\}$:
- **If $B = \emptyset$:** Then $\bar{d}_x \le 1$ for all $x \in U$. Since $\Delta \ge 10 \ge 6$, verified Lemma 7.2 (`LD3.case_U5_compl_maxdeg_le_one`) directly yields a contradiction to $C_6$-freeness.
- **If $B \neq \emptyset$:** Choose $c \in B$ minimizing $e_c$ over $B$. Then $\bar{d}_c \ge 2 \implies d_c \le 2$. Lemma B10 produces distinct $a, b \in N := \{y \in U : y \neq c \land cy \notin E(G)\}$ with $f(a) \le f(b)$ and
  $$M_a + M_b \le d_c + 7.$$
  Since $\Delta \ge 10$, we have $\Delta \ge 7$ and
  $$M_a + M_b + 3 \le d_c + 7 + 3 = d_c + 10 \le \Delta + d_c.$$
  Verified Lemma 7.3 (`LD3.u5_p3weak_trigger`) fires verbatim (invoking `LD3.P3_weak_C6`), contradicting $C_6$-freeness of $G$. $\square$

---

## 5. Final Assembly of Theorem 1B and Complete Case Summary

**Proof of Theorem 1B.** Let $\Delta \ge 10$, let $G = (V, E)$ be a finite simple $C_6$-free graph with $\Delta(G) \le \Delta$ (so $\deg_G(v) \le \Delta$ for every $v \in V$), and let $S \subseteq E(G)$ be any strong clique of $G$. Form the ambient spanning subgraph $H := (V, S)$ on $V$.
1. By verified Lemma 2.1 (`LD3.matchingNumber_le_five`, via `CCKP43.cckp_lemma43_card_le` at $k = 3$), $\mu(H) \le 5$.
2. By verified Theorem 3.3 (`LD3.tutte_berge_exists`, derived from Mathlib's `SimpleGraph.tutte`), there exists $U \subseteq V$ such that
   $$|U| + \sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)| / 2 \rfloor = \mu(H) \le 5.$$
   In particular, $|U| \in \{0, 1, 2, 3, 4, 5\}$:

| $\|U\|$ | $d = 5 - \|U\|$ | Proof Method | Proven Threshold | Source / Lean Target |
|---:|---:|---|---:|---|
| `0` | `5` | KST tangent line $15x \le \binom{x}{3} + 70$ ($h(5) = 36 \le 40$) + superadditivity | **$\Delta \ge 10$** | `PROOF_1A` Thm. 5.5 (`LD3.case_U_le_3`, unchanged) |
| `1` | `4` | KST tangent line $10x \le \binom{x}{3} + 40$ ($h(4) = 26$, $\Delta + 26 \le 5\Delta - 10$) | $\Delta \ge 9$ | `PROOF_1A` Thm. 5.5 (`LD3.case_U_le_3`, unchanged) |
| `2` | `3` | KST tangent line $10x \le \binom{x}{3} + 40$ ($h(3) = 17$, $2\Delta + 17 \le 5\Delta - 10$) | $\Delta \ge 9$ | `PROOF_1A` Thm. 5.5 (`LD3.case_U_le_3`, unchanged) |
| `3` | `2` | Simple-graph bound $\binom{5}{2} = 10$ ($h(2) = 10$, $3\Delta + 10 \le 5\Delta - 10$) | **$\Delta \ge 10$** | `PROOF_1A` Thm. 5.5 (`LD3.case_U_le_3`, unchanged) |
| `4` | `1` | Subcase 4.0 ($\sum t_C = 0 \implies 4\Delta \le 5\Delta - 10$); Subcase 4.1: Lemma B1 dichotomy $\to$ $H[C_0] \cong K_3$ killed by **Lemma P10-B** (Lemmas B2–B6, Thm. B7, $\Delta \ge 7$) OR $|E(H[C_0])| \le 2 \implies |E(G[U])| + e \le 1$ closed verbatim by `LD3.k3_u4_accounting` + `LD3.u4_triple_inter_bound` + `LD3.K33_contains_C6` (4.1A: $\Delta \ge 8$, 4.1B: $\Delta \ge 10$) | **$\Delta \ge 10$** | **Section 3: Theorem B8** (`LD10.CaseU4_K3` + `LD10.CaseU4_D10`) |
| `5` | `0` | `LD3.step4_u5_accounting` + Case 7A (`LD3.case_U5_compl_maxdeg_le_one`, $\Delta \ge 6$) + **Lemma P10-A** (Lemma B9 keeping $+|E_{\mathrm{in}}|$ + Lemma B10 proving $M_a + M_b \le d_c + 7$ across all branches) $\to$ `LD3.u5_p3weak_trigger` ($\Delta \ge 7$) + `LD3.P3_weak_C6` | **$\Delta \ge 10$** | **Section 4: Theorem B11** (`LD10.CaseU5_Algebra_D10`) |

In all six cases, $|S| = |E(H)| \le 5\Delta - 10$. Sharpness is attained at every $\Delta \ge 10$ (including $\Delta = 10$, $|V| = 35$, $|S| = 40$) by hairy $K_5$ ($H_{3, \Delta}$, §1.3). $\blacksquare$

### Independent Non-Lean Verification Log

- **Prior independent review scripts (`STRC6/d6/pdrev_scripts/`):**
  - [verify_p10a.py](file:///workspace/research/STRC6/d6/pdrev_scripts/verify_p10a.py): exhaustively verified P10-A across all $1{,}024$ labeled $5$-vertex graphs and $205{,}184$ $(G[U], e)$ tuples (`0` violations of $M_a + M_b \le d_c + 7$, exact $\max = 7$).
  - [verify_p10b.py](file:///workspace/research/STRC6/d6/pdrev_scripts/verify_p10b.py): independently verified P10-B Claims A, B, C, D1, D2, D3 with arbitrary free non-$H$ $G$-edges (`10/10` proved) and Subcases 4.1A/B at $\Delta = 10$.
- **Session arithmetic & boundary check (`/tmp/ld10plan/check_proof1b.py`, pure Python, no SAT):**
  - Re-verified $|U| \le 3$ KST bounds at $\Delta = 10$, Theorem B7 edge bounds ($2\Delta + 10, \Delta + 18, 25 \le 5\Delta - 10$) for $\Delta \in [7, 29]$, Theorem B8 Subcases 4.0/4.1A/4.1B at $\Delta = 10$, division-free Lemma B9 (`2 * ∑ f + 2 * e_c + nonEdgeCount(N, N) + 2 ≤ 8 * |N| + (4 - |N|)(3 - |N|)`) + Lemma B10 across all `205,184` labeled $(G[U], e)$ tuples (confirming `f(a) = 0 => nec_NN ≥ 2` and `e_c = 0`), and concrete $H_{3, 10}$ (`35` vertices, $\Delta = 10$, `40` strong-clique edges): **ALL PASS**.

STATUS: READY (no GAP)
