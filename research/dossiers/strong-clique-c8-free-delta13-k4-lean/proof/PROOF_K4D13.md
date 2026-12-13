# Complete Line-by-Line Proof: $C_8$-Free Strong Clique Bound $\omega'_2(G) \le 7(\Delta - 3)$ for $\Delta \ge 13$ (`STRC6/k4d13/PROOF_K4D13.md`)

- **Date:** 2026-11-30 (PST)
- **Status:** Complete, unconditional, self-contained paper proof on top of PR #220 (`KGen`, read-only) and PR #226 (`KGLow`, read-only); **zero gaps**.
- **Scope:** Proves unconditionally that for every integer $\Delta \ge 13$, every finite simple $C_8$-free graph $G$ with $\Delta(G) \le \Delta$ satisfies $\omega'_2(G) \le 7(\Delta - 3)$, sharp for all $\Delta \ge 13$ via the hairy $K_7$ graph $H_{4, \Delta}$ (`70` edges at $\Delta = 13$). In addition, proves **exact extremal uniqueness** ($H[V(C)] \simeq_g H_{4, \Delta}$ whenever $|C| = 7(\Delta - 3)$) for **all $\Delta \ge 13$** (including both $\Delta = 13$ and $\Delta = 14$, improving PR #226's $\Delta \ge 15$), **exact-equality structural stability** at $\Delta = 13$, and **linear-gap stability** ($|C| \ge 6\Delta - 7$) for **all $\Delta \ge 14$**.
- **Independent Verification (`/tmp/k4d13/`):** All 36 Tutte–Berge $(|U|, T)$ cells audited exhaustively; all 16 algebraic identities verified symbolically with exact residual `0` in SymPy; all `232` labeled 7-vertex graphs with $\ge 19$ edges (`9,744` ordered vertex pairs) and all `1,044` non-isomorphic 7-vertex graphs verified exhaustively; exact $\mathrm{ex}(n, C_8)$ computed for $n \le 9$ (`ex(7, C_8) = 21`, `ex(8, C_8) = 22`, `ex(9, C_8) = 24`, plus $n = 10$ witness $K_7 \cdot K_4$ with $27$ edges) via PySAT CaDiCaL 1.9.5 CEGAR; random, seeded, and structured $C_8$-free strong-clique search conducted at $\Delta = 13$ via exact PySAT RC2 MaxSAT (`0` counterexamples).

---

## 1. Main Theorems, Notation, and Audit Corrections to `KGLOW.md` §C

### 1.1 Notation and Preliminaries

Throughout, $G = (V, E)$ is a finite simple undirected graph (loopless, no parallel edges). A simple cycle of length $\ell \ge 3$ in $G$ is a sequence of $\ell$ pairwise distinct vertices $(v_0, v_1, \dots, v_{\ell - 1})$ with $v_i v_{(i+1)\bmod \ell} \in E(G)$ for all $0 \le i < \ell$. We say $G$ is **$C_8$-free** if $G$ contains no simple cycle of length $8$. A subset $C \subseteq E(G)$ is a **strong clique** in $G$ if any two edges $e_1, e_2 \in C$ have line-graph distance $\le 2$ in $L(G)$, i.e., there exist $x \in e_1$ and $y \in e_2$ such that $x = y$ or $xy \in E(G)$. Let $H := (V, C)$ denote the spanning subgraph of $G$ with edge set $C$.

For any $U \subseteq V$, define:
- $T := \mathrm{compHalfSum}(H, U) := \sum_{K \in \operatorname{comp}(H - U)} \lfloor |V(K)| / 2 \rfloor$,
- $E(H - U) := \{e \in C : \forall v \in e,\; v \notin U\}$,
- $C_{\mathrm{in}}(U) := \{e \in C : \forall v \in e,\; v \in U\}$,
- $C_{\mathrm{cross}}(U) := \{e \in C : (\exists v \in e,\; v \in U) \land (\exists v \in e,\; v \notin U)\}$,
- $N_x^{\mathrm{ext}}(U) := \{w \in V \setminus U : xw \in C\}$ and $S_x^{\mathrm{ext}}(U) := \{w \in V \setminus U : xw \in E(G)\}$ for $x \in U$.

**Upstream Baseline (Read-Only PR #220 `KGen` and PR #226 `KGLow`):**
1. **CCKP Lemma 4.3 + Tutte–Berge (`KGen.UnifiedAccounting.tutte_berge_exists_strongClique` at $k = 4$):** For any $C_8$-free finite simple graph $G$ and strong clique $C \subseteq E(G)$, there exists a barrier subset $U \subseteq V$ satisfying
   $$|U| + T \le 2(4) - 1 = 7, \qquad |E(H - U)| = \sum_{K \in \operatorname{comp}(H - U)} |E(K)|.$$
2. **PR #226 Bound at $\Delta \ge 14$ (`KGLow.Main.c2kfree_strongClique_le_4k_sub_2` and `KGLow.K4_KST_N15.c8free_strongClique_le_d14`):** For every $\Delta \ge 14$, every $C_8$-free finite simple graph $G$ with $\Delta(G) \le \Delta$ satisfies $|C| \le 7(\Delta - 3)$.
3. **PR #226 Unconditional Woodall 1972 Theorem 4 + CPW (`KGLow.Woodall_Thm4.woodall_thm4_c2kfree` and `KGLow.CliquePaddedWoodall.card_edges_le_hCPW_component` at $k = 4$):** For every $C_8$-free graph $K$ with $t := \lfloor |V(K)| / 2 \rfloor \le 7$,
   $$|E(K)| \le h_{\mathrm{cpw}}(4, t), \qquad \text{where } h_{\mathrm{cpw}}(4, 0..7) = [0,\; 3,\; 10,\; 21,\; 32,\; 39,\; 42,\; 56].$$
4. **PR #226 Sharpness (`KGLow.Sanity_HairyK.hairyKDelta_sharp` at $k = 4, \Delta \ge 7$):** For every $\Delta \ge 7$, the hairy $K_7$ graph $H_{4, \Delta}$ on $7(\Delta - 5)$ vertices ($K_7$ core plus $\Delta - 6$ pendant leaves per core vertex) is $C_8$-free, has $\Delta(H_{4, \Delta}) = \Delta$, and its entire edge set is a strong clique of size $7(\Delta - 3)$ (in particular, $70$ edges on $56$ vertices at $\Delta = 13$).

---

### 1.2 Main Theorems Proved in This Document

**Theorem 1 (Unconditional $C_8$-Free Strong-Clique Bound for $\Delta \ge 13$).**
*For every integer $\Delta \ge 13$, if $G = (V, E)$ is a finite simple $C_8$-free graph with $\Delta(G) \le \Delta$, then every strong clique $C \subseteq E(G)$ satisfies*
$$|C| \le 7(\Delta - 3).$$
*This bound is sharp for every $\Delta \ge 13$ (in particular $|C| = 70$ at $\Delta = 13$), attained by $H_{4, \Delta}$.*

**Theorem 2 (Linear-Gap Stability for $\Delta \ge 14$ and Exact-Equality Stability at $\Delta = 13$).**
*Let $G = (V, E)$ be a finite simple $C_8$-free graph with $\Delta(G) \le \Delta$, and let $C \subseteq E(G)$ be a strong clique in $G$. Suppose either:*
- *(a) $\Delta \ge 14$ and $|C| \ge 7(\Delta - 3) - (\Delta - 13) + 1 = 6\Delta - 7$, OR*
- *(b) $\Delta = 13$ and $|C| = 70 = 7(13 - 3)$.*

*(Note, 2026-12-03, Neon review #237 MINOR-3: in (a) the gap to the bound is $7(\Delta-3)-(6\Delta-7) = \Delta - 14$, so it is $0$ at $\Delta = 14$ (hypothesis $|C| = 77$, the extremal value) and positive only for $\Delta \ge 15$. The Lean statement is unchanged and true for all $\Delta \ge 14$.)*

*Then there exists a vertex subset $U' \subseteq V$ such that:*
1. *$|U'| = 7$,*
2. *$U'$ induces a complete graph $K_7$ in $G$,*
3. *every edge $e \in C$ has at least one endpoint in $U'$,*
4. *every vertex $w \in V \setminus U'$ satisfies $|N_G(w) \cap U'| \le 1$, and*
5. *every vertex $u \in U'$ satisfies $|\{w \in V \setminus U' : uw \in C\}| \le \Delta - 6$.*

**Theorem 3 (Exact Extremal Uniqueness for ALL $\Delta \ge 13$).**
*For every integer $\Delta \ge 13$, if $G = (V, E)$ is a finite simple $C_8$-free graph with $\Delta(G) \le \Delta$ and $C \subseteq E(G)$ is a strong clique of size $|C| = 7(\Delta - 3)$, then the spanning subgraph $(V, C)$ induced on its non-isolated vertices $\{v \in V : \exists w \in V,\; vw \in C\}$ is graph-isomorphic to $H_{4, \Delta}$.*

*(Note: Theorem 2(a) improves PR #226's stability threshold from $\Delta \ge 15, |C| \ge 6\Delta - 6$ down to $\Delta \ge 14, |C| \ge 6\Delta - 7$, and Theorem 3 lowers exact extremal uniqueness by a full $-2$ from $\Delta \ge 15$ down to $\Delta \ge 13$!)*

---

### 1.3 Audit of `KGLOW.md` §C Claims and Complete Reconciliation of Every Cell

Treating `KGLOW.md` §C (lines 257–278) as an unverified claim and re-deriving every step from scratch uncovered **four important discrepancies/refinements** relative to `KGLOW.md` §C:

1. **Error in `KGLOW.md` §C.2 line 278 on $n = 9, d_{\max} = 7$ (`29` vs `31` via $P_7$-free Lemma 9.2):**
   `KGLOW.md` claimed that $P_7$-free neighborhood counting directly yields "`d_max = 8 → ≤ 28, d_max = 7 → ≤ 29, d_max ≤ 6 → ≤ 27`". Using the general Erdős–Gallai / `K4_PathFree` $P_7$-free edge bound $2|E(J)| \le 5|V(J)|$ at $d = 7$ actually gives $|E(K[N])| \le \lfloor 35 / 2 \rfloor = 17$, which yields $|E(K)| \le 7 + 17 + 7 \cdot 1 + 0 = \mathbf{31}$ (not $29$!). While $31$ already suffices for the $\Delta = 13$ bound ($3 \cdot 13 + 31 = 70$), it leaves **zero** slack at equality $|C| = 70$. In **Section 3 (Lemma 3.1)**, we close this cleanly by proving **exact $\mathrm{ex}(7, P_7) = 15$** in 4 lines via `KGen.weighted_cycle_ham_avg` ($n = 7$), which genuinely yields $|E(K)| \le 7 + 15 + 7 + 0 = \mathbf{29}$ (leaving $+2$ slack at $T = 4, |U| = 3, \Delta = 13$, and closing uniqueness/stability cleanly!). We also confirm via PySAT CEGAR that the true extremal number is $\mathrm{ex}(9, C_8) = 24$ (attained by $K_7 \cdot K_3$).
2. **Gap-fill in `KGLOW.md` §C.2 line 278 on $T = 3$ (`|E(H - U)| ≥ 19`):**
   `KGLOW.md` asserted that Hamilton-connectedness of $K_7, K_7 - e, K_7 - P_3, K_7 - 2K_2$ prevents any outside vertex from having $\ge 2$ neighbors in the component $K_0$, and claimed this immediately forces $T = 0$ and reduces to `NO-3T HamAvg`. Two steps were omitted and one can be sharpened dramatically:
   - *(Omitted Step 1 — Multi-component $T = 3$):* One must rule out non-single-component partitions of $T = 3$ ($2 + 1$ gives $\le 13$ edges; $1 + 1 + 1$ gives $\le 9$ edges; a 6-vertex component gives $\le 15$ edges; uniformly, if all components have $t_c \le 2$, then $|E(H - U)| \le \sum t_c(2t_c + 1) \le 5 \sum t_c = 15 < 19$).
   - *(Omitted Step 2 — Why $C$ has no edges disjoint from $U' := V(K_0)$):* One must invoke **strong-cliquehood** of $C$: any edge $ab \in C$ disjoint from $U'$ has $|(N_G(a) \cup N_G(b)) \cap U'| \le 1 + 1 = 2$, leaving $\ge 5$ vertices in $U'$ spanning at least $\binom{5}{2} - 2 = 8 \ge 1$ edge $xy \in E(K_0) \subseteq C$ non-adjacent to $\{a, b\}$, contradiction.
   - *(Major Simplification — Direct `Step5Bipartite_Sharp` instead of `NO-3T HamAvg`!):* Once every $w \notin U'$ has $|N_G(w) \cap U'| \le 1$, any non-edge $xy \notin E(G)$ inside $U'$ has **$0$ common external neighbors** ($S_x^{\mathrm{ext}}(U') \cap S_y^{\mathrm{ext}}(U') = \emptyset$), so `Step5Bipartite_Sharp` immediately gives $\min(|N_x^{\mathrm{ext}}(U')|, |N_y^{\mathrm{ext}}(U')|) \le 2$ and hence $|C| \le 6\Delta - 12 < 7(\Delta - 3)$ for ALL $\Delta \ge 10$ (`66 < 70` at $\Delta = 13$)! Meanwhile, if $G[U'] = K_7$, then $|C| \le 21 + 7(\Delta - 6) = 7(\Delta - 3)$ directly AND $U'$ witnesses all 5 stability properties! Moreover, Hamilton-connectedness of every 7-vertex graph with $|E| \ge 19$ follows in **4 lines** via directed `KGen.weighted_cycle_ham_avg` on $n = 6$ (Section 4.2)!
3. **Wall 1 vs. Wall 2 cell-boundary clarification (`|U| = 4` row in C.1):**
   In `KGLOW.md`'s C.1 matrix, the row `|U| = 4, T = 3` shows Staircase threshold `14`. For the **remaining** cells with $|U| = 4$ — namely $(|U| = 4, T \in \{0, 1, 2\})$ — we do **not** use Staircase at all: they fall directly into the trivial **Strict-Deficit** bound $|C| \le 4\Delta + T(2T + 1) \le 4(13) + 10 = \mathbf{62} < 70$ (8 edges of slack!). Thus Wall 2 at $\Delta = 13$ only needs $d = 7 - |U| \in \{0, 1, 2\}$ (i.e., $|U| \in \{5, 6, 7\}$), where coarse $T \le d$ (`KGLow.no3T_master_ineq` and `KGLow.no3T_subset_compl_bound` unmodified!) passes with **zero failures** for BOTH $\delta = 0$ (min margin `+4` at $b = 0$, `+5` at $b \ge 1$) and $\delta = 1$ (min margin `+2` at $b = 0$, `+3` at $b \ge 1$)!
4. **Prerequisite check on `KGLow.Staircase_Realize`:**
   `KGLow.Staircase_Realize.c2k_of_staircase_simpleCycle_2k` states `hΔ : 4 * k - 2 ≤ Δ` (`14 ≤ Δ` at $k = 4$), even though the proof only requires `2 * k - 1 ≤ Δ` (`7 ≤ Δ` at $k = 4$). Re-deriving this in Section 6 confirms that `2 * k - 1 ≤ Δ` is exact with zero $\mathbb{N}$-subtraction underflow.

---

## 2. Complete Exhaustive Map of All 36 $(|U|, T)$ Cells ($|U| + T \le 7$) at $\Delta = 13$ (and $\Delta \ge 14$)

Since $|U| \ge 0$, $T \ge 0$, and $|U| + T \le 7$, there are exactly $\sum_{u = 0}^7 (8 - u) = 36$ integer pairs $(|U|, T)$. The table below accounts for **every single cell** at $\Delta = 13$ (target $|C| \le 70$) and $\Delta \ge 14$ (target $|C| \le 7(\Delta - 3)$, stability $|C| + (\Delta - 13) \ge 7(\Delta - 3) + 1$):

| Regime | Exact $(|U|, T)$ Cells Covered | Count | Proof Mechanism | Exact Bound at $\Delta = 13$ (vs. $70$) | Stability/Uniqueness Margin ($\Delta = 13$ eq. / $\Delta \ge 14$ stab.) |
|---|---|---:|---|---|---|
| **1. Wall 1A ($T \in \{4, 5, 6, 7\}$)** | $(0..3, 4)$, $(0..2, 5)$, $(0..1, 6)$, $(0, 7)$ | `10` | $h_{13} = [0,3,10,21,29,39,42,56]$ superadditive (`ex(9, C_8) ≤ 29` + CPW) | $T = 4$: $\le 68$ (`-2`); $T = 5$: $\le 65$ (`-5`); $T = 6$: $\le 55$ (`-15`); $T = 7$: $\le 56$ (`-14`) | **Refuted strictly** ($\ge 2 + T(\Delta - 13)$ slack for all $\Delta \ge 13$) |
| **2a. Wall 1B ($T = 3, |U| \le 3$)** | $(0, 3), (1, 3), (2, 3), (3, 3)$ | `4` | Trivial $|U|\Delta + 21$ | $\le 3(13) + 21 = 60$ (`-10`) | **Refuted strictly** (`-10` at $\Delta = 13$; $\le -13$ at $\Delta \ge 14$) |
| **2b. Wall 1B ($T = 3, |U| = 4$)** | $(4, 3)$ | `1` | Split on $|E(H - U)| \le 18$ vs. $\ge 19$: (i) $\le 18$: $4\Delta + 18 \le 7(\Delta - 3)$ (+ $K_{4, 4}$ refutation at $\Delta = 13, |C| = 70$); (ii) $\ge 19$: unique 7-vert component $U'$ is Hamilton-connected $\implies$ either $G[U'] = K_7$ (all 5 stability props, $|C| \le 7(\Delta - 3)$) or $|C| \le 6\Delta - 12$ | (i) $\le 70$ (`0`, eq. refuted by $K_{4, 7}$); (ii) $G[U'] = K_7 \implies \le 70$, else $\le 66$ (`-4`) | **Closes bound, $\Delta = 13$ eq. uniqueness, AND $\Delta \ge 14$ stability!** (Only $G[U'] = K_7$ survives, witnessing the 5 stability props!) |
| **3. Strict-Deficit ($T \le 2, |U| \le 4$)** | $\{0, 1, 2, 3, 4\} \times \{0, 1, 2\}$ | `15` | Trivial $|U|\Delta + T(2T + 1) \le 4\Delta + 10$ | $\le 4(13) + 10 = 62$ (`-8`) | **Refuted strictly** (`-8` at $\Delta = 13$; $\le -10$ at $\Delta \ge 14$) |
| **4. Wall 2 ($T \le 2, |U| \in \{5, 6, 7\}$)** | $(5, 0..2)$, $(6, 0..1)$, $(7, 0)$ | `6` | `NO-3T` Staircase ($k = 4, d \in \{0, 1, 2\}$, coarse $T \le d$, `Staircase_Realize_Low` $\Delta \ge 7$) | Refutes $|C| \ge 71$ (min margin `+4` at $b = 0$, `+5` at $b \ge 1$) | Refutes ALL except $(d = 0, T = 0, b = 0, G[U] = K_7)$ (min margin `+2` at $b = 0$, `+3` at $b \ge 1$), witnessing the 5 stability props! |
| **Total** | **All pairs $|U| + T \le 7$** | **`36`** | **100% exhaustive, mutually exclusive** | **Every cell $\le 70$** | **Only a 5-property $K_7$ core survives!** |

---

## 3. Small-Graph Theorem I: $\mathrm{ex}(7, P_7) = 15$ and $\mathrm{ex}(9, C_8) \le 29$

### 3.1 Lemma 3.1 (Exact $\mathrm{ex}(7, P_7) = 15$ via Hamiltonian Cycle Averaging)

**Lemma 3.1.** *Let $J = (W, E_J)$ be a finite simple graph on $|W| = 7$ vertices containing no $7$-vertex simple path $P_7$ (i.e., no Hamiltonian path). Then*
$$|E(J)| \le 15.$$
*(Sharpness: $K_6 \sqcup K_1$ on $7$ vertices has $\binom{6}{2} = 15$ edges and no $P_7$, so $\mathrm{ex}(7, P_7) = 15$.)*

**Proof.** Suppose for contradiction that $|E(J)| \ge 16$. Fix any bijection $e : \mathrm{Fin}\ 7 \simeq W$, and define the $\{0, 1\}$-weight matrix $w : \mathrm{Fin}\ 7 \times \mathrm{Fin}\ 7 \to \{0, 1\}$ by
$$w(a, b) := \begin{cases} 1 & \text{if } e(a)\,e(b) \in E(J), \\ 0 & \text{otherwise.} \end{cases}$$
Because $J$ is loopless, each edge $\{e(a), e(b)\} \in E(J)$ contributes $1$ to both $(a, b)$ and $(b, a)$, so by handshaking (`KGen.HamAvg.sum_erase_adj`):
$$\sum_{a \in \mathrm{Fin}\ 7} \sum_{b \in \mathrm{Fin}\ 7 \setminus \{a\}} w(a, b) = 2|E(J)| \ge 2 \cdot 16 = 32.$$
For every permutation $\pi \in S_7$ (the symmetric group on $\mathrm{Fin}\ 7$), let $\operatorname{hamWt}(w, \pi) := \sum_{i = 0}^{6} w(\pi(i), \pi((i + 1) \bmod 7))$. By `KGen.HamAvg.weighted_cycle_ham_avg` (at $n = 7 \ge 2$):
$$6 \sum_{\pi \in S_7} \operatorname{hamWt}(w, \pi) = 7! \sum_{a \in \mathrm{Fin}\ 7} \sum_{b \neq a} w(a, b) \ge 7! \cdot 32 > 7! \cdot 30 = 6 \cdot (7! \cdot 5).$$
Canceling the positive factor $6$ gives
$$\sum_{\pi \in S_7} \operatorname{hamWt}(w, \pi) > 7! \cdot 5 = |S_7| \cdot 5.$$
By the pigeonhole principle over the $7! > 0$ permutations in $S_7$, there exists a permutation $\pi_0 \in S_7$ such that $\operatorname{hamWt}(w, \pi_0) > 5$, i.e., $\operatorname{hamWt}(w, \pi_0) \ge 6$.

For each $i \in \mathrm{Fin}\ 7$, set $s_i := w(\pi_0(i), \pi_0((i + 1) \bmod 7)) \in \{0, 1\}$, and let $Z := \{i \in \mathrm{Fin}\ 7 : s_i = 0\}$. Since every $s_i \le 1$, we have
$$7 - |Z| = \sum_{i = 0}^6 s_i = \operatorname{hamWt}(w, \pi_0) \ge 6 \implies |Z| \le 1.$$
Choose an index $i_0 \in \mathrm{Fin}\ 7$ covering $Z$ (if $Z = \{z\}$, set $i_0 := z$; if $Z = \emptyset$, set $i_0 := 0$). Then for every $i \in \mathrm{Fin}\ 7$ with $i \neq i_0$, we have $s_i = 1$.

Now define the $7$-element vertex sequence
$$P := \bigl(v_0, v_1, v_2, v_3, v_4, v_5, v_6\bigr), \qquad v_t := e\bigl(\pi_0((i_0 + 1 + t) \bmod 7)\bigr) \quad (0 \le t \le 6).$$
- **Pairwise distinctness:** The map $t \mapsto (i_0 + 1 + t) \bmod 7$ is injective on $\{0, 1, \dots, 6\}$, and both $\pi_0$ and $e$ are bijections; hence $v_0, \dots, v_6$ are pairwise distinct.
- **Consecutive adjacencies:** For each $t \in \{0, 1, 2, 3, 4, 5\}$, set $k_t := (i_0 + 1 + t) \bmod 7 \in \mathrm{Fin}\ 7$. Because $1 \le 1 + t \le 6$, we have $1 + t \not\equiv 0 \pmod 7$, so $k_t \neq i_0$. Therefore $s_{k_t} = 1$, which means $w(\pi_0(k_t), \pi_0((k_t + 1) \bmod 7)) = 1$, i.e., $v_t v_{t + 1} \in E(J)$.

Hence $P$ is a $7$-vertex simple path in $J$, contradicting $P_7$-freeness. Therefore $|E(J)| \le 15$. $\blacksquare$

---

### 3.2 Theorem 3.2 (Elementary Proof of $\mathrm{ex}(9, C_8) \le 29$)

**Theorem 3.2.** *Let $K = (W, E_K)$ be a finite simple $C_8$-free graph on $n := |W| \le 9$ vertices. Then*
$$|E(K)| \le 29.$$

**Proof.** Split exhaustively on the maximum degree of $K$:
- **Case 1 ($\deg_K(v) \le 6$ for every $v \in W$):** By handshaking,
  $$2|E(K)| = \sum_{v \in W} \deg_K(v) \le 6 n \le 6 \cdot 9 = 54 \implies |E(K)| \le 27 \le 29.$$
- **Case 2 (there exists $v \in W$ with $d := \deg_K(v) \ge 7$):** Since $K$ is loopless and $n \le 9$, we have $d \in \{7, 8\}$. Let $N := N_K(v)$ ($|N| = d$) and $R := W \setminus (\{v\} \cup N)$, so $r := |R| = n - 1 - d \le 8 - d \in \{0, 1\}$.

  **Claim: The induced subgraph $K[N]$ contains no $7$-vertex simple path $P_7$.**
  Indeed, if $(x_0, x_1, \dots, x_6)$ were a $7$-vertex simple path in $K[N]$, then $v \notin N \supseteq \{x_0, \dots, x_6\}$ and $v x_0, x_6 v \in E(K)$, so $(v, x_0, x_1, x_2, x_3, x_4, x_5, x_6)$ would be a simple cycle of length $8$ in $K$, contradicting $C_8$-freeness.

  Partition $E(K)$ disjointly into:
  - edges incident to $v$: exact count $d$,
  - edges with both endpoints in $N$: exact count $|E(K[N])|$,
  - edges with one endpoint in $N$ and one in $R$: at most $d \cdot r$,
  - edges with both endpoints in $R$: at most $\binom{r}{2} = r(r - 1)/2$.

  Evaluate both values of $d \in \{7, 8\}$:
  - **Subcase 2a ($d = 7$, $r \le 1$):** Since $|N| = 7$ and $K[N]$ is $P_7$-free, **Lemma 3.1** gives $|E(K[N])| \le 15$. Moreover, $dr \le 7 \cdot 1 = 7$ and $\binom{r}{2} = 0$ (since $r \le 1$). Therefore
    $$|E(K)| \le 7 + 15 + 7 + 0 = 29.$$
  - **Subcase 2b ($d = 8$, $r = 0$):** Since $|N| = 8$ and $K[N]$ is $P_7$-free, `KGLow.K4_PathFree.two_mul_card_edges_le_of_no_path` (Lemma 9.2 of `PROOF_R1.md` at $\ell = 7$) gives $2|E(K[N])| \le (7 - 2) \cdot 8 = 40$, so $|E(K[N])| \le 20$. Since $r = 0$, $dr = 0$ and $\binom{r}{2} = 0$, giving
    $$|E(K)| \le 8 + 20 + 0 + 0 = 28 \le 29.$$

In every case, $|E(K)| \le 29$. $\blacksquare$

*(Remark: As verified via PySAT CEGAR in Section 9, the exact extremal number is $\mathrm{ex}(9, C_8) = 24$, attained by the block-clique $K_7 \cdot K_3$ sharing one cut-vertex; Theorem 3.2's bound $29$ already exceeds what is needed at $T = 4, |U| = 3, \Delta = 13$ by a full $+2$ edge margin since $3 \cdot 13 + 29 = 68 < 70$.)*

---

## 4. Small-Graph Theorem II: Dense $7$-Vertex Graphs, Hamilton-Connectedness, and the $7$-Vertex Core Dichotomy

### 4.1 Lemma 4.1 (Exact Classification of $7$-Vertex Graphs with $19..21$ Edges)

**Lemma 4.1.** *Up to graph isomorphism, there are exactly $4$ simple graphs $K$ on $7$ vertices with $|E(K)| \in \{19, 20, 21\}$: namely $K_7$ ($21$ edges), $K_7 - e$ ($20$ edges), $K_7 - P_3$ ($19$ edges), and $K_7 - 2K_2$ ($19$ edges).*

**Proof.** Let $K = (W, E_K)$ be a simple graph on $|W| = 7$ vertices, and let $\overline{K} = (W, E_{\overline{K}})$ be its complement. Since $\binom{7}{2} = 21$, we have $|E(\overline{K})| = 21 - |E(K)| \in \{0, 1, 2\}$.
1. **$|E(K)| = 21 \iff |E(\overline{K})| = 0$:** $\overline{K}$ has $0$ edges, so $K \cong K_7$ (unique up to isomorphism; degree sequence $(6, 6, 6, 6, 6, 6, 6)$; $1$ labeled graph).
2. **$|E(K)| = 20 \iff |E(\overline{K})| = 1$:** $\overline{K}$ has a single edge $e = \{a, b\}$ and $5$ isolated vertices. Any bijection mapping $\{a, b\}$ to $\{0, 1\}$ and $W \setminus \{a, b\}$ to $\{2, 3, 4, 5, 6\}$ is a graph isomorphism $K \cong K_7 - e$ (unique up to isomorphism; degree sequence $(6, 6, 6, 6, 6, 5, 5)$; $\binom{21}{1} = 21$ labeled graphs).
3. **$|E(K)| = 19 \iff |E(\overline{K})| = 2$:** Let $e_1, e_2$ be the two distinct edges of $\overline{K}$. Because $e_1 \neq e_2$ are $2$-element subsets of $W$, their intersection satisfies $|e_1 \cap e_2| \in \{0, 1\}$:
   - **Case $|e_1 \cap e_2| = 1$:** Write $e_1 = \{c, a\}$ and $e_2 = \{c, b\}$ with $a, b, c$ pairwise distinct. Then $\overline{K}$ consists of the $3$-vertex path $P_3 = (a, c, b)$ plus $4$ isolated vertices, so $K \cong K_7 - P_3$ (unique up to isomorphism; degree sequence $(6, 6, 6, 6, 5, 5, 4)$; $7 \binom{6}{2} = 105$ labeled graphs).
   - **Case $|e_1 \cap e_2| = 0$:** Write $e_1 = \{a_1, b_1\}$ and $e_2 = \{a_2, b_2\}$ with $a_1, b_1, a_2, b_2$ pairwise distinct. Then $\overline{K}$ consists of two disjoint edges $2K_2$ plus $3$ isolated vertices, so $K \cong K_7 - 2K_2$ (unique up to isomorphism; degree sequence $(6, 6, 6, 5, 5, 5, 5)$; $\frac{1}{2}\binom{7}{2}\binom{5}{2} = 105$ labeled graphs).

Check total labeled count: $1 + 21 + 105 + 105 = 232 = \binom{21}{0} + \binom{21}{1} + \binom{21}{2}$. Because the four degree sequences are pairwise distinct, the four isomorphism classes are pairwise non-isomorphic and exhaustive. $\blacksquare$

---

### 4.2 Theorem 4.2 (Uniform Directed-`HamAvg` Proof of Hamilton-Connectedness)

Rather than checking the $4$ isomorphism classes of Lemma 4.1 case by case, we give a single **4-line uniform proof** via `KGen.HamAvg.weighted_cycle_ham_avg` on $n = 6$ that simultaneously proves Hamilton-connectedness for **every** $7$-vertex graph with $|E(K)| \ge 19$ (requiring zero casework and zero brute-force enumeration in Lean!).

**Theorem 4.2 (Hamilton-Connectedness of Dense $7$-Vertex Graphs).**
*Let $K = (W, E_K)$ be a finite simple graph on $|W| = 7$ vertices with $|E(K)| \ge 19$. Then $K$ is **Hamilton-connected**: for every pair of distinct vertices $u, v \in W$, there exists a $7$-vertex simple path $(v_0, v_1, v_2, v_3, v_4, v_5, v_6)$ in $K$ with $v_0 = u$ and $v_6 = v$.*

**Proof.** Fix any distinct $u, v \in W$, and set $R := W \setminus \{u, v\}$, which has cardinality $|R| = 7 - 2 = 5$. Fix any bijection $e_R : \mathrm{Fin}\ 5 \simeq R$.

Define a (non-symmetric) $\{0, 1\}$-weight function $w : \mathrm{Fin}\ 6 \times \mathrm{Fin}\ 6 \to \{0, 1\}$ where index $0 \in \mathrm{Fin}\ 6$ represents the virtual glued endpoint $(v \to u)$ (outgoing edges follow $u$, incoming edges follow $v$) and indices $1, 2, 3, 4, 5 \in \mathrm{Fin}\ 6$ correspond to $r_i := e_R(i - 1) \in R$:
$$
w(a, b) := \begin{cases}
0 & \text{if } a = b, \\
\mathbf{1}[u\, r_b \in E(K)] & \text{if } a = 0,\; b \in \{1, \dots, 5\}, \\
\mathbf{1}[r_a\, v \in E(K)] & \text{if } a \in \{1, \dots, 5\},\; b = 0, \\
\mathbf{1}[r_a\, r_b \in E(K)] & \text{if } a, b \in \{1, \dots, 5\},\; a \neq b.
\end{cases}
$$

**Step 1 (Exact Handshaking Identity for $\sum_{a \neq b} w(a, b)$):**
Group the sum over all $a \neq b \in \mathrm{Fin}\ 6$ by the vertex $r \in R$:
$$\begin{aligned}
\sum_{a \in \mathrm{Fin}\ 6} \sum_{b \in \mathrm{Fin}\ 6 \setminus \{a\}} w(a, b)
&= \sum_{b = 1}^{5} w(0, b) + \sum_{a = 1}^{5} w(a, 0) + \sum_{a = 1}^{5} \sum_{b \in \{1..5\} \setminus \{a\}} w(a, b) \\
&= \sum_{r \in R} \mathbf{1}[u r \in E(K)] + \sum_{r \in R} \mathbf{1}[r v \in E(K)] + \sum_{r \in R} \sum_{r' \in R \setminus \{r\}} \mathbf{1}[r r' \in E(K)] \\
&= \sum_{r \in R} \Bigl(\mathbf{1}[r u \in E(K)] + \mathbf{1}[r v \in E(K)] + \sum_{r' \in R \setminus \{r\}} \mathbf{1}[r r' \in E(K)]\Bigr) \\
&= \sum_{r \in R} \deg_K(r),
\end{aligned}$$
where the last equality holds because $W \setminus \{r\} = \{u\} \sqcup \{v\} \sqcup (R \setminus \{r\})$ for every $r \in R$, and $K$ is undirected and loopless.

**Step 2 (Lower Bound $\ge 26$):**
Because $K$ is a simple graph on $7$ vertices, every vertex has degree at most $7 - 1 = 6$, so $\deg_K(u) \le 6$ and $\deg_K(v) \le 6$. By handshaking on $K$ (`K.sum_degrees_eq_twice_card_edges`), since $W = \{u\} \sqcup \{v\} \sqcup R$ with $u \neq v$:
$$\sum_{r \in R} \deg_K(r) = \sum_{x \in W} \deg_K(x) - \deg_K(u) - \deg_K(v) = 2|E(K)| - \deg_K(u) - \deg_K(v) \ge 2 \cdot 19 - 6 - 6 = 26.$$

**Step 3 (Directed Hamiltonian Averaging on $\mathrm{Fin}\ 6$):**
Note that `KGen.HamAvg.weighted_cycle_ham_avg` holds for **any** function $w : \mathrm{Fin}\ n \to \mathrm{Fin}\ n \to \mathbb{N}$ ($n \ge 2$), with **no** symmetry requirement on $w$. Applying it at $n = 6$:
$$5 \sum_{\pi \in S_6} \operatorname{hamWt}(w, \pi) = 6! \sum_{a \in \mathrm{Fin}\ 6} \sum_{b \neq a} w(a, b) \ge 6! \cdot 26 > 6! \cdot 25 = 5 \cdot (6! \cdot 5).$$
Canceling $5 > 0$ yields $\sum_{\pi \in S_6} \operatorname{hamWt}(w, \pi) > 6! \cdot 5 = |S_6| \cdot 5$. By pigeonhole over the $6! = 720$ permutations $\pi \in S_6$, there exists $\pi_0 \in S_6$ with $\operatorname{hamWt}(w, \pi_0) \ge 6$.

**Step 4 (Extracting the $7$-Vertex $(u, v)$-Path):**
Since $\operatorname{hamWt}(w, \pi_0) = \sum_{i = 0}^{5} w(\pi_0(i), \pi_0((i + 1) \bmod 6)) \ge 6$ and every $w(a, b) \le 1$, **every** term in the sum must equal $1$:
$$w\bigl(\pi_0(i),\; \pi_0((i + 1) \bmod 6)\bigr) = 1 \qquad \text{for all } i \in \mathrm{Fin}\ 6.$$
Let $k_0 := \pi_0^{-1}(0) \in \mathrm{Fin}\ 6$, and define $p_t := \pi_0((k_0 + t) \bmod 6) \in \mathrm{Fin}\ 6$ for $t \in \{0, 1, 2, 3, 4, 5\}$. Then $p_0 = 0$, and $p_1, p_2, p_3, p_4, p_5$ are pairwise distinct elements of $\{1, 2, 3, 4, 5\}$ (since $\pi_0$ is a bijection). Define the $7$-element vertex sequence in $W$:
$$P := \bigl(u,\; r_{p_1},\; r_{p_2},\; r_{p_3},\; r_{p_4},\; r_{p_5},\; v\bigr).$$
- **Pairwise distinctness:** $u \neq v$, $\{u, v\} \cap R = \emptyset$, and $r_{p_1}, \dots, r_{p_5} \in R$ are pairwise distinct since $e_R$ is a bijection.
- **Consecutive adjacencies in $K$:**
  - $w(p_0, p_1) = w(0, p_1) = 1 \implies u\, r_{p_1} \in E(K)$;
  - for $t \in \{1, 2, 3, 4\}$, $w(p_t, p_{t+1}) = 1 \implies r_{p_t}\, r_{p_{t+1}} \in E(K)$;
  - $w(p_5, p_0) = w(p_5, 0) = 1 \implies r_{p_5}\, v \in E(K)$.

Thus $P$ is a $7$-vertex simple path in $K$ from $u$ to $v$. $\blacksquare$

*(Note: The exact same bound shows every $7$-vertex graph with $|E(K)| \ge 19$ has at least $24$ — and by exhaustive check in Section 9, at least $36$ — distinct Hamiltonian $(u, v)$-paths between every pair $u \neq v$.)*

---

### 4.3 Corollary 4.3 and Theorem 4.4 (The $7$-Vertex Dense Core Dichotomy)

**Corollary 4.3 (Exterior Neighborhood Bound).** *Let $G = (V, E)$ be a $C_8$-free finite simple graph, $U' \subseteq V$ with $|U'| = 7$, and $K_0 \le G[U']$ a subgraph on $U'$ with $|E(K_0)| \ge 19$. Then every vertex $w \in V \setminus U'$ satisfies*
$$|N_G(w) \cap U'| \le 1.$$

**Proof.** Suppose for contradiction some $w \in V \setminus U'$ has two distinct $G$-neighbors $u, v \in U'$. By Theorem 4.2 applied to $K_0$ on $U'$ ($|U'| = 7$, $|E(K_0)| \ge 19$), there exists a $7$-vertex simple path $(u = v_0, v_1, v_2, v_3, v_4, v_5, v_6 = v)$ in $K_0 \subseteq G$. Since $w \notin U'$ and $v_0, \dots, v_6 \in U'$ are pairwise distinct, and $w u \in E(G)$ and $v w \in E(G)$, the $8$-vertex sequence $(w, v_0, v_1, v_2, v_3, v_4, v_5, v_6)$ is a simple $8$-cycle in $G$, contradicting $C_8$-freeness. $\blacksquare$

**Theorem 4.4 (Dense $7$-Vertex Strong-Clique Core Dichotomy).**
*Let $G = (V, E)$ be a $C_8$-free finite simple graph with $\Delta(G) \le \Delta$ ($\Delta \ge 6$), let $C \subseteq E(G)$ be a strong clique in $G$, and let $U' \subseteq V$ satisfy $|U'| = 7$ and $|C_{\mathrm{in}}(U')| \ge 19$. Then:*
1. *(Every edge of $C$ meets $U'$):* $\forall e \in C,\; \exists u \in U',\; u \in e$.
2. *(Exact Dichotomy):* Either:
   - **(A) Complete $K_7$ Core:** $G[U'] = K_7$, and $U'$ satisfies all five structural stability properties of Theorem 2: $|U'| = 7$, $G[U'] = K_7$, every $e \in C$ meets $U'$, every $w \notin U'$ has $|N_G(w) \cap U'| \le 1$, and every $u \in U'$ has $|N_u^{\mathrm{ext}}(U')| \le \Delta - 6$; in particular,
     $$|C| \le 21 + 7(\Delta - 6) = 7(\Delta - 3);$$
   - **(B) Non-Complete Core Drop:** $G[U'] \neq K_7$, and
     $$|C| \le 6\Delta - 12.$$

**Proof.** Let $K_0 := (U', C_{\mathrm{in}}(U')) \le G[U']$, which has $|U'| = 7$ and $|E(K_0)| = |C_{\mathrm{in}}(U')| \ge 19$. By Corollary 4.3, every $w \in V \setminus U'$ satisfies $|N_G(w) \cap U'| \le 1$.

- **Proof of (1) (Every $e \in C$ meets $U'$):**
  Suppose for contradiction there exists $e = ab \in C$ with $a \notin U'$ and $b \notin U'$. Define $A := (N_G(a) \cup N_G(b)) \cap U'$. By Corollary 4.3, $|N_G(a) \cap U'| \le 1$ and $|N_G(b) \cap U'| \le 1$, so $|A| \le 2$. Let $Z := U' \setminus A$; then $|Z| = |U'| - |A| \ge 7 - 2 = 5$.
  The number of distinct unordered pairs inside $Z$ is $\binom{|Z|}{2} \ge \binom{5}{2} = 10$. Meanwhile, the number of distinct unordered pairs inside $U'$ NOT belonging to $C_{\mathrm{in}}(U')$ is $\binom{7}{2} - |C_{\mathrm{in}}(U')| \le 21 - 19 = 2$. Since $10 > 2$, at least $10 - 2 = 8 \ge 1$ unordered pair $xy$ inside $Z$ belongs to $C_{\mathrm{in}}(U') \subseteq C$.
  Since $x, y \in Z \subseteq U'$ and $a, b \notin U'$, we have $\{x, y\} \cap \{a, b\} = \emptyset$. By definition of $Z = U' \setminus A$, neither $x$ nor $y$ is adjacent in $G$ to either $a$ or $b$. Thus $xy \in C$ and $ab \in C$ have line-graph distance $> 2$ in $L(G)$, contradicting that $C$ is a strong clique in $G$. Hence every $e \in C$ meets $U'$.

- **Proof of (2) (Dichotomy on $G[U']$):**
  By (1), $C$ partitions disjointly into $C_{\mathrm{in}}(U')$ and $C_{\mathrm{cross}}(U')$, where $|C_{\mathrm{cross}}(U')| = \sum_{u \in U'} |N_u^{\mathrm{ext}}(U')|$.
  - **Case A ($G[U'] = K_7$, i.e., $\forall x, y \in U', x \neq y \implies xy \in E(G)$):**
    For each $u \in U'$, the sets $U' \setminus \{u\}$ (size $6$) and $N_u^{\mathrm{ext}}(U')$ (disjoint from $U'$) are both subsets of $N_G(u)$, so $6 + |N_u^{\mathrm{ext}}(U')| \le \deg_G(u) \le \Delta$, i.e., $|N_u^{\mathrm{ext}}(U')| \le \Delta - 6$. Thus all five stability properties hold for $U'$, and
    $$|C| = |C_{\mathrm{in}}(U')| + \sum_{u \in U'} |N_u^{\mathrm{ext}}(U')| \le \binom{7}{2} + 7(\Delta - 6) = 21 + 7\Delta - 42 = 7(\Delta - 3).$$
  - **Case B ($G[U'] \neq K_7$, i.e., $\exists x, y \in U'$ with $x \neq y$ and $xy \notin E(G)$):**
    For any $w \in V \setminus U'$, Corollary 4.3 gives $|N_G(w) \cap U'| \le 1$, so $w$ cannot be adjacent in $G$ to both $x$ and $y$. Therefore
    $$|S_x^{\mathrm{ext}}(U') \cap S_y^{\mathrm{ext}}(U')| = 0.$$
    Applying `KGLow.Step5Bipartite_Sharp.common_neighbors_ge_of_nonadj_sharp` at $k = 4$ (Lemma 5.1 of `PROOF_R1.md`: cut $\le k - 2 = 2$) to the non-adjacent pair $x, y \in U'$ yields
    $$\min\!\bigl(|N_x^{\mathrm{ext}}(U')|,\; |N_y^{\mathrm{ext}}(U')|\bigr) \le |S_x^{\mathrm{ext}}(U') \cap S_y^{\mathrm{ext}}(U')| + 2 = 2.$$
    Without loss of generality (swapping $x$ and $y$ if needed), assume $|N_x^{\mathrm{ext}}(U')| \le 2$.
    Let $d_u := \deg_{G[U']}(u)$ for each $u \in U'$.
    - Since $y \in U' \setminus \{x\}$ is non-adjacent to $x$, we have $d_x \le (7 - 1) - 1 = 5$.
    - For every $u \in U' \setminus \{x\}$ ($6$ vertices), $N_G(u) \cap U'$ and $N_u^{\mathrm{ext}}(U')$ are disjoint subsets of $N_G(u)$, so $|N_u^{\mathrm{ext}}(U')| + d_u \le \deg_G(u) \le \Delta$.
    - Summing over all $u \in U' \setminus \{x\}$ and adding $|N_x^{\mathrm{ext}}(U')| \le 2$:
      $$|C_{\mathrm{cross}}(U')| + \sum_{u \in U' \setminus \{x\}} d_u \le 6\Delta + 2.$$
    - By handshaking on $G[U']$, $\sum_{u \in U' \setminus \{x\}} d_u = 2|E(G[U'])| - d_x \ge 2|E(G[U'])| - 5$.
    - Since $C_{\mathrm{in}}(U') \subseteq E(G[U'])$, we have $19 \le |C_{\mathrm{in}}(U')| \le |E(G[U'])|$.
    Combining these inequalities:
    $$|C| = |C_{\mathrm{in}}(U')| + |C_{\mathrm{cross}}(U')| \le |E(G[U'])| + \bigl(6\Delta + 2 - (2|E(G[U'])| - 5)\bigr) = 6\Delta + 7 - |E(G[U'])| \le 6\Delta + 7 - 19 = 6\Delta - 12. \quad \blacksquare$$

---

## 5. Wall 1 Closure ($T \in \{3, 4, 5, 6, 7\}$, All 15 Cells)

### 5.1 Proposition 5.1 (Wall 1A: $T \in \{4, 5, 6, 7\}$, 10 Cells)

Define the $k = 4$ exterior edge-bound function $h_{13} : \{0, 1, \dots, 7\} \to \mathbb{N}$ by
$$h_{13}(0..7) := [0,\; 3,\; 10,\; 21,\; 29,\; 39,\; 42,\; 56].$$

**Lemma 5.1 (Component Bound & Superadditivity of $h_{13}$).**
1. *For every $C_8$-free finite simple graph $K$ with $t := \lfloor |V(K)| / 2 \rfloor \le 7$, $|E(K)| \le h_{13}(t)$.*
2. *For all integers $a, b \ge 0$ with $a + b \le 7$, $h_{13}(a) + h_{13}(b) \le h_{13}(a + b)$.*
3. *Consequently, for every $C_8$-free $G$, strong clique $C \subseteq E(G)$, $H = (V, C)$, and $U \subseteq V$ with $T := \mathrm{compHalfSum}(H, U) \le 7$, we have $|E(H - U)| \le h_{13}(T)$.*

**Proof.**
1. Split on $t \in \{0, \dots, 7\}$:
   - $t \in \{0, 1, 2, 3\}$: $|V(K)| \le 2t + 1$, so $|E(K)| \le \binom{2t+1}{2} = t(2t + 1) = h_{13}(t)$.
   - $t = 4$: $|V(K)| \le 9$, so **Theorem 3.2** gives $|E(K)| \le 29 = h_{13}(4)$.
   - $t \in \{5, 6, 7\}$: `KGLow.CliquePaddedWoodall.card_edges_le_hCPW_component` (using unconditional `KGLow.Woodall_Thm4.woodall_thm4_c2kfree` at $k = 4$) gives $|E(K)| \le h_{\mathrm{cpw}}(4, t) \in \{39, 42, 56\} = h_{13}(t)$.
2. By symmetry assume $0 \le a \le b$ and $a + b \le 7$:
   - $a = 0$: $0 + h_{13}(b) = h_{13}(b)$.
   - $a + b \le 3$: $(a + b)(2a + 2b + 1) - a(2a + 1) - b(2b + 1) = 4ab \ge 0$.
   - $a + b = 4$: $(1, 3): 3 + 21 = 24 \le 29$; $(2, 2): 10 + 10 = 20 \le 29$.
   - $a + b = 5$: $(1, 4): 3 + 29 = 32 \le 39$; $(2, 3): 10 + 21 = 31 \le 39$.
   - $a + b = 6$: $(1, 5): 3 + 39 = 42 \le 42$; $(2, 4): 10 + 29 = 39 \le 42$; $(3, 3): 21 + 21 = 42 \le 42$.
   - $a + b = 7$: $(1, 6): 3 + 42 = 45 \le 56$; $(2, 5): 10 + 39 = 49 \le 56$; $(3, 4): 21 + 29 = 50 \le 56$.
3. Immediate induction on $\operatorname{comp}(H - U)$ from (1) and (2) using $|E(H - U)| = \sum_{K \in \operatorname{comp}(H - U)} |E(K)|$ and $h_{13}(0) = 0$. $\blacksquare$

**Proposition 5.2 (Wall 1A: Strict Refutation of $T \in \{4, 5, 6, 7\}$ for All $\Delta \ge 13$).**
*Let $\Delta \ge 13$, $G$ be $C_8$-free with $\Delta(G) \le \Delta$, $C \subseteq E(G)$, and $U \subseteq V$ satisfy $|U| + T \le 7$ and $4 \le T \le 7$. Then*
$$|C| + |E(G[U])| + (7 - T - |U|)\Delta + T(\Delta - 13) + 2 \le 7(\Delta - 3).$$
*In particular, $|C| \le 7(\Delta - 3) - 2 < 7(\Delta - 3)$ at $\Delta = 13$, and $|C| + (\Delta - 13) \le 7(\Delta - 3) - 2 < 7(\Delta - 3)$ for all $\Delta \ge 14$.*

**Proof.** By `KGLow.No3T_Accounting.card_edgeFinset_add_inducedEdges_le_delGraph` and Lemma 5.1(3),
$$|C| + |E(G[U])| + (7 - T - |U|)\Delta + T(\Delta - 13) \le (7 - T)\Delta + h_{13}(T) + T(\Delta - 13) = 7\Delta - 13T + h_{13}(T).$$
Evaluating $7(\Delta - 3) - (7\Delta - 13T + h_{13}(T)) = 13T - h_{13}(T) - 21$ for all four values $T \in \{4, 5, 6, 7\}$:
- $T = 4$: $52 - 29 - 21 = 2 \ge 2$;
- $T = 5$: $65 - 39 - 21 = 5 \ge 2$;
- $T = 6$: $78 - 42 - 21 = 15 \ge 2$;
- $T = 7$: $91 - 56 - 21 = 14 \ge 2$.

Thus the inequality holds with exact slack $\ge 2 + T(\Delta - 13)$ in all $10$ cells. For $\Delta \ge 14$, since $T \ge 4 \ge 1$, $\Delta - 13 \le T(\Delta - 13)$, giving $|C| + (\Delta - 13) + 2 \le 7(\Delta - 3)$. $\blacksquare$

---

### 5.2 Lemma 5.3 and Proposition 5.4 (Wall 1B: $T = 3$, 5 Cells)

First we prove the 4-line $K_{4, 4}$ refutation of the unique boundary equality cell $(|U| = 4, T = 3, |E(H - U)| = 18, |C| = 70, \Delta = 13)$ needed for exact uniqueness at $\Delta = 13$:

**Lemma 5.3 ($K_{4, 4}$ Refutation of $|U| = 4, |E(H - U)| = 18, |C| = 70$ at $\Delta = 13$).**
*Let $G$ be $C_8$-free with $\Delta(G) \le 13$, $C \subseteq E(G)$ be a strong clique in $G$, and $U \subseteq V$ satisfy $|U| = 4$ and $|E(H - U)| \le 18$. Then $|C| \le 69 < 70$.*

**Proof.** Suppose for contradiction that $|C| \ge 70$. By `KGLow.No3T_Accounting.card_edgeFinset_add_inducedEdges_le_delGraph`,
$$70 + |E(G[U])| \le |C| + |E(G[U])| \le 4 \cdot 13 + |E(H - U)| \le 52 + 18 = 70,$$
which forces $|E(G[U])| = 0$ (so $U$ is an independent set in $G$, hence $C_{\mathrm{in}}(U) = \emptyset$) and $|E(H - U)| = 18$. Partitioning $C = C_{\mathrm{cross}}(U) \sqcup E(H - U)$ gives
$$\sum_{u \in U} |N_u^{\mathrm{ext}}(U)| = |C_{\mathrm{cross}}(U)| = |C| - |E(H - U)| \ge 70 - 18 = 52 = 4 \cdot 13.$$
Because every $u \in U$ satisfies $|N_u^{\mathrm{ext}}(U)| \le |S_u^{\mathrm{ext}}(U)| \le \deg_G(u) \le 13$ and $|U| = 4$, equality must hold at every vertex:
$$|N_u^{\mathrm{ext}}(U)| = |S_u^{\mathrm{ext}}(U)| = 13 \qquad \text{for every } u \in U.$$
Fix any vertex $u_0 \in U$. For each of the $3$ vertices $u \in U \setminus \{u_0\}$, we have $u \neq u_0$ and $u_0 u \notin E(G)$ (since $|E(G[U])| = 0$). Applying `KGLow.Step5Bipartite_Sharp.common_neighbors_ge_of_nonadj_sharp` at $k = 4$:
$$|S_{u_0}^{\mathrm{ext}}(U) \cap S_u^{\mathrm{ext}}(U)| \ge \min(|N_{u_0}^{\mathrm{ext}}(U)|, |N_u^{\mathrm{ext}}(U)|) - 2 = 13 - 2 = 11.$$
Hence $|S_{u_0}^{\mathrm{ext}}(U) \setminus S_u^{\mathrm{ext}}(U)| = 13 - |S_{u_0}^{\mathrm{ext}}(U) \cap S_u^{\mathrm{ext}}(U)| \le 2$ for each $u \in U \setminus \{u_0\}$. Define the common external neighborhood
$$W := \bigcap_{u \in U} S_u^{\mathrm{ext}}(U) = \{w \in V \setminus U : \forall u \in U,\; uw \in E(G)\}.$$
By the union bound over $U \setminus \{u_0\}$ (cardinality $3$):
$$|S_{u_0}^{\mathrm{ext}}(U) \setminus W| = \left|\bigcup_{u \in U \setminus \{u_0\}} \bigl(S_{u_0}^{\mathrm{ext}}(U) \setminus S_u^{\mathrm{ext}}(U)\bigr)\right| \le \sum_{u \in U \setminus \{u_0\}} 2 = 6,$$
so $|W| \ge |S_{u_0}^{\mathrm{ext}}(U)| - 6 = 13 - 6 = 7 \ge 4$. Since $U$ (size $4$) and $W$ (size $\ge 4$) are disjoint and every vertex of $U$ is adjacent in $G$ to every vertex of $W$, `KGen.Step5Bipartite.complete_bipartite_isCycle_two_mul` at $k = 4$ yields a simple $8$-cycle in $G$, contradicting $C_8$-freeness. $\blacksquare$

**Proposition 5.4 (Wall 1B: Complete Closure of $T = 3, |U| \le 4$ for All $\Delta \ge 13$).**
*Let $\Delta \ge 13$, $G$ be $C_8$-free with $\Delta(G) \le \Delta$, $C \subseteq E(G)$ be a strong clique in $G$, and $U \subseteq V$ satisfy $|U| + T \le 7$ and $T = 3$ (so $|U| \le 4$). Then:*
1. *(Bound — Theorem 1):* $|C| \le 7(\Delta - 3)$.
2. *(Stability / Uniqueness — Theorems 2 & 3):* If either ($\Delta = 13$ and $|C| = 70$) OR ($\Delta \ge 14$ and $|C| \ge 6\Delta - 7$), then there exists a $7$-element subset $U' \subseteq V$ satisfying all five structural stability properties of Theorem 2.

**Proof.** Split into three mutually exclusive and exhaustive cases:
- **Case 1 ($|U| \le 3$):** By `KGen.UnifiedAccounting.card_edgeFinset_le_of_decomp`, $|E(H - U)| \le T(2T + 1) = 3 \cdot 7 = 21$, so
  $$|C| \le 3\Delta + 21.$$
  - For $\Delta \ge 13$: $7(\Delta - 3) - (3\Delta + 21) = 4\Delta - 42 \ge 4(13) - 42 = 10 > 0$, so $|C| \le 7(\Delta - 3) - 10 < 7(\Delta - 3)$ (refutes $|C| \ge 70$ at $\Delta = 13$).
  - For $\Delta \ge 14$: $(6\Delta - 7) - (3\Delta + 21) = 3\Delta - 28 \ge 3(14) - 28 = 14 > 0$, so $|C| < 6\Delta - 7$ (refutes stability at $\Delta \ge 14$).
- **Case 2 ($|U| = 4$ and $|E(H - U)| \le 18$):** By `KGLow.No3T_Accounting.card_edgeFinset_add_inducedEdges_le_delGraph`,
  $$|C| \le 4\Delta + |E(H - U)| \le 4\Delta + 18.$$
  - For $\Delta \ge 13$: $7(\Delta - 3) - (4\Delta + 18) = 3\Delta - 39 = 3(\Delta - 13) \ge 0$, so $|C| \le 7(\Delta - 3)$ (proving (1)).
  - At $\Delta = 13$: Lemma 5.3 proves $|C| \le 69 < 70$, so $|C| = 70$ is impossible.
  - For $\Delta \ge 14$: $(6\Delta - 7) - (4\Delta + 18) = 2\Delta - 25 \ge 2(14) - 25 = 3 > 0$, so $|C| < 6\Delta - 7$, impossible.
- **Case 3 ($|U| = 4$ and $|E(H - U)| \ge 19$):**
  Recall $T = \sum_{c \in \operatorname{comp}(H - U)} t_c = 3$, where $t_c := \lfloor |V(c)| / 2 \rfloor$, and $|E(H - U)| = \sum_{c} |E(c)| \le \sum_{c} t_c(2t_c + 1)$.
  - **Claim: There exists a component $c_0 \in \operatorname{comp}(H - U)$ with $t_{c_0} = 3$.**
    Indeed, if every component $c$ had $t_c \le 2$, then $2t_c + 1 \le 5$ for every $c$, so
    $$|E(H - U)| \le \sum_{c} t_c(2t_c + 1) \le 5 \sum_{c} t_c = 5 T = 15 < 19,$$
    contradiction!
  - Since $\sum_{c} t_c = 3$ and $t_{c_0} = 3$, every other component $c \neq c_0$ satisfies $t_c = 0$, hence $|V(c)| \le 1$ and $|E(c)| = 0$. Therefore $|E(c_0)| = |E(H - U)| \ge 19$.
  - Since $\lfloor |V(c_0)| / 2 \rfloor = 3$, we have $|V(c_0)| \in \{6, 7\}$. If $|V(c_0)| = 6$, then $|E(c_0)| \le \binom{6}{2} = 15 < 19$, contradiction. Thus $|V(c_0)| = 7$.
  - Let $U' := V(c_0) \subseteq V \setminus U$ ($|U'| = 7$). Because $c_0$ is an induced component of $H - U$, every edge of $c_0$ belongs to $C_{\mathrm{in}}(U')$, so $|C_{\mathrm{in}}(U')| \ge |E(c_0)| \ge 19$.
  - Apply **Theorem 4.4** to $U'$:
    - In **Outcome (A)** ($G[U'] = K_7$): $U'$ satisfies all five stability properties of Theorem 2 AND $|C| \le 7(\Delta - 3)$ — establishing both (1) and (2) directly!
    - In **Outcome (B)** ($G[U'] \neq K_7$): $|C| \le 6\Delta - 12$.
      - For $\Delta \ge 13$: $7(\Delta - 3) - (6\Delta - 12) = \Delta - 9 \ge 4 > 0$, establishing (1) and ruling out $|C| = 70$ at $\Delta = 13$ (since $66 < 70$).
      - For $\Delta \ge 14$: $(6\Delta - 7) - (6\Delta - 12) = 5 > 0$, ruling out $|C| \ge 6\Delta - 7$.

In all three cases, both (1) and (2) hold. $\blacksquare$

---

## 6. Strict-Deficit and Wall 2 Closure ($T \in \{0, 1, 2\}$, All 21 Remaining Cells)

### 6.1 Lemma 6.1 (Strict-Deficit: $T \le 2$ and $|U| \le 4$, 15 Cells)

**Lemma 6.1.** *Let $\Delta \ge 13$, $0 \le T \le 2$, and $0 \le |U| \le 4$. Then*
$$|U|\Delta + T(2T + 1) + (\Delta - 13) + 8 \le 7(\Delta - 3).$$
*In particular, since $|C| \le |U|\Delta + T(2T + 1)$ (`KGen.UnifiedAccounting.card_edgeFinset_le_of_decomp`):*
- *at $\Delta = 13$: $|C| \le 62 \le 70 - 8 < 70$ (refutes both $|C| \ge 71$ and $|C| = 70$);*
- *at $\Delta \ge 14$: $|C| + (\Delta - 13) \le 7(\Delta - 3) - 8 < 7(\Delta - 3)$ (refutes stability $|C| \ge 6\Delta - 7$).*

**Proof.** Since $|U| \le 4$ and $T \le 2$, we have $|U|\Delta \le 4\Delta$ and $T(2T + 1) \le 2 \cdot 5 = 10$. Compute the exact difference:
$$7(\Delta - 3) - \bigl(4\Delta + 10 + (\Delta - 13) + 8\bigr) = (7\Delta - 21) - (5\Delta + 5) = 2\Delta - 26 = 2(\Delta - 13) \ge 0$$
for every $\Delta \ge 13$. Hence $|U|\Delta + T(2T + 1) + (\Delta - 13) + 8 \le 7(\Delta - 3)$. $\blacksquare$

*(Note: This closes all $15$ cells $\{0, 1, 2, 3, 4\} \times \{0, 1, 2\}$, including $(4, 0), (4, 1), (4, 2)$ which `KGLOW.md` §C.1 had grouped into the $|U| = 4$ Wall 2 row.)*

---

### 6.2 Lemma 6.2 (Relaxed Staircase Realization for $\Delta \ge 2k - 1$)

**Lemma 6.2 (`Staircase_Realize_Low`).** *Let $k \ge 3$, $\Delta \ge 2k - 1$ (in particular $k = 4, \Delta \ge 7$, covering $\Delta \ge 13$!), $G$ be $C_{2k}$-free with $\Delta(G) \le \Delta$, $C \subseteq E(G)$ be a strong clique in $G$, and $U \subseteq V$. Suppose $m \ge 3$ and $u : \mathrm{Fin}\ m \hookrightarrow U$ is staircase-valid:*
$$\forall a \in \mathrm{Fin}\ m,\qquad f(u_a) \le \max\bigl(\Delta - 2k + 2,\; \Delta - k - 2(m - 1 - a)\bigr),$$
*where $f(x) := \deg_{G[U]}(x) + (\Delta - \deg_G(x)) + |S_x^{\mathrm{ext}}(U) \setminus N_x^{\mathrm{ext}}(U)|$. Then the $\{1, 2\}$-weighted complete graph $(K_m, w)$ (weight $1$ on $G$-edges, $2$ on non-edges) contains **no** simple cycle of length $L \in [3, m]$ and exact weight $2k$.*

**Proof.** Identical line-by-line to Lemma 6.1 of `PROOF_R1.md` (`KGLow.Staircase_Realize.c2k_of_staircase_simpleCycle_2k`), verifying the exact $\mathbb{N}$-subtraction range at the **only** step that uses $\Delta$:
- Let $e_0, \dots, e_{r-1}$ ($r \le k$) be the Blue steps of the weight-$2k$ simple cycle sorted by non-increasing key $\kappa(e_t) := \max(c_{e_t}, c_{(e_t + 1)\bmod L})$.
- Claim 1 (`κ(e_t) + ⌊t/2⌋ ≤ m - 1`) uses zero $\Delta$.
- Claim 2: for $0 \le t < r \le k$, set $q := \lfloor t / 2 \rfloor$. Since $t \le k - 1$, we have $2q \le k - 1$, hence
  $$k + 2q \le 2k - 1 \le \Delta \qquad \text{and} \qquad 2k - 2 < 2k - 1 \le \Delta.$$
  Therefore neither $\Delta - (2k - 2)$ nor $\Delta - (k + 2q)$ underflows in $\mathbb{N}$! If $x \in \mathrm{Fin}\ m$ satisfies $m - 1 - x \ge q$, then in $\mathbb{N}$:
  $$f(u_x) \le \max\bigl(\Delta - 2k + 2,\; \Delta - k - 2(m - 1 - x)\bigr) \le \max\bigl(\Delta - 2k + 2,\; \Delta - k - 2q\bigr).$$
  Combining with $|N_{u_x}^{\mathrm{ext}}(U)| + f(u_x) = \Delta$ (`KGLow.No3T_Compl.card_extNbrs_add_scoreF_eq`) gives
  $$|N_{u_x}^{\mathrm{ext}}(U)| \ge \min(2k - 2,\; k + 2q)$$
  without $\mathbb{N}$-subtraction discrepancy! Applying `KGLow.Step5Bipartite_Sharp.common_neighbors_ge_of_nonadj_sharp` gives $|S_{u_a}^{\mathrm{ext}}(U) \cap S_{u_b}^{\mathrm{ext}}(U)| \ge \min(k,\; 2q + 2) \ge t + 1$.
- Finally `KGLow.Staircase_Expand.c2k_of_simpleCycle_2k_list` (which has zero $\Delta$ hypothesis) produces a simple $C_{2k}$ in $G$, contradiction! $\blacksquare$

---

### 6.3 Lemma 6.3 (Exact Wall 2 Arithmetic at $k = 4, \Delta \ge 13$ for $d \in \{0, 1, 2\}$)

Fix $k = 4$, so $2k - 1 = 7$. For $d \in \{0, 1, 2\}$ (corresponding to $|U| = N := 7 - d \in \{5, 6, 7\}$ and $T \le \min(d, 2) = d$), recall from `KGLow.Staircase_Arith` (`PROOF_R1.md` §§5.2, 7.2):
$$\begin{aligned}
\mathrm{base}(\Delta, \delta, d) &:= 2d\Delta - d(13 - d) - 2d(2d + 1) + 2 - 2\delta, \\
\beta_I(\Delta, d, j) &:= \Delta - 9 + d - 2j, \qquad \beta_{II}(\Delta, d) := \Delta - 11 + d, \\
\beta^*(\Delta, d, j) &:= \max\bigl(\beta_I(\Delta, d, j),\; \beta_{II}(\Delta, d)\bigr), \\
L(\Delta, \delta, d, b, j) &:= 2\beta^*(\Delta, d, j)(b + j) + \mathrm{base}(\Delta, \delta, d).
\end{aligned}$$
Observe that at $\Delta_0 = 13$:
- $\mathrm{base}(13, \delta_0, 0) = 2 - 2\delta_0$,
- $\mathrm{base}(13, \delta_0, 1) = 26 - 12 - 6 + 2 - 2\delta_0 = 10 - 2\delta_0$,
- $\mathrm{base}(13, \delta_0, 2) = 52 - 22 - 20 + 2 - 2\delta_0 = 12 - 2\delta_0$,
- $\beta_I(13, d, j) = 4 + d - 2j$ and $\beta_{II}(13, d) = 2 + d$, so for every integer $j \ge 0$:
  $$\beta^*(13, d, j) = \begin{cases} 4 + d & \text{if } j = 0, \\ 2 + d & \text{if } j \ge 1. \end{cases}$$

**Lemma 6.3 (Complete Wall 2 Arithmetic for $k = 4, d \in \{0, 1, 2\}, \Delta \ge 13$).**
*Let $d \in \{0, 1, 2\}$, $N = 7 - d$, and suppose $(\Delta, \delta)$ satisfies one of the three modes:*
- **Mode A1:** $\Delta \ge 13$ and $\delta = 0$ (set $\delta_0 := 0$);
- **Mode Eq13:** $\Delta = 13$ and $\delta = 1$ (set $\delta_0 := 1$);
- **Mode Stab14:** $\Delta \ge 14$ and $\delta = \Delta - 13$ (set $\delta_0 := 0$).

*Then:*
1. *(Case 1, $b = 0, d \in \{1, 2\}$):* $\mathrm{base}(\Delta, \delta, d) \ge d(6 - d) + 2 > d(N - 1)$.
2. *(Unified Shift for $b \ge 1$):* For all integers $b \ge 1$ and $j \ge 0$, $L(\Delta, \delta, d, b, j) \ge L(13, \delta_0, d, b, j)$.
3. *(Case 2a, $b \ge 1, m := 7 - d - b \le 2, 0 \le j \le m$):* $(m - j)(m - j - 1) \le 2$ and $L(13, \delta_0, d, b, j) \ge 20 > 2$.
4. *(Case 2b, $b \ge 1, m := 7 - d - b \ge 3, 0 \le j \le m$):* $L(13, \delta_0, d, b, j) \ge (d + b)(6 - d - b) + 3 > (d + b)(m - 1)$.

**Proof.** Write $\Delta = 13 + s$ where $s := \Delta - 13 \ge 0$. Note that in Mode A1, $\delta = 0, \delta_0 = 0$; in Mode Eq13, $s = 0, \delta = 1, \delta_0 = 1$; in Mode Stab14, $s \ge 1, \delta = s, \delta_0 = 0$.

1. **Case 1 ($b = 0, d \in \{1, 2\}$):**
   - In Mode Eq13 ($s = 0, \delta = 1$):
     - $d = 1$: $\mathrm{base}(13, 1, 1) = 8 = 1(5) + 3 \ge 1(5) + 2$;
     - $d = 2$: $\mathrm{base}(13, 1, 2) = 10 = 2(4) + 2 \ge 2(4) + 2$.
   - In Modes A1 and Stab14 ($\delta \in \{0, s\}, s \ge 0$): using the exact identity $\mathrm{base}(13 + s, \delta, d) - \mathrm{base}(13, 0, d) = 2(ds - \delta) \ge 0$ (since $d \ge 1$ implies $ds \ge s \ge \delta$):
     - $d = 1$: $\mathrm{base}(13 + s, \delta, 1) \ge \mathrm{base}(13, 0, 1) = 10 = 1(5) + 5 \ge 1(5) + 2$;
     - $d = 2$: $\mathrm{base}(13 + s, \delta, 2) \ge \mathrm{base}(13, 0, 2) = 12 = 2(4) + 4 \ge 2(4) + 2$.

2. **Unified Shift ($b \ge 1, j \ge 0$):**
   - In Mode Eq13 ($s = 0, \delta = \delta_0 = 1$): equality $L(13, 1, d, b, j) = L(13, 1, d, b, j)$.
   - In Modes A1 and Stab14 ($\delta \in \{0, s\}, \delta_0 = 0, s \ge 0$): directly by `KGLow.Staircase_Arith.stability_shift_ge` at $k = 4, \Delta_0 = 13$ (which holds for all $s \ge 0, b \ge 1, j \ge 0, d \ge 0$ via $L(13 + s, \delta) - L(13, 0) = 2(s(b + j + d) - \delta) \ge 0$).

3. **Case 2a ($b \ge 1, m = 7 - d - b \le 2, 0 \le j \le m, \delta_0 \in \{0, 1\}$):**
   Since $0 \le m - j \le m \le 2$, we have $(m - j)(m - j - 1) \in \{0, 2\}$, hence $\le 2$.
   Set $s_m := 2 - m \ge 0$, so $b = 5 - d + s_m$. Since $\beta^*(13, d, j) \ge \beta_{II}(13, d) = 2 + d > 0$ and $b + j \ge 1$:
   - $d = 0$: $L(13, \delta_0, 0, b, j) \ge 2(2)(5 + s_m + j) + (2 - 2\delta_0) = 22 - 2\delta_0 + 4 s_m + 4j \ge 20$;
   - $d = 1$: $L(13, \delta_0, 1, b, j) \ge 2(3)(4 + s_m + j) + (10 - 2\delta_0) = 34 - 2\delta_0 + 6 s_m + 6j \ge 32 \ge 20$;
   - $d = 2$: $L(13, \delta_0, 2, b, j) \ge 2(4)(3 + s_m + j) + (12 - 2\delta_0) = 36 - 2\delta_0 + 8 s_m + 8j \ge 34 \ge 20$.
   In all cases, $L(13, \delta_0, d, b, j) \ge 20 > 2 \ge (m - j)(m - j - 1)$.

4. **Case 2b ($b \ge 1, m = 7 - d - b \ge 3, 0 \le j \le m, \delta_0 \in \{0, 1\}$):**
   Set $Q := L(13, \delta_0, d, b, j) - (d + b)(6 - d - b)$. Split exhaustively on $j = 0$ versus $j \ge 1$ (writing $j = 1 + s_J$ with $s_J \ge 0$) and $d \in \{0, 1, 2\}$ (all six exact polynomial identities verified with residual `0` in SymPy):
   - **Branch $j = 0$ ($\beta^* = 4 + d$):**
     - $d = 0$: $Q = 8b + (2 - 2\delta_0) - b(6 - b) = b^2 + 2b + 2 - 2\delta_0 \ge 1 + 2 + 2 - 2 = 3$;
     - $d = 1$: $Q = 10b + (10 - 2\delta_0) - (1 + b)(5 - b) = b^2 + 6b + 5 - 2\delta_0 \ge 1 + 6 + 5 - 2 = 10 \ge 3$;
     - $d = 2$: $Q = 12b + (12 - 2\delta_0) - (2 + b)(4 - b) = b^2 + 10b + 4 - 2\delta_0 \ge 1 + 10 + 4 - 2 = 13 \ge 3$.
   - **Branch $j \ge 1$ ($\beta^* = 2 + d$, $j = 1 + s_J$ with $s_J \ge 0$):**
     - $d = 0$: $Q = 4(b + 1 + s_J) + (2 - 2\delta_0) - b(6 - b) = (b - 1)^2 + 4 s_J + 5 - 2\delta_0 \ge 0 + 0 + 5 - 2 = 3$;
     - $d = 1$: $Q = 6(b + 1 + s_J) + (10 - 2\delta_0) - (1 + b)(5 - b) = b^2 + 2b + 6 s_J + 11 - 2\delta_0 \ge 1 + 2 + 0 + 11 - 2 = 12 \ge 3$;
     - $d = 2$: $Q = 8(b + 1 + s_J) + (12 - 2\delta_0) - (2 + b)(4 - b) = b^2 + 6b + 8 s_J + 12 - 2\delta_0 \ge 1 + 6 + 0 + 12 - 2 = 17 \ge 3$.

   In every branch, $Q \ge 3 > 0$, completing the proof! $\blacksquare$

---

### 6.4 Proposition 6.4 (Unified Wall 2 Closure for $T \le 2$ at $\Delta \ge 13$)

**Proposition 6.4 (Wall 2 Unified Refutation & Extremal Structure).**
*Let $\Delta \ge 13$, $G$ be $C_8$-free with $\Delta(G) \le \Delta$, $C \subseteq E(G)$ be a strong clique in $G$, and $U \subseteq V$ satisfy $|U| + T \le 7$ and $T \le 2$. Let $\delta \in \mathbb{N}$ satisfy one of the three modes of Lemma 6.3 (Mode A1: $\delta = 0$; Mode Eq13: $\Delta = 13, \delta = 1$; Mode Stab14: $\Delta \ge 14, \delta = \Delta - 13$), and suppose*
$$|C| + \delta \ge 7(\Delta - 3) + 1.$$
*Then $\delta \neq 0$, $|U| = 7$, $T = 0$, and $G[U] = K_7$ (every two distinct vertices of $U$ are adjacent in $G$).*

**Proof.**
1. If $|U| \le 4$: Lemma 6.1 gives $|C| + \delta \le |U|\Delta + T(2T + 1) + (\Delta - 13) + 1 \le 7(\Delta - 3) - 7 < 7(\Delta - 3) + 1$ (in Mode A1, $|C| \le 4\Delta + 10 \le 7(\Delta - 3) - 8$; in Mode Eq13, $|C| + 1 \le 63 < 71$; in Mode Stab14, $|C| + (\Delta - 13) \le 7(\Delta - 3) - 8$), contradiction.
2. Thus $5 \le |U| \le 7$. Set $d := 7 - |U| \in \{0, 1, 2\}$; since $|U| + T \le 7$, we have $T \le d$.
3. Sort $U$ in non-decreasing order of $f(x) := \mathrm{scoreF}(G, C, U, \Delta, x)$ as $L_U = (u_0, u_1, \dots, u_{N-1})$ ($N = 7 - d$), and let $m \in \{0, \dots, N\}$ be the **maximum** prefix length such that $(u_0, \dots, u_{m-1})$ is staircase-valid for $(k = 4, \Delta, f)$ (nonempty since $m = 0$ is valid). Set $b := N - m$.
4. **Case 1 ($b = 0$, so $m = N \ge 5 \ge 3$ and $S = U$ is staircase-valid):**
   - **Subcase 1a ($d = 0$, so $|U| = 7$ and $T = 0$):**
     Let $F := \overline{G[U]}$. If $|E(F)| \ge 1$, then $2|E(F)| \ge 2 > 0 = (7 - 7)(7 - 1)$, so `KGLow.Staircase_Ham.exists_simpleCycle_2k_of_strict_avg` yields a weight-$8$ simple cycle on $K_U$, contradicting **Lemma 6.2** (`Staircase_Realize_Low`, valid since $\Delta \ge 13 \ge 7$)! Hence $|E(F)| = 0$, i.e., $G[U] = K_7$.
     If $\delta = 0$, then `KGLow.No3T_Accounting.no3T_master_ineq` (at $k = 4, \Delta \ge 13 \ge 4, d = 0, T = 0, \delta = 0$) gives $2 = \mathrm{base}(\Delta, 0, 0) \le 2|E(F)| - 2\sum_{x \in U} e_x \le 0$, contradiction! Thus $\delta \neq 0$, $|U| = 7$, $T = 0$, and $G[U] = K_7$.
   - **Subcase 1b ($d \in \{1, 2\}$):**
     By `KGLow.No3T_Accounting.no3T_master_ineq` (at $k = 4, \Delta \ge 13 \ge 4, T \le d$) and **Lemma 6.3(1)**,
     $$2|E(F)| \ge 2\Bigl(|E(F)| - \sum_{x \in U} e_x\Bigr) \ge \mathrm{base}(\Delta, \delta, d) > d(N - 1) = (7 - N)(N - 1).$$
     By `KGLow.Staircase_Ham.exists_simpleCycle_2k_of_strict_avg` and **Lemma 6.2**, $G$ contains a $C_8$, contradiction!
5. **Case 2 ($b \ge 1$, so $0 \le m \le N - 1$):**
   By maximality of $m$, prefix $m + 1$ fails staircase validity at some index $a_0 \in \{0, \dots, m\}$; setting $j := m - a_0 \in \{0, \dots, m\}$, we have
   $$f(u_{m - j}) > \max\bigl(\Delta - 6,\; \Delta - 4 - 2j\bigr) \implies f(u_{m - j}) \ge M^* := \max\bigl(\Delta - 5,\; \Delta - 3 - 2j\bigr)$$
   (zero $\mathbb{N}$-subtraction discrepancy since $\Delta \ge 13 \implies \Delta - 6 \ge 7 > 0$).
   Partition $U = S^* \sqcup B^*$ with $S^* := \{u_0, \dots, u_{m-j-1}\}$ ($|S^*| = m - j$) and $B^* := \{u_{m-j}, \dots, u_{N-1}\}$ ($|B^*| = b + j$). By monotonicity of $L_U$, every $x \in B^*$ has $f(x) \ge M^*$. Applying `KGLow.No3T_Accounting.no3T_subset_compl_bound` (at $k = 4, \Delta \ge 13 \ge 4, T \le d$) and **Lemma 6.3(2)**:
   $$2|E(F[S^*])| \ge L(\Delta, \delta, d, b, j) \ge L(13, \delta_0, d, b, j).$$
   - **Subcase 2a ($m \le 2$):** By **Lemma 6.3(3)**, $2|E(F[S^*])| \ge 20 > 2 \ge (m - j)(m - j - 1) = |S^*|(|S^*| - 1) \ge 2|E(F[S^*])|$, contradiction!
   - **Subcase 2b ($m \ge 3$):** Setting $S := \{u_0, \dots, u_{m-1}\} \supseteq S^*$ ($|S| = m$, staircase-valid), by **Lemma 6.3(4)**:
     $$2|E(F[S])| \ge 2|E(F[S^*])| \ge L(13, \delta_0, d, b, j) > (d + b)(6 - d - b) = (7 - m)(m - 1).$$
     By `KGLow.Staircase_Ham.exists_simpleCycle_2k_of_strict_avg` and **Lemma 6.2**, $G$ contains a $C_8$, contradiction!

Therefore only Subcase 1a with $\delta \neq 0$ survives, proving the proposition. $\blacksquare$

---

## 7. Complete Assembly of Theorems 1, 2, and 3 (Bound, Stability, Uniqueness, Sharpness)

### 7.1 Proof of Theorem 1 (`c8free_strongClique_le_d13`)

Let $\Delta \ge 13$, $G = (V, E)$ be a finite simple $C_8$-free graph with $\Delta(G) \le \Delta$, and $C \subseteq E(G)$ be a strong clique in $G$.
- *(Fast path for $\Delta \ge 14$, optional in Lean):* If $\Delta \ge 14$, `KGLow.c8free_strongClique_le_d14` (or `KGLow.c2kfree_strongClique_le_4k_sub_2`) directly gives $|C| \le 7(\Delta - 3)$.
- *(Direct uniform proof for all $\Delta \ge 13$, in particular $\Delta = 13$):* By `KGen.tutte_berge_exists_strongClique` ($k = 4$), obtain $U \subseteq V$ with $|U| + T \le 7$. Split exhaustively on $T \in \{0, \dots, 7\}$:
  1. If $4 \le T \le 7$: **Proposition 5.2** gives $|C| \le 7(\Delta - 3) - 2 < 7(\Delta - 3)$.
  2. If $T = 3$: **Proposition 5.4(1)** gives $|C| \le 7(\Delta - 3)$.
  3. If $0 \le T \le 2$: if $|C| \ge 7(\Delta - 3) + 1$, **Proposition 6.4** in Mode A1 ($\delta = 0$) yields $\delta \neq 0$, contradiction! Hence $|C| \le 7(\Delta - 3)$.

**Sharpness & Non-Vacuity:** By `KGLow.Sanity_HairyK.hairyKDelta_sharp` ($k = 4, \Delta \ge 13 \ge 7$), $H_{4, \Delta}$ is $C_8$-free, has $\Delta(H_{4, \Delta}) = \Delta$, and its entire edge set is a strong clique of size $7(\Delta - 3)$ (specifically `70` edges on `56` vertices at $\Delta = 13$). The empty graph $\perp$ on `Fin 0` with $C = \emptyset$ provides trivial non-vacuity. $\blacksquare$

### 7.2 Proof of Theorem 2 (`c8free_strongClique_stability_d14` and `c8free_strongClique_stability_d13_eq`)

Assume either:
- **Mode Stab14:** $\Delta \ge 14$ and $|C| \ge 6\Delta - 7$, so $|C| + (\Delta - 13) \ge 7(\Delta - 3) + 1$ (note $7(\Delta - 3) + 1 - (\Delta - 13) = 6\Delta - 7$, with zero $\mathbb{N}$-subtraction underflow since $6\Delta \ge 84 > 7$); set $\delta := \Delta - 13 \ge 1$; OR
- **Mode Eq13:** $\Delta = 13$ and $|C| = 70$, so $|C| + 1 = 71 = 7(13 - 3) + 1$; set $\delta := 1$.

Obtain a Tutte–Berge barrier $U \subseteq V$ with $|U| + T \le 7$. Split exhaustively on $T$:
1. **$4 \le T \le 7$:** Impossible by **Proposition 5.2** (which gives $|C| + \delta \le 7(\Delta - 3) - 2$ in Mode Stab14 and $|C| \le 68 < 70$ in Mode Eq13).
2. **$T = 3$:** **Proposition 5.4(2)** directly yields a $7$-element subset $U' \subseteq V$ satisfying all five structural stability properties!
3. **$0 \le T \le 2$:** **Proposition 6.4** yields $|U| = 7$, $T = 0$, and $G[U] = K_7$. Taking $U' := U$:
   - **(1) & (2):** $|U'| = 7$ and $G[U'] = K_7$.
   - **(3) Every $e \in C$ meets $U'$:** Since $T = 0$, `KGen.UnifiedAccounting.card_filter_avoid_U_le` gives $|\{e \in C : \forall v \in e, v \notin U'\}| \le 0 \cdot 1 = 0$.
   - **(4) $|N_G(w) \cap U'| \le 1$ for all $w \notin U'$:** If $w \notin U'$ had two distinct neighbors $x, y \in U'$, listing $U' \setminus \{x, y\} = \{z_1, \dots, z_5\}$ yields the simple $8$-cycle $(w, x, z_1, z_2, z_3, z_4, z_5, y)$ in $G$, contradiction (identical to `KGLow.Stability_Parametric.stability_non_core_deg_le_one`, or immediately by **Corollary 4.3** since $|E(G[U'])| = 21 \ge 19$!).
   - **(5) $|N_u^{\mathrm{ext}}(U')| \le \Delta - 6$ for all $u \in U'$:** For each $u \in U'$, $U' \setminus \{u\}$ (size $6$) and $N_u^{\mathrm{ext}}(U')$ (disjoint from $U'$) are subsets of $N_G(u)$, so $6 + |N_u^{\mathrm{ext}}(U')| \le \deg_G(u) \le \Delta$. $\blacksquare$

### 7.3 Proof of Theorem 3 (`c8free_strongClique_unique_d13`)

Let $\Delta \ge 13$ and $|C| = 7(\Delta - 3)$.
- If $\Delta = 13$, $|C| = 70$ satisfies Theorem 2(b).
- If $\Delta \ge 14$, $|C| = 7\Delta - 21 = (6\Delta - 7) + (\Delta - 14) \ge 6\Delta - 7$ satisfies Theorem 2(a).

In both cases, Theorem 2 produces a $7$-element core $U' \subseteq V$ satisfying properties (1)–(5). Partitioning $C = C_{\mathrm{in}}(U') \sqcup C_{\mathrm{cross}}(U')$ (by (3)), we have $|C_{\mathrm{in}}(U')| \le \binom{7}{2} = 21$ and $|C_{\mathrm{cross}}(U')| \le \sum_{u \in U'} |N_u^{\mathrm{ext}}(U')| \le 7(\Delta - 6)$ (by (5)). Since $21 + 7(\Delta - 6) = 7(\Delta - 3) = |C|$, equality holds everywhere:
- every distinct pair in $U'$ belongs to $C$,
- $|N_u^{\mathrm{ext}}(U')| = \Delta - 6 = \Delta + 2 - 2(4)$ for every $u \in U'$, and
- by (4), every $w \notin U'$ is adjacent in $C$ to at most one $u \in U'$.

Applying **`KGLow.StabilityUnique_Iso.iso_hairyKDelta_of_structure`** (at $k = 4, \Delta \ge 13 \ge 7$) immediately yields
$$\bigl(\mathrm{SimpleGraph.fromEdgeSet}(C).\mathrm{induce}\{v \in V : \exists w,\; vw \in C\}\bigr) \simeq_g H_{4, \Delta}. \quad \blacksquare$$

---

## 8. Complete Inventory of Every Integer Inequality and Its Exact Validity Range

| # | Reference | Exact Integer Inequality | Exact Domain / Validity Range | Worst-Case Margin |
|---:|---|---|---|---|
| 1 | Lem. 3.1 | $6 \cdot (7! \cdot 5) < 7! \cdot 32$ (`ex(7, P_7) ≤ 15`) | $n = 7$, $|E(J)| \ge 16$ | $+2 \cdot 7! > 0$ |
| 2 | Thm. 3.2 | $6n \le 54 \implies \lfloor 54/2 \rfloor = 27 \le 29$; $7 + 15 + 7 + 0 = 29$; $8 + 20 + 0 + 0 = 28 \le 29$ | $n \le 9$, $d \in \{0..6\} \cup \{7, 8\}$ | Exact `29` at $d = 7$ |
| 3 | Thm. 4.2 | $2|E(K)| - \deg(u) - \deg(v) \ge 38 - 12 = 26 > 25 = 5 \cdot 5$ | $|W| = 7$, $|E(K)| \ge 19$, $u \neq v$ | $+1$ (`26` vs `25`) |
| 4 | Thm. 4.4(1) | $\binom{5}{2} = 10 > 2 = 21 - 19$ | $|U'| = 7$, $|C_{\mathrm{in}}(U')| \ge 19$, $|Z| \ge 5$ | $+8$ edges in $Z$ |
| 5 | Thm. 4.4(2B) | $6\Delta + 7 - |E(G[U'])| \le 6\Delta - 12 \le 7(\Delta - 3) - 4$ | $\Delta \ge 13$, $|E(G[U'])| \ge 19$ (in fact $\Delta \ge 10$ gives $< 7(\Delta - 3)$) | $+4$ at $\Delta = 13$ (`66` vs `70`); $+5$ vs $6\Delta - 7$ |
| 6 | Lem. 5.1(2) | $h_{13}(a) + h_{13}(b) \le h_{13}(a + b)$ for $h_{13} = [0,3,10,21,29,39,42,56]$ | $a, b \in \mathbb{N}$, $a + b \le 7$ (`36` pairs) | Tight `0` at $(1, 5)$ and $(3, 3)$ |
| 7 | Prop. 5.2 | $(7 - T)\Delta + h_{13}(T) + T(\Delta - 13) + 2 \le 7(\Delta - 3)$ | $\Delta \ge 13$, $T \in \{4, 5, 6, 7\}$ | $+2$ at $T = 4$ (`68` vs `70`) |
| 8 | Lem. 5.3 | $13 - 3 \cdot 2 = 7 \ge 4$ ($K_{4, 7} \supseteq K_{4, 4}$) | $\Delta = 13$, $|U| = 4$, $|E(H - U)| = 18$, $|C| = 70$ | $+3$ common neighbors |
| 9 | Prop. 5.4 | $3\Delta + 21 \le 7(\Delta - 3) - 10$; $4\Delta + 18 \le 7(\Delta - 3)$; $4\Delta + 18 + (\Delta - 13) \le 7(\Delta - 3) - 2$ | $\Delta \ge 13$ (first two); $\Delta \ge 14$ (third) | `0` at $\Delta = 13, |E| = 18$ (closed by #8); $+2$ at $\Delta \ge 14$ |
| 10 | Prop. 5.4(C3) | $5 T = 15 < 19$; $\binom{6}{2} = 15 < 19$ | $T = 3$, $|E(H - U)| \ge 19$ | $+4$ edges |
| 11 | Lem. 6.1 | $4\Delta + 10 + (\Delta - 13) + 8 \le 7(\Delta - 3)$ | $\Delta \ge 13$, $|U| \le 4$, $T \le 2$ | $+8$ at $\Delta = 13$ (`62` vs `70`) |
| 12 | Lem. 6.2 | $k + 2\lfloor t / 2 \rfloor \le 2k - 1 \le \Delta$ | $k \ge 3$, $0 \le t < k$, $\Delta \ge 2k - 1$ (`7 ≤ 13` at $k = 4$) | $+6$ at $k = 4, \Delta = 13$ |
| 13 | Lem. 6.3(1) | $\mathrm{base}(\Delta, \delta, d) \ge d(6 - d) + 2$ | $d \in \{1, 2\}$, Modes A1/Eq13/Stab14 | $+4$ (A1), $+2$ (Eq13) at $d = 2$ |
| 14 | Lem. 6.3(3) | $L(13, \delta_0, d, b, j) \ge 20 > 2 \ge (m - j)(m - j - 1)$ | $d \in \{0, 1, 2\}$, $1 \le b \le 7 - d$, $m \le 2$, $0 \le j \le m$, $\delta_0 \in \{0, 1\}$ | $+18$ (`20` vs `2`; actual min `24` at $\delta_0 = 1$, `26` at $\delta_0 = 0$) |
| 15 | Lem. 6.3(4) | $L(13, \delta_0, d, b, j) \ge (d + b)(6 - d - b) + 3$ | $d \in \{0, 1, 2\}$, $1 \le b \le 4 - d$ ($m \ge 3$), $0 \le j \le m$, $\delta_0 \in \{0, 1\}$ | $+5$ (A1), $+3$ (Eq13) at $d = 0, b = 1, j = 0$ |

---

## 9. Summary of Brute-Force, PySAT, Symbolic, and Random-Search Checks (`/tmp/k4d13/`)

All verification scripts ran strictly under `ulimit -v 1500000`, `timeout 600`, `nice -n 19` (Python 3, SymPy, NetworkX, PySAT CaDiCaL 1.9.5 & RC2 MaxSAT):

| Script (`/tmp/k4d13/...`) | Scope Checked | Key Verified Result |
|---|---|---|
| `audit_d13_cells.py` | All `36` $(|U|, T)$ pairs ($|U| + T \le 7$) at $\Delta = 13$; Wall 2 exact-$T$ vs coarse-$T$ Staircase ($\delta = 0, 1$) and uniform `cap ≥ 4` | Confirmed exact `6` open cells under CPW alone; caught C.1 row `|U|=4` ($T \le 2$ closed trivially by $62 < 70$); confirmed `0` Staircase failures on $d \in \{0, 1, 2\}$ for BOTH $\delta = 0$ and $\delta = 1$ |
| `exp1_cells_and_7vert.py` | Coarse $T \le d$ Staircase on $d \in \{0, 1, 2\}$ at $\Delta \in \{13, 14\}, \delta \in \{0, 1, 2\}$; ALL `232` labeled 7-vert graphs with $|E| \ge 19$ (`1,330` with $|E| = 18$); ALL `1,044` non-isomorphic 7-vert graphs for $\mathrm{ex}(7, P_7)$ | `0` Staircase failures at $\Delta = 13, \delta \in \{0, 1\}$ and $\Delta = 14, \delta \in \{0, 1, 2\}$; `232/232` (`|E| ≥ 19`) Hamilton-connected with $\ge 36$ valid $(u, v)$-paths per pair (uniform bound $\ge 24$); exact $\mathrm{ex}(7, P_7) = 15$ (unique extremal $K_6 \sqcup K_1$) |
| `exp2_ex_c8.py` & `exp2b_ex_c8_n10.py` | Exact $\mathrm{ex}(n, C_8)$ via PySAT CaDiCaL 1.9.5 CEGAR with max-degree decomposition | Exact values proved by SAT+UNSAT: **`ex(7, C_8) = 21`** ($K_7$), **`ex(8, C_8) = 22`** ($K_7 + \text{leaf}$, `0.01 s`), **`ex(9, C_8) = 24`** ($K_7 \cdot K_3$, UNSAT at `25` in `0.87 s`); $n = 10$ witness $K_7 \cdot K_4$ (`27` edges, SAT) |
| `exp3_random_and_cores_d13.py` | Targeted $H_{4, 12..14}$, full sweep of $K_a \vee (K_w \sqcup \overline{K_x}) + \text{hairs}$ at $\Delta = 13$, `200` random & seeded ($K_6, K_7-e, K_7-2K_2, K_7 \cdot K_3, K_{3, 10}$, perturbed $H_{4, 13}$) maximal $C_8$-free graphs with **exact RC2 MaxSAT** $\omega'_2(G)$; exhaustive Staircase check on ALL `1,043` non-complete 7-vert, `156` 6-vert, and `34` 5-vert cores at $\Delta = 13$ | **0 counterexamples:** $H_{4, 13}$ achieves `70/70`; every non-$H_{4, 13}$ graph in the structured sweep and random/seeded search satisfies $\omega'_2(G) \le 64 < 70$ (best perturbed $H_{4, 13}$: `63/70`; $F_{4, 2, 13}$: `64/70`); exhaustive Staircase cores: `1043/1043` ($d=0, \delta=0$), `1044/1044` ($d=0, \delta=1$), `312/312` ($d=1$), `102/102` ($d=2$) PASS |
| `exp5_verify_all_ineq.py` & `exp6_final_checks.py` | SymPy exact symbolic check of all `16` polynomial identities; exhaustive `9,744 / 9,744` pairs $(K, u, v)$ check of Directed-`HamAvg` ($\sum_{r \in R} \deg(r) = \sum_{a \neq b} w(a, b) \ge 26$); exhaustive `40 / 40` check of `HamAvg` $P_7$ extraction on all 7-vert graphs with $|E| \ge 16$; all `36` superadditivity pairs of $h_{13}$ | **100% PASS, exact residual `0` on all 16 identities, 0 failures across every check** |
