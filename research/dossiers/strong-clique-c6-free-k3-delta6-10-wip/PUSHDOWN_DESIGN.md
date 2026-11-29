# Pushdown Design: Extending `ld3/PROOF_1A.md` ($\Delta \ge 11$) Down to $\Delta = 10, 9, 8, 7$

- **Status:** Design document & pen-and-paper / bounded-Python proof blueprint (**NOT Lean-verified yet**; zero formal claims beyond cited verified inputs).
- **Baseline Analyzed:** [ld3/PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md) (Target Theorem 1A: $C_6$-free, $\Delta(G) \le \Delta$, $\Delta \ge 11 \implies \omega'_2(G) \le 5\Delta - 10$; external prerequisites: verified `CCKP43` Lemma 4.3 + Mathlib `SimpleGraph.tutte`).
- **Companion Critique:** Section D of [FEASIBILITY_CRITIQUE.md](file:///workspace/research/STRC6/d6/FEASIBILITY_CRITIQUE.md).
- **Headline Finding:**
  - **$\Delta = 10$, $\Delta = 9$, and $\Delta = 8$ are ALL 100% SAT-free** (pure analytical extensions of `PROOF_1A`, zero residual SAT cases!).
  - **$\Delta = 7$ closes 4 of 6 Tutte–Berge cases analytically** ($|U| \in \{0, 1, 4, 5\}$, including a new 7-rule $P_3$-killer that collapses the `1,518` surviving tuples of $|U| = 4, C_0 = P_3$ in `LARGE_DELTA_OUTLINE_v2` all the way to **`0`**!) and reduces the entire $\Delta = 7$ problem to **only two tiny residual families** ($|U| = 2$ with $|V(C_0)| = 7, |E(C_0)| = 12$, and $|U| = 3$ with $|W| \le 6, |E(H[W])| \in \{5, 6, 7\}$) that solve in **`0.03–0.25 s`** per fixed-$H[W]$ leaf (`2,630–4,567` vars, vs. `31,859` vars / `254` cells in blind `ReducedWitness` SAT)!

---

## D.1 Section-by-Section Audit of `ld3/PROOF_1A.md`: Exactly Where $\Delta \ge 11$ Is Used

Going line-by-line through all 8 sections of [PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md):

| `PROOF_1A` Section | Lemma / Theorem | Exact Inequality Using $\Delta$ | Sharpest $\Delta$ Where Current Text Already Works | First $\Delta$ That Fails |
|---|---|---|---|---|
| **§1** (Setup & Sharpness) | `H_{3,Δ}`, $|S| \ge 5\Delta - 9 > 0$ | $\Delta \ge 5$ (sharpness), $\Delta \ge 2$ ($S \neq \emptyset$) | **$\Delta \ge 5$** | — |
| **§2** (Step 1) | Lemma 2.1 ($\mu(H) \le 5$, `CCKP43`) | None ($\Delta$-independent) | **All $\Delta \ge 1$** | — |
| **§3** (Step 2) | Theorem 3.3 & Cor. 3.4 (Tutte–Berge) | None ($\Delta$-independent) | **All $\Delta \ge 1$** | — |
| **§4** (Common Tools) | Lemmas 4.1 (`K33`), 4.2 (`P3_weak`), 4.3 (Step 5 on $I_0$), Prop. 4.4 | None ($\Delta$-independent) | **All $\Delta \ge 1$** | — |
| **§5** (`|U| = 0`, $d = 5$) | Thm. 5.5 line 300: $h(5) = 36 \le 5\Delta - 10$ | $46 \le 5\Delta$ | **$\Delta \ge 10$** | **$\Delta = 9$** ($36 > 35$) |
| **§5** (`|U| = 1`, $d = 4$) | Thm. 5.5 line 301: $\Delta + 26 \le 5\Delta - 10$ | $36 \le 4\Delta$ | **$\Delta \ge 9$** | **$\Delta = 8$** ($26 > 22$) |
| **§5** (`|U| = 2`, $d = 3$) | Thm. 5.5 line 302: $2\Delta + 17 \le 5\Delta - 10$ | $27 \le 3\Delta$ | **$\Delta \ge 9$** | **$\Delta = 8$** ($17 > 14$) |
| **§5** (`|U| = 3`, $d = 2$) | Thm. 5.5 line 303: $3\Delta + 10 \le 5\Delta - 10$ | $20 \le 2\Delta$ | **$\Delta \ge 10$** | **$\Delta = 9$** ($10 > 8$) |
| **§6.1** (`|U| = 4, C_0 = ∅`) | Line 318: $4\Delta \le 5\Delta - 10$ | $10 \le \Delta$ | **$\Delta \ge 10$** | **$\Delta = 9$** ($36 > 35$) |
| **§6.2** (`|U| = 4, C_0 ≠ ∅`) | Lem. 6.1(3) line 355: budget $\le 12 - \Delta \le 1$ | $\Delta \ge 11$ (forces $|E(G[U])| + e \le 1$) | **$\Delta \ge 11$** | **$\Delta = 10$** (budget $\le 2$ if $|E(C_0)| = 3$) |
| **§6.2** (`|U| = 4` Subcase 4.1A) | Thm. 6.3 line 374: $\Delta - 5 \ge 3$ ($K_{3,3}$) | $\Delta \ge 8$ | **$\Delta \ge 8$** | $\Delta = 7$ |
| **§6.2** (`|U| = 4` Subcase 4.1B) | Thm. 6.3 line 380: $\Delta - 7 \ge 3$ ($K_{3,3}$) | $\Delta \ge 10$ | **$\Delta \ge 10$** | $\Delta = 9$ |
| **§7.2** (`|U| = 5`, Case 7A) | Lem. 7.2 line 425: $\Delta - 5 \ge 1$ | $\Delta \ge 6$ | **$\Delta \ge 6$** | $\Delta = 5$ |
| **§7.3** (`|U| = 5`, Lem. 7.3) | Lem. 7.3 line 444: $M_a + M_b + 3 \le \Delta + d_c$, $\Delta \ge 7$ | $\Delta \ge \max(7,\; M_a + M_b - d_c + 3)$ | **$\Delta \ge 7$** (lemma itself) | — |
| **§7.3** (`|U| = 5`, Thm. 7.5) | Line 476 & line 500: proves $M_a + M_b \le d_c + 8$ (actual max is $d_c + 7$!) | $d_c + 8 + 3 \le d_c + \Delta \iff \Delta \ge 11$ | **$\Delta \ge 11$** (literally only line 500 loses $+1$!) | **$\Delta = 10$** (fixed in 2 lines!) |

**Key takeaway from the audit:** Sections 1–4 require **zero** changes for any $\Delta \ge 5$. Every single $\Delta \ge 11$ barrier lives strictly in three places: §5 (KST component bounds $h(d)$), §6 ($|U| = 4$ budget $12 - \Delta$ & $C_0$ structure), and §7.3 ($|U| = 5$ slack bound).

---

## D.2 Strengthened Lemmas Needed Per $\Delta \in \{10, 9, 8, 7\}$ (Proofs & Exact Residuals)

### Tier 1 — $\Delta = 10$ ($T = 41$, target $\omega'_2 \le 40$): **100% SAT-FREE (~180 LOC over `PROOF_1A`)**

Only **two** surgical upgrades to `PROOF_1A` are needed:

1. **Lemma P10-A (`|U| = 5`, 2-line fix to `PROOF_1A` Theorem 7.5 line 500 $\implies \Delta \ge 10$):**
   - *Diagnosis:* In `PROOF_1A` Theorem 7.5, EVERY subcase EXCEPT Subcase 7B.2(1) middle branch (`|B| ≥ 2`, $\bar{d}_c = 2$, $f(a) < f(c) \le f(b)$, line 500) ALREADY proves $M_a + M_b \le d_c + 7$ (`7B.1(1)`: $8 \le 2 + 6$; `7B.1(2)`: $7 \le 1 + 6$; `7B.1(3)`: $7 \le 0 + 7$; `7B.2(2)`: $7 \le 1 + 6$; `7B.2(3)`: $7 \le 0 + 7$).
   - *2-line proof of $M_a + M_b \le 9 = d_c + 7$ at line 500:* Keep $+|E_{\text{in}}|$ in Lemma 7.4 line 460 (`∑_{x∈N} d̄_x + |E_out| = m_G + |E_in|`), which strengthens line 498 to
     $$f(a) + f(b) + e_c + |E_{\text{in}}| \le 8.$$
     - If $f(a) \ge 1$: $M_a + M_b = (2 + e_c) + f(b) \le 2 + (8 - f(a)) \le 9 = d_c + 7$.
     - If $f(a) = 0$: then $d_a = 0$ ($\bar{d}_a = 4$, so $a$ is non-adjacent to $b$, giving $|E_{\text{in}}| = 1$) and $e_a = 0$ (so $a \in B$ with $e_a = 0$, forcing $e_c \le e_a = 0$ by minimality of $e_c$ on $B$). Then $f(b) \le 8 - |E_{\text{in}}| = 7$, giving $M_a + M_b = 2 + f(b) \le 9 = d_c + 7$. $\square$
   - Independently verified across all 34 canonical 5-vertex graphs / `205,184` labeled $(G[U], e)$ tuples (`/tmp/d6crit/check5_pushdown.py`: exact $\max(M_a + M_b - d_c) = 7$).

2. **Lemma P10-B (`|U| = 4`, Lemma R2 $K_3$-killer $\implies \Delta \ge 7$, leaving $|E(C_0)| \le 2$ with `PROOF_1A` Theorem 6.3 verbatim!):**
   - *Statement:* If $|U| = 4$ and $C_0 = \{p, q, r\} \cong K_3$ in $H - U$, then $|E(H)| \le \max(2\Delta + 10,\; \Delta + 18,\; 25) \le 5\Delta - 10$ for **all $\Delta \ge 7$**.
   - *Proof:* Exactly Claims A–D of Lemma R2 in [LARGE_DELTA_OUTLINE_v2.md §3.1](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_v2.md#L394-L401) ($U_{\ge 2} := \{u \in U : |N_H(u) \cap I_0| \ge 2\}$ has $c_u \ge 1$, is a clique in $G[U]$ of size $\le 2$, and when $|U_{\ge 2}| = 2$, neither $w \in U \setminus U_{\ge 2}$ sees all 3 vertices of $C_0$).
   - *Immediate closure of $\Delta = 10$:* With $C_0 = K_3$ eliminated, $|E(C_0)| \le 2$. Lemma 6.1(2) gives $|E(G[U])| + m_{\text{ex}} + e + (2 - |E(C_0)|) \le 11 - \Delta = \mathbf{1}$ at $\Delta = 10$, so **Subcases 4.1A ($\Delta \ge 8$) and 4.1B ($\Delta \ge 10$) of `PROOF_1A` Theorem 6.3 apply verbatim!**
   - Meanwhile $|U| \in \{0, 1, 2, 3\}$ and $|U| = 4, C_0 = \emptyset$ already hold verbatim at $\Delta = 10$ in `PROOF_1A`. **Zero residual cases at $\Delta = 10$.**

---

### Tier 2 — $\Delta = 9$ ($T = 36$, target $\omega'_2 \le 35$): **100% SAT-FREE (~450–600 LOC over $\Delta = 10$)**

At $\Delta = 9$, $|U| \in \{1, 2\}$ already work verbatim in `PROOF_1A` Theorem 5.5, and $|U| = 4, C_0 = K_3$ is already killed by Lemma P10-B. Four elementary upgrades close the remaining cases completely:

1. **Lemma P9-A (`|U| = 0`, Lemma R4 $n \le 11 \implies |E(F)| \le 33$ + Superadditivity):**
   - For any $C_6$-free $F$ on $n \le 11$ vertices with max degree $d$ at $v$, $|E(F[N(v)])| \le \lfloor 3d/2 \rfloor$ ($P_5$-freeness, 5-line connected-component proof without general Erdős–Gallai) and $\sum_{w \in N} \binom{\deg_R(w)}{2} \le 2\binom{|R|}{2}$ ($K_{3,3}$-freeness) give $|E(F)| \le 33$ for all $d \in \{0..10\}$. The refined sequence $h' = (0, 3, 10, 17, 26, 33)$ is superadditive over all partitions of $5$ ($26 + 3 = 29 \le 33$, $17 + 10 = 27 \le 33$), forcing $|E(H)| \le 33 < 35$. (Already subsumed by the sharper Lemma P8-A below.)

2. **Lemma P9-B (`|U| = 3`, Lemma R3 5-Vertex Cover Reduction $\implies \Delta \ge 5$):**
   - If $H$ contains ANY 5-vertex subgraph $C_0 \in \{K_5, K_5 - e, K_5 - 2K_2\}$, then $C_0$ is Hamiltonian-connected with $\alpha(C_0) \le 2$, so every $v \notin V(C_0)$ has $|N_G(v) \cap C_0| \le 1$ (else $C_6$), whence no $H$-edge $uw$ can lie outside $V(C_0)$ (leaves $\ge 3$ unseen vertices in $C_0$ containing an edge, violating strong-cliquehood). Thus $V(C_0)$ is a 5-vertex cover with $S_u \cap S_v = \emptyset$ on every non-edge of $G[V(C_0)]$, contradicting Step 5 for all $\Delta \ge 5$.
   - Excluding $K_5, K_5 - e, K_5 - 2K_2$ drops every 5-vertex component of $H - U$ to $\le 8$ edges (and two 3-vertex components give $\le 6$), yielding $|E(H)| \le 3(9) + 8 = 35$.

3. **Lemma P9-C (`|U| = 4, |E(C_0)| \in \{0, 1, 2\}`, Pure `P3_weak` Closure):**
   - Unify $C_0 = \emptyset$ ($|E(C_0)| = 0, c_x = 0$) with $|E(C_0)| \in \{1, 2\}$ into the single budget $|E(G[U])| + m_{\text{ex}} + e + (2 - |E(C_0)|) \le 11 - \Delta = \mathbf{2}$ at $\Delta = 9$.
   - Checking all 4 feasible 4-vertex graphs $G[U]$ ($|E(G[U])| \le 2$: $\overline{K_4}, K_2 \sqcup 2K_1, 2K_2, P_3$) across all `6,119` canonical $(G[U], e, c)$ tuples (`/tmp/d6crit/check5_u4_d98_counts.py`) proves that **pure `P3_weak` (Lemma 4.2) ALONE leaves `0` survivors**! (Because every 4-vertex graph with $\le 2$ edges has $\Delta(\overline{G[U]}) \ge 2$, a 15-line algebraic proof choosing a min-$(c_x + e_x)$ center $c$ in $\overline{G[U]}$ handles all 4 graphs directly without kernel `decide`.)

4. **Lemma P9-D (`|U| = 5`, `M1_p3weak` + $P_3$-in-$K_4$ — or Uniform `M2_p3weak`):**
   - Exhaustive check (`/tmp/d6crit/check5_pushdown.py`): at $\Delta = 9$, pure `Ham + P3_weak` leaves ONLY the 4 symmetric tuples of $G[U] = K_4 \sqcup \{4\}, e = (0, 1, 1, 1, 0)$, which are killed for all $\Delta \ge 6$ by the 3-line $P_3$-in-$K_4$ cycle $4 - x - a - w - b - y - 4$. Even better, proving **`M2_p3weak`** (`Ham + P3_weak + P3+u + 2K2 + comp_tri`, ~4 small pattern lemmas) simultaneously kills $|U| = 5$ for **ALL $\Delta \ge 7$** (`0` survivors at $\Delta = 9, 8, 7$)!
   - **Zero residual cases at $\Delta = 9$.**

---

### Tier 3 — $\Delta = 8$ ($T = 31$, target $\omega'_2 \le 30$): **100% SAT-FREE (~500–700 LOC over $\Delta = 9$)**

Every remaining barrier at $\Delta = 8$ closes analytically with zero SAT:

1. **Lemma P8-A (`|U| \in \{0, 1, 2\}`, Elementary $C_6$-Free Bounds $|E(F)| \le 14, 22, 30$ for $n \le 7, 9, 11$):**
   - *Tools (3 short lemmas, zero heavy Turán literature):*
     1. **Exact $P_5$-free bound:** Every $P_5$-free graph on $d$ vertices has $\le \mathrm{ex}(d, P_5) = 6\lfloor d/4 \rfloor + \binom{d \bmod 4}{2}$ edges (connected components of size $m \ge 5$ cannot contain $C_{\ge 4}$ or two triangles, hence have $\le m$ edges; $m = 4 \to 6$, $m = 3 \to 3$, $m = 2 \to 1$, $m = 1 \to 0$; values for $d = 1..10$: `0, 1, 3, 6, 6, 7, 9, 12, 12, 13`).
     2. **Bipartite `T2m` bound on $F[N(v), R]$:** For max-degree vertex $v$ ($|N| = d, |R| = n - 1 - d$), $F[N, R]$ contains no $P_5$ $w_1 - r_1 - w_2 - r_2 - w_3$ starting/ending in $N$ (else $v$ closes $C_6$). Hence the neighborhoods $\{N_N(r) : r \in R_{\ge 3}\}$ are pairwise disjoint and disjoint from $\bigcup_{r \in R_2} N_N(r)$, yielding
        $$e(N, R) \le \max_{\substack{0 \le q \le |R| \\ 3q \le d}} \;\max_{s \in S(q, d)} \bigl(s + \min(2, d - s)(|R| - q)\bigr)$$
        where $S(0, d) = \{0\}$ and $S(q, d) = [3q, d]$ for $q \ge 1$.
     3. **$|R| = 1$ $P_3$-avoidance:** When $R = \{r\}$ and $|N_N(r)| \ge 4$, no vertex of $N_N(r)$ can be an endpoint of a $P_3$ in $F[N]$ if $|N_N(r)| \ge 4$ leaves a 4th vertex $w_1 \in N_N(r)$ outside the $P_3$ (else $v - w_1 - r - w_2 - w_3 - w_4 - v$ is $C_6$!). Thus for $n = 7, d = 5, \deg_N(r) \ge 4$, $F[N]$ is $P_3$-free ($\le 2$ edges $\implies |E| \le 5 + 2 + 5 = 12 \le 14$); for $n = 9, d = 7, \deg_N(r) = 7$, $F[N]$ is $P_3$-free ($\le 3$ edges $\implies |E| \le 7 + 3 + 7 = 17 \le 22$).
   - *Result (`/tmp/d6crit/check5_d987.py`):* Proves $|E(F)| \le 14$ ($n \le 7$), $\le 22$ ($n \le 9$), and $\le 30$ ($n \le 11$) across every $d$. The sequence $h'' = (0, 3, 10, 14, 22, 30)$ is superadditive (`3+3≤10`, `10+3≤14`, `14+3≤22`, `10+10≤22`, `22+3≤30`, `14+10≤30`), killing $|U| = 0, 1, 2$ at $\Delta = 8$ ($30 \le 30$, $8 + 22 = 30$, $16 + 14 = 30$). $\square$

2. **Lemma P8-B (`|U| = 3`, Extended Lemma R3 `ExtR3` + 10-Line Closure of the Last Two 7-Edge Graphs):**
   - At $|U| = 3, \Delta = 8$, multi-component $t = (1, 1)$ has $\le 3 + 3 = 6$ edges ($24 + 6 = 30$, DONE), and single components with $|E(C_0)| \le 6$ also give $\le 30$. Thus we only need to rule out a 5-vertex subgraph $C_0 \subseteq H$ with $|E(C_0)| \ge 7$ (8 non-isomorphic graphs total).
   - **Extended Lemma R3 (`ExtR3`, valid for ALL $\Delta \ge 6$):** For ANY 5-vertex subgraph $C_0 \subseteq H$ and any external edge $uw \in E(H)$ ($u, w \notin V(C_0)$), let $S_u := N_G(u) \cap V(C_0)$ and $S_w := N_G(w) \cap V(C_0)$. Then: (i) no pair in $S_u$ (or $S_w$) has a Hamiltonian $P_5$ in $C_0$ (else $C_6$); (ii) no distinct $a \in S_u, b \in S_w$ have a $P_4$ in $C_0$ (else $u - a - p_1 - p_2 - b - w - u$ is $C_6$); and (iii) $V(C_0) \setminus (S_u \cup S_w)$ is independent in $C_0$ (strong-cliquehood). Exhaustive check (`/tmp/d6crit/check5_d987.py`) proves **6 of the 8 graphs** — ALL four graphs with $|E| \ge 8$ ($K_5, K_5-e, K_5-2K_2, K_5-P_3$) PLUS two of the four 7-edge graphs (`degs = [2,2,3,3,4]` and `[2,3,3,3,3]`) — have **ZERO** feasible pairs $(S_u, S_w)$! Hence $V(C_0)$ is a 5-vertex cover of $H$, reducing directly to $|U| = 5$ (closed for ALL $\Delta \ge 6$!).
   - **Last two 7-edge graphs at $|U| = 3, \Delta = 8$:** $|E(H)| \ge 31$ with $|E(C_0)| = 7$ forces $|E(G[U])| = 0$ and $e = 0$ ($U = \{u_1, u_2, u_3\}$ independent in $G$, $\deg_H(u_i) = 8$, $S_{u_i}^0 = N_{u_i}^0$ of size $8 - c_{u_i}$):
     - *$C_0 \cong K_2 \vee \overline{K_3}$ (`degs = [2,2,2,4,4]`):* Property (i) forces $c_{u_i} \le 3$ for all $i$. Reordering $c_{u_1} \le c_{u_2} \le c_{u_3} \le 3$, Step 5 on $I_0$ gives $|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge 8 - c_{u_3} - 2 \ge 3 \implies K_{3,3} \supseteq C_6$.
     - *$C_0 \cong K_4 + \text{pendant } 4$ (`degs = [1,3,3,3,4]`):* Property (i) forces $c_{u_i} \le 4$, so every pair $u_i, u_j$ has $|S_{u_i}^0 \cap S_{u_j}^0| \ge 8 - 4 - 1 = 3 \ge 1$. If $u_i, u_j$ saw distinct $a, b \in K_4$, picking $q \in K_4 \setminus \{a, b\}$ and $w \in S_{u_i}^0 \cap S_{u_j}^0$ yields $C_6 = u_i - a - q - b - u_j - w - u_i$! Hence either $c_{u_3} \le 3$ (giving $K_{3,3}$ as above) or $c_{u_3} = 4$ ($N_G(u_3) \cap C_0 = K_4$), forcing $u_1, u_2$ to miss $K_4$ completely ($c_{u_1}, c_{u_2} \le 1$); centering at $u_1$ gives $|S_{u_1}^0 \cap S_{u_2}^0| \ge 6$, $|S_{u_1}^0 \cap S_{u_3}^0| \ge 3$, $|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge 6 + 3 - 8 = 1$, triggering `P3_weak` (Lemma 4.2)! $\square$

3. **Lemma P8-C (`|U| = 4, |E(C_0)| \le 2`):** Budget $\le 11 - 8 = 3$; `M2` (`P3_weak + P3+u + 2K2 + comp_tri`) leaves **`0` survivors** across all 7 feasible 4-vertex graphs (`/tmp/d6crit/check5_d987.py`).
4. **Lemma P8-D (`|U| = 5`):** `M2_p3weak` leaves **`0` survivors** at $\Delta = 8$ (already shared with $\Delta = 9, 7$).
   - **Zero residual cases at $\Delta = 8$.**

---

### Tier 4 — $\Delta = 7$ ($T = 26$, target $\omega'_2 \le 25$): **4 OF 6 CASES ANALYTICAL; TINY RESIDUAL SAT ON `|U| ∈ {2, 3}` ONLY**

Because `ExtR3` (Lemma P8-B) holds for ALL $\Delta \ge 6$, we may freely assume $H$ contains NONE of the 6 forbidden 5-vertex subgraphs (`|E| ≥ 8`, `[2,2,3,3,4]`, `[2,3,3,3,3]`). This yields a remarkable collapse at $\Delta = 7$:

1. **`|U| = 5` — CLOSED ANALYTICALLY:** `M2_p3weak` has `0` survivors at $\Delta = 7$ (`/tmp/d6crit/check5_pushdown.py`).
2. **`|U| = 4` — CLOSED ANALYTICALLY (NEW 7-RULE $P_3$-KILLER, `1,518 → 0` SURVIVORS!):**
   - $C_0 = K_3$: Lemma P10-B (`max(2(7)+10, 7+18, 25) = 25 ≤ 25`).
   - $C_0 \in \{\emptyset, K_2\}$: `M2` has **`0` survivors** (`/tmp/d6crit/check5_d987.py`).
   - **$C_0 = P_3$ ($p - q - r$, budget $\le 4$):** Writing $m_u := N_G(u) \cap \{p, q, r\}$ and $\mathrm{lb}(u, v) := 7 - \max(g(u), g(v)) - 1$ for non-edges $uv \notin E(G[U])$, **seven 1-line $C_6$ / degree-cap rules** eliminate ALL `1,518` previously surviving tuples down to **`0`** (`/tmp/d6crit/check5_d7_p3_v3.py`):
     1. *Non-edge $P_3$-bridge:* $uv \notin E(G), \mathrm{lb}(u, v) \ge 1, p \in m_u, r \in m_v \implies u - p - q - r - v - w - u$.
     2. *$G[U]$-$P_3$ + $C_0$-$P_3$:* $a - w - b$ in $G[U]$, $p \in m_a, r \in m_b \implies a - p - q - r - b - w - a$.
     3. *$P_3$-degree-cap (exact & $r_u^{C_0}$-safe!):* If $m_u = \emptyset$ ($c_u = r_u^{C_0} = 0$), every $w \in N_H(u) \cap I_0$ must hit $q$ or hit $\{p, r\}$; at most one $w$ can avoid $q$ (else $u - w_1 - p - q - r - w_2 - u$ is $C_6$), so $|N_H(u) \cap I_0| = \Delta - d_u - e_u \le 1 + (\Delta - 2 - c_q) \implies d_u + e_u \ge 1 + c_q$.
     4. *$G[U]$-$P_4$ + $C_0$-edge:* $a - b - c - d$ in $G[U]$, $x \in m_a, y \in m_d, xy \in E(C_0) \implies a - b - c - d - y - x - a$.
     5. *$2K_2$ + common $C_0$-nbr:* $a_1 b_1, a_2 b_2 \in E(G[U])$, $a_1 a_2 \notin E(G), \mathrm{lb}(a_1, a_2) \ge 1, x \in m_{b_1} \cap m_{b_2} \implies a_1 - w - a_2 - b_2 - x - b_1 - a_1$.
     6. *$K_2 + u$ + $C_0$-edge:* $ab \in E(G[U]), bu \notin E(G), \mathrm{lb}(b, u) \ge 1, x \in m_a, y \in m_u, xy \in E(C_0) \implies a - b - w - u - y - x - a$.
     7. *$G[U]$-$P_3 + u$ + common $C_0$-nbr:* $a - w - b$ in $G[U]$, $au \notin E(G), \mathrm{lb}(a, u) \ge 1, x \in m_b \cap m_u \implies a - w - b - x - u - z - a$.
3. **`|U| = 1` — CLOSED ANALYTICALLY (NEW `ExtR3`-NEIGHBORHOOD LEMMA):**
   - Need $|E(H - U)| \ge 19$ with $\Delta(H - U) \le 7$. Multi-component partitions of $4$ all give $\le 16$ once `ExtR3` caps 5-vertex components at $\le 7$ (`(2,2) ≤ 14`, `(3,1) ≤ 12 + 3 = 15`, `(2,1,1) ≤ 13`, `(1,1,1,1) ≤ 12`).
   - For a single `{C_6, ExtR3}`-free component $F$ on $n \le 9$ vertices with max degree $d \le 7$ at $v$: `ExtR3` forbids any 4-vertex subgraph of $F[N(v)]$ with $\ge 4$ edges (else $+v$ is a 5-set with $\ge 8$ edges!), so every component of $F[N(v)]$ is a **tree or isolated $K_3$**, giving $|E(F[N(v)])| \le 4, 6, 6$ at $d = 5, 6, 7$!
     - $d \le 4$: $\lfloor 9 \cdot 4 / 2 \rfloor = 18$.
     - $d = 5$ ($|R| = 3$): $|E(R)| \le 2 \implies 5 + 4 + 7 + 2 = 18$; if $R = K_3$, avoiding $v - w_1 - r_i - r_k - r_j - w_2 - v$ forces $e(N, R) \le 5 \implies 5 + 4 + 5 + 3 = 17$.
     - $d = 6$ ($|R| = 2$): if $F[N] = 2K_3$, every $r \in R$ sees $\le 1$ of each $K_3$ (`ExtR3`), so $e(N, R) \le 4 \implies 6 + 6 + 4 + 1 = 17$; if $F[N]$ has a single $K_3$ (`|E(F[N])| ≤ 5`), each $r \in R$ sees $\le 1$ of $K_3$ so $\deg_N(r) \le 4$ and `T2m` gives $e(N, R) \le 6 \implies 6 + 5 + 6 + 1 = 18$; if $F[N]$ is a 6-vertex $P_5$-free tree $T_6 \in \{K_{1,5}, \mathrm{DS}(4,2), \mathrm{DS}(3,3)\}$, exhaustive check over all $(N_N(r_1), N_N(r_2), r_1 r_2)$ with $\Delta(F) \le 6$ (`/tmp/d6crit/check5_n9_d6.py`) confirms **zero** $C_6$-free configurations with $|E(F)| \ge 19$!
     - $d = 7$ ($|R| = 1$): if $F[N]$ has a $K_3$, $r$ sees $\le 1$ of $K_3 \implies e(N, r) \le 5 \implies 7 + 6 + 5 = 18$; else $F[N]$ is a forest ($\le 6$ edges) and $e(N, r) \ge 6$ forces $F[N]$ $P_3$-free ($\le 3$ edges $\implies 7 + 3 + 7 = 17$).
   - Hence $|E(H - U)| \le 18 \implies |E(H)| \le 7 + 18 = 25$.
4. **`|U| = 0` — CLOSED ANALYTICALLY:**
   - Need $|E(H)| \ge 26$ with $\Delta(H) \le 7$. Multi-component partitions of $5$ all give $\le 21$ under `ExtR3` (`(4,1) ≤ 18+3=21`, `(3,2) ≤ 12+7=19`, `(2,2,1) ≤ 17`).
   - For a single `{C_6, ExtR3}`-free component $F$ on $n \le 11$ vertices with $d \le 7$:
     - $d \le 4$: $\le 22$;
     - $d = 7$ ($|R| = 3$): $7 + 6 + 9 + 3 = 25$ (zero casework!);
     - $d = 6$ ($|R| = 4$): $F[N] = 2K_3 \implies e(N, R) \le 8$ (if $|E(R)| \le 5 \to 25$; if $R = K_4$, `ExtR3` gives $e(N, R) \le 6 \to 24$); $|E(F[N])| \le 5 \implies |E(R)| \le 4$ gives $6 + 5 + 10 + 4 = 25$, while $R \in \{K_4, K_4 - e\}$ gives $e(N, R) \le 6 \to 23, 22$;
     - $d = 5$ ($|R| = 5$): $|E(R)| \le 5 \implies 5 + 4 + 11 + 5 = 25$; for all 8 `ExtR3`-free 5-vertex graphs $R$ with $|E(R)| \in \{6, 7\}$, exact check (`/tmp/d6crit/check5_n11_d5.py`) avoiding $v - w_1 - r_1 - r_2 - r_3 - w_2 - v$ ($P_3$ in $R$) and `T2m` gives $5 + 4 + e(N, R) + |E(R)| \le 24 \le 25$!
5. **EXACT RESIDUAL CONFIGURATIONS AT $\Delta = 7$ (THE ONLY TWO CASES NEEDING SAT):**
   - **Residual Family R7-A (`|U| = 2`, $d = 3$):**
     - All multi-component partitions of $3$ have $\le 10 < 12$ edges (`(2,1) ≤ 7+3`, `(1,1,1) ≤ 9`), and $|V(C_0)| \le 6$ has $\le 9 < 12$ edges (`ExtR3`, verified in `task-85`), while $|V(C_0)| = 7$ has $\le 12$ edges (`n = 7, m = 13` UNSAT under `{C_6, ExtR3}` in `check5_d7_final.py`).
     - Therefore **EVERY survivor** has a single component $C_0$ with $|V(C_0)| = 7$, $|E(C_0)| = 12$ (`{C_6, ExtR3}`-free — e.g. $K_4 \cdot K_4$), $|E(G[U])| = 0$ ($u_1 u_2 \notin E(G)$), $e = 0$, and by Step 5 on $I_0$, **$|I_0| \le \Delta + 1 = 8$** (total active vertices **$n \le 2 + 7 + 8 = 17$**!).
   - **Residual Family R7-B (`|U| = 3`, $d = 2$):**
     - Need $|E(H[W])| \ge 5 + |E(G[U])| + m_{\text{ex}} + e$, with $|E(H[W])| \le 7$ (`ExtR3`), forcing $|E(G[U])| + e \le 2$ ($G[U] \in \{\overline{K_3}, K_2 \sqcup K_1, P_3\}$).
     - Exact finite catalog of `{C_6, ExtR3}`-free $H[W]$:
       - $t = (1, 1)$, $|W| = 6$: $K_3 \sqcup K_3$ (`6` edges), $K_3 \sqcup P_3$ (`5` edges) — **2 graphs**;
       - $t = (2)$, $|W| = 4$: $K_4$ (`6` edges), $K_4 - e$ (`5` edges) — **2 graphs**;
       - $t = (2)$, $|W| = 5$: $K_2 \vee \overline{K_3}$, $K_4 + \text{pendant}$ (`7` edges: **2 graphs**), plus 6-edge (**6 graphs**) and connected 5-edge (**11 graphs**) — **~19 graphs**.
     - Unconditional $|I_0|$ upper bound via Step 5 on a non-edge star of $\overline{G[U]}$:
       - $G[U] = P_3$ ($e = 0$, $|E(H[W])| = 7$): $|I_0| \le 12$ ($n \le 20$);
       - $G[U] = K_2 \sqcup K_1$ ($e \le 1$, $|E(H[W])| \ge 6$): $|I_0| \le 13$ ($n \le 22$);
       - $G[U] = \overline{K_3}$ ($e \le 2$, $|E(H[W])| \ge 5$): $|I_0| \le 13$ ($n \le 22$).
     - Total fixed-$(H[W], G[U])$ leaves across R7-A + R7-B: **~40–45 leaves** (vs. `254` cells / `2,000+` leaves in blind `ReducedWitness` SAT at $\Delta = 7$)!

---

## D.3 Specification of the Residual Tutte–Berge SAT Search (Fixed-$H[W]$ + Fixed-$G[U]$)

**Crucial design lesson discovered empirically (`/tmp/d6crit/task-94` vs. `check5_fixedW_sanity.py`):** Leaving $W$ as a free unlabeled graph of $7$–$11$ vertices suffers $|W|!$ symmetry blowup (`> 10 s`, thousands of cuts). **Fixing $H[W]$ and $G[U]$ up to isomorphism** kills $|W|! \times |U|!$ symmetry completely and drops solve times to **`0.03–0.25 s`**!

### 1. Vertices and Variables (Per Leaf `(Δ, T, u, H[W], G[U], max_I0)`)
- Active vertex partition $V = U \sqcup W \sqcup I_0$ on `n = u + w + max_I0` vertices:
  - $U = \{0, \dots, u - 1\}$, $W = \{u, \dots, u + w - 1\}$, $I_0 = \{u + w, \dots, n - 1\}$.
  - **All-$|I_0| \le \text{max\_I0}$ trick (100% sound):** Do NOT force vertices of $I_0$ to have an $H$-edge! Any graph with $|I_0| < \text{max\_I0}$ embeds by padding isolated dummy vertices at the tail of $I_0$ — collapsing all $|I_0| \in \{0, \dots, \text{max\_I0}\}$ into **one single CNF leaf** per `(H[W], G[U])`!
- **Boolean variables:**
  - $G$-edge variables $e(a, b)$ for all $0 \le a < b < n$ ($\binom{n}{2}$ variables; note $G[W]$, $G[W, I_0]$, $G[I_0]$ remain **completely free** to allow all non-$H$ bridging edges!).
  - $H$-edge (clique-edge) variables $c(a, b)$ **ONLY** for `H-pairs` $\mathcal{P}_H := \binom{U}{2} \cup (U \times W) \cup \binom{W}{2} \cup (U \times I_0)$ — **ZERO clique variables in $W \times I_0$ or $\binom{I_0}{2}$!** (`|\mathcal{P}_H| \le 52..69` vs. `400+` in `ReducedWitness`!)
  - Sequential counter auxiliaries for $\deg_G(v) \le \Delta$ (`n` counters) and $|E(H) \setminus E(H[W])| \ge T - |E(H[W])|$ (`1` counter), plus lex-sorting auxiliaries on $I_0$.

### 2. Clauses and Symmetry Breaking
1. **Fixed $H[W]$ & $G[U]$:** Unit clauses fixing $c(a, b) = 1, e(a, b) = 1$ for $(a, b) \in E(H[W])$, $c(a, b) = 0$ for non-edges of $H[W]$ (leaving $e(a, b)$ FREE on non-edges of $H[W]$!), and $e(a, b) = 1$ (resp. $e(a, b) = c(a, b) = 0$) on edges (resp. non-edges) of $G[U]$.
2. **Subgraph & Strong-Cliquehood:** $\neg c(a, b) \lor e(a, b)$ for $(a, b) \in \mathcal{P}_H$; for every vertex-disjoint pair $(a, b), (x, y) \in \mathcal{P}_H$, the 6-literal clause $\neg c(a, b) \lor \neg c(x, y) \lor e(a, x) \lor e(a, y) \lor e(b, x) \lor e(b, y)$.
3. **Degree & Clique-Size Bounds:** `atMostSeq(N_G(v), Δ)` for all $v \in V$; `atLeastSeq(H-pairs \ WxW, T - |E(H[W])|)`.
4. **Symmetry Breaking (100% Sound, Lean-friendly):**
   - `lex_ge_enc` sorting vertices of $I_0$ in lex-decreasing order of their length-$(2u + w)$ adjacency vector $(c(0, x), \dots, c(u-1, x), e(0, x), \dots, e(u+w-1, x))$ — pushes padded isolated vertices cleanly to the tail and breaks the entire $|I_0|!$ symmetry!
   - Optional stabilizer symmetry breaking on $\mathrm{Aut}(G[U])$ (e.g. sorting $\deg_{G, W \cup I_0}$ on symmetric vertices of $U$).
5. **$C_6$-Freeness:** Lazy CEGAR `c6_clause` cuts (pruned via `drat-trim -c` and proved sound in Lean via `validC6Tuple`, identical to `CNFC6_D5`), optionally seeded upfront with short $U$-$W$-$I_0$ $C_6$ tuples.

### 3. Estimated CNF Size & Measured Sanity-Check Performance (`/tmp/d6crit/check5_fixedW_sanity.py`)

| Leaf (`D, T, |U|, H[W], G[U], max_I0`) | `n` | `|H-pairs|` | Vars | Base Clauses | PySAT CEGAR Result (No LRAT) |
|---|---:|---:|---:|---:|---|
| **Control** `D=6 T=19 |U|=4 W=∅ G[U]=K4-e |I0|≤12` | 16 | 54 | 2,757 | 5,959 | **SAT** (`0.019 s`, `366` cuts; recovers $G_3^{(2)}$) |
| **Control** `D=6 T=20 |U|=5 W=∅ G[U]=K5 |I0|≤10` | 15 | 60 | 2,736 | 6,229 | **SAT** (`0.008 s`, `134` cuts; recovers hairy $K_5$) |
| **R7-A** `D=7 T=26 |U|=2 W=K4·K4 G[U]=∅ |I0|≤8` | 17 | 52 | 2,630 | 5,615 | **UNSAT** (`0.033 s`, `250` cuts) |
| **R7-B** `D=7 T=26 |U|=3 W=K4+pend G[U]=P3 |I0|≤12` | 20 | 64 | 4,120 | 8,909 | **UNSAT** (`0.141 s`, `100` cuts) |
| **R7-B** `D=7 T=26 |U|=3 W=K4+pend G[U]=∅ |I0|≤12` | 20 | 64 | 4,120 | 8,911 | **UNSAT** (`0.243 s`, `700` cuts) |
| **R7-B** `D=7 T=26 |U|=3 W=K2∨3K1 G[U]=P3 |I0|≤12` | 20 | 64 | 4,120 | 8,909 | **UNSAT** (`0.127 s`, `150` cuts) |
| **R7-B** `D=7 T=26 |U|=3 W=2K3 G[U]=K2 |I0|≤12` | 21 | 66 | 4,567 | 10,171 | **UNSAT** (`0.165 s`, `400` cuts) |

Every tested residual $\Delta = 7$ leaf is **smaller than $\Delta = 5$'s max CNF (`5,395 vars / 34,504 clauses`)** and solves in **`< 0.25 s`**!

### 4. Tiny Pilot Spec for the $\Delta = 7$ Residual SAT Search (Fits Box Strictly)
- **Envelope:** `/tmp/d7_tb_pilot/` only, sequential (1 solver job at a time via `run_low_d5.sh 1500`), `ulimit -v` / `prlimit --as=1.5 GB`, hard cap `< 15 min` total wall (`< 90 s` per leaf).
- **Step 1 (Catalog, `< 5 s`):** Enumerate exact canonical `{C_6, ExtR3}`-free graphs on $(7, 12)$ (R7-A) and on $W \in \{4, 5, 6\}$ with $|E| \in \{5, 6, 7\}$ (R7-B), verifying exact leaf count (`~40–45`).
- **Step 2 (6-Leaf LRAT + `cake_lpr` Pilot, `< 5 min`):** Run CEGAR $\to$ `drat-trim` core prune $\to$ CaDiCaL binary LRAT $\to$ `cake_lpr_safe` on:
  1. `R7-A`: `(K4·K4, G[U]=∅, |I0|≤8)` (plus any other `(7, 12)` graph found in Step 1);
  2. `R7-B` hardest 4 leaves: `(K4+pend, ∅, |I0|≤13)`, `(K2∨3K1, ∅, |I0|≤13)`, `(2K3, K2, |I0|≤13)`, `(K4, ∅, |I0|≤13)`;
  3. **Non-vacuity SAT control:** `D = 7, T = 25, |U| = 5, W = ∅, G[U] = K5, |I0| ≤ 15` (must return `SAT` recovering hairy $K_5$ with 3 pendants per core vertex!).
- **Go / No-Go Criteria:** **GO** if all 5 real leaves certify `s VERIFIED UNSAT` in `cake_lpr_safe` with `< 30 s` solve time, `< 20 MB` binary LRAT, and `< 500 MB` `cake_lpr` RSS each (projected full $\Delta = 7$ batch: `< 10 min` CPU, `< 100 MB` `.lrat.xz`, `< 1 GB` RSS!). **NO-GO** if any single leaf exceeds `90 s` SAT or `1.2 GB` `cake_lpr` RSS (in which case split `|I0|` or fix `c_u` profiles on $U \times W$).
