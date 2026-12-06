Neon gate-0B work, not a proof; native review pending

# GATE0B — List-Free Completeness Verifier for Cells $(2, 5)$ and $(1, 6)$ at $k = 4, \Delta = 9$

> **Scope & epistemic status:** Pure-Python research, list-free inductive proof architecture, explicit kernel-checkable certificate generator/verifier (`/tmp/k4d9_0b/gate0b.py`), oracle cross-checks against `genc8d7`, brute-force rule self-tests, and $\Delta = 10$ calibration for Gate 0B (`PLAN_K4D9_ERRATA.md` E3 & Phase 0 item 0B; `CRITIQUE_K4D9.md` `BLOCKING-3` & `MINOR-2`). Not a formal Lean proof; native review pending. All commands run sequentially under `ulimit -v 1500000`, `timeout 600`, `nice -n 19`.

---

## (1) Exact Claims, Induction Architecture & Gap Analysis

### 1.1 Setting and inherited hypotheses
Let $G = (V, E(G))$ be a finite simple $C_8$-free graph with maximum degree $\Delta(G) \le 9$, and let $C \subseteq E(G)$ be a strong clique in $G$ (every two edges $e_1, e_2 \in C$ either share a vertex or have a $G$-edge between an endpoint of $e_1$ and an endpoint of $e_2$). Write $H := (V, C)$ for the $C$-edge subgraph. Assuming $|C| \ge 43$ (seeking contradiction), the Tutte–Berge decomposition gives a barrier $U \subseteq V$ with $T := \sum_i \lfloor |Q_i|/2 \rfloor$ over the connected components $Q_i$ of $H - U$ and $|U| + T \le 7$.

Every induced subgraph $H[S]$ ($S \subseteq V$) inherits four **hereditary** properties (no $\Delta = 10$-specific assumptions):
1. **$C_8$-free:** $C_8 \not\subseteq H[S]$ (since $H[S] \subseteq G$).
2. **Maximum degree:** $\Delta(H[S]) \le \Delta(G) \le 9$.
3. **7-set dense-free (`K4D10M.K7.k7c`, verbatim for $\Delta \ge 6$):** $\forall K \subseteq S,\ |K| = 7 \implies e(H[K]) \le 17$. (In particular, `K4D10Y.Q8`/`HamCert` gives $U(8) \le 19$ verbatim.)
4. **Strong-clique-realizable in $G$:** Every edge of $H[S]$ belongs to the strong clique $C$ of the $C_8$-free graph $G$. In particular, two hereditary strong-clique obstructions apply to *any* induced subgraph $H[S]$:
   - **`SCCyc(9..15)`:** $H[S]$ contains no simple cycle $C_L$ of length $L \in \{9, \dots, 15\}$ (proved via a 15-leaf explicit-$C_8$ branching certificate over $G$-chords forced by strong-cliqueness; verified in §(2)).
   - **`SC-cut` (General Disjoint Cross-2-Matching Lemma):** $H[S]$ contains no pair of vertex-disjoint subsets $A', B' \subseteq S$ (neither having isolated vertices in $H[A'], H[B']$) such that $\tau(H[A']) \ge 2$, $\tau(H[B']) \ge 2$, and for every distinct $a_1, a_2 \in A'$ and distinct $b_1, b_2 \in B'$ there exist $j_A, j_B \in \{2,\dots,6\}$ with $j_A + j_B = 8$, a $j_A$-vertex path in $H[A']$ between $a_1, a_2$, and a $j_B$-vertex path in $H[B']$ between $b_1, b_2$.
     *Proof (10 lines, Kőnig-free):* Let $M$ be the bipartite graph of $G$-edges between $A'$ and $B'$. Since $E(H[A']), E(H[B']) \neq \emptyset$ are vertex-disjoint, strong-cliqueness yields some $a_0 b_0 \in M$. Because $\tau(H[A']) \ge 2$, some $e_1 \in E(H[A'])$ avoids $a_0$; strong-cliqueness with any $e_2 \in E(H[B'])$ gives $a_1 b_1 \in M$ with $a_1 \neq a_0$. If $b_1 \neq b_0$, $\{a_0 b_0, a_1 b_1\}$ is a 2-matching. Otherwise $b_1 = b_0$; since $\tau(H[B']) \ge 2$, some $e_2 \in E(H[B'])$ avoids $b_0$, forcing $a_2 b_2 \in M$ with $b_2 \neq b_0$, which forms a 2-matching with whichever of $a_0 b_0, a_1 b_0$ avoids $a_2$. Concatenating the two cross $G$-edges with the vertex-disjoint paths of vertex counts $j_A, j_B$ ($j_A + j_B = 8$) yields a $C_8$ in $G$. Note that `SC-cut` does **not** require $A', B'$ to be separated in $H$ or $G$—only $A' \cap B' = \emptyset$ and $E(H[A']), E(H[B']) \subseteq C$—so it is **strictly hereditary** (up-closed under adding edges or vertices).

Combining `SCCyc(9..15)` with Dirac's theorem (`KGLow.dirac_two_connected_cycle`, $s = 4$) immediately yields:
- **Lemma `No2ConnMinDeg4`:** For any $S \subseteq V$ with $8 \le |S| \le 15$, $H[S]$ cannot be simultaneously 2-connected and have $\delta(H[S]) \ge 4$.
- **Dense-free ladder $U_{c,9}(1..13) = [0, 1, 3, 6, 10, 15, 17, 19, 22, 25, 29, 32, 35]$** (and with `SC-cut`, sharpened below to $U_{\text{sc}}(11) \le 26, U_{\text{sc}}(12) \le 30, U_{\text{sc}}(13) \le 33$).

---

### 1.2 Exact claims needed by cells $(2, 5)$ and $(1, 6)$

#### Cell $(1, 6)$: $|U| = 1,\ T = 6$
Since $e(G[U]) = 0$ and $n_0 \le \Delta = 9$, $|C| \ge 43$ forces $e(H - U) \ge 34$. Checking every partition of $T = 6$ against the ladder $U_{c,9}(2t+1) = [0, 3, 10, 17, 22, 29, 35]$ (and $U_{c,9}(12) = 32$):
- All partitions except `[3, 3]` and `[6]` (13v) have $\sum U_{c,9}(|Q_i|) \le 32 < 34$ (`[5,1]`: $29+3=32$; `[4,2]`: $22+10=32$; `[3,2,1]`, `[2,2,2]`: $30$; 12v `[6]`: $32$).
- **Claim (1,6)-A (`[3, 3]`):** No two disjoint 7-vertex $C$-subgraphs $Q_1, Q_2$ can both have $e(Q_i) = 17$.
  *Pure-math closure (0 modules):* Any 7-vertex graph $Q$ with $e = 17$ has $\le 4$ missing edges and $\tau(Q) \ge 2$ (a 7v star has $\le 6$ edges). For any distinct $a_1, a_2 \in Q$, let $R = Q \setminus \{a_1, a_2\}$ ($|R| = 5$): among the $20$ ordered pairs $(u, w)$ in $R$, each missing edge incident to $\{a_1, a_2\}$ eliminates $4$ pairs and each missing edge inside $R$ eliminates $2$, so $\le 4 \times 4 = 16 < 20$ pairs are killed, leaving a $P_4$ ($a_1 - u - w - a_2$). Thus `SC-cut` ($P_4 + P_4$) closes `[3, 3]` abstractly.
- **Claim (1,6)-B ($U_{\text{sc}}(11) \le 26$):** Every 11-vertex strong-clique, $C_8$-free, 7-set dense-free graph $H$ with $\Delta(H) \le 9$ has $e(H) \le 26$. *(Certified end-to-end by our list-free induction below, using **no** `QH`.)*
- **Claim (1,6)-C ($U_{\text{sc}}(11) \le 26 \implies U_{\text{sc}}(12) \le 30 \implies U_{\text{sc}}(13) \le 33 < 34$):**
  - **$n = 12$ ($e \ge 31$):** If $\delta \le 3$, deleting a degree-$\le 3$ vertex gives an 11v graph with $e \ge 28 > 26$, contradicting (1,6)-B. Disconnected splits give $\le \max(26+0, 25+1, 22+3, 19+6, 17+10, 15+15) = 30 < 31$. 2-connected with $\delta \ge 4$ contradicts `No2ConnMinDeg4`. If a cut-vertex $s$ splits $H - s = A_0 \sqcup B_0$ with $\delta(H) \ge 4$, then $|A_0|, |B_0| \ge 4$ and $|A| + |B| = 13$ forces `8+5` ($\le 19 + 10 = 29 < 31$) or **`7+6`** ($|A| = 7, |B| = 6$, $e(A) \le 17, e(B) \le 15$, $e(A) + e(B) \ge 31$, $\deg_A(s) + \deg_B(s) \le 9$).
    *Pure-math closure of `7+6` (0 modules):* Since $e(B) \ge 14$, $B \in \{K_6, K_6 - e\}$, so $B_0 \in \{K_5, K_5 - e\}$ (every pair in $B_0$ has a Hamilton path $P_5$, since $\le 1$ missing edge kills $\le 4$ of the $6$ orderings of the remaining $3$ vertices [erratum E2, VERDICT_K4D9_0AB: 4, not 2, when the missing edge lies inside the middle triple; 4 < 6 still leaves a Hamilton $P_5$]) and $\deg_B(s) \ge 4$ (and $= 5$ when $e(B) = 15$). Hence $\deg_A(s) \le 9 - \deg_B(s)$ forces $e(A_0) = e(A) - \deg_A(s) \ge 12$ in both $(16,15)$ and $(17,14)$ cases! A 6v graph $A_0$ with $e \ge 12$ has $\le 3$ missing edges, so for any distinct $a_1, a_2 \in A_0$, $|A_0 \setminus \{a_1, a_2\}| = 4 > 3$ yields a common neighbor $P_3$; `SC-cut` ($P_3 + P_5$) closes `7+6`.
  - **$n = 13$ ($e \ge 34$):** If $\delta \le 3$, deleting a degree-$\le 3$ vertex gives a 12v graph with $e \ge 31$, contradicting $U_{\text{sc}}(12) \le 30$. Disconnected splits give $\le \max(30+0, 26+1, 25+3, 22+6, 19+10, 17+15) = 32 < 34$. 2-connected with $\delta \ge 4$ contradicts `No2ConnMinDeg4`. A cut-vertex $s$ with $\delta(H) \ge 4$ gives $|A| + |B| = 14$ with $|A|, |B| \ge 5$: `9+5` ($\le 22+10 = 32 < 34$), **`8+6`**, or **`7+7`**.
    - *Pure-math closure of `8+6` (0 modules):* $e(A) \le 19, e(B) \le 15$ forces $e(A) = 19, e(B) = 15$, so $B = K_6$, $B_0 = K_5$ (all-pairs $P_2, P_3, P_4, P_5$), $\deg_B(s) = 5 \implies \deg_A(s) \le 4 \implies e(A_0) \ge 15$ ($\le 6$ missing edges) on 7 vertices with $\delta(A_0) \ge 3$. For any distinct $a_1, a_2 \in A_0$, let $R = A_0 \setminus \{a_1, a_2\}$ ($|R| = 5$) and $S_i = N_R(a_i)$ ($|S_i| \ge 2$). If $S_1 \cap S_2 \neq \emptyset$ we get $P_3$ ($+ P_5 = C_8$); if an edge joins $S_1, S_2$ we get $P_4$ ($+ P_4 = C_8$); otherwise missing edges number $\ge (5 - |S_1|) + (5 - |S_2|) + |S_1||S_2| \ge 10 > 6$, contradiction!
    - *Pure-math closure of `7+7` (0 modules):* $e(A) = e(B) = 17$, $\deg_A(s) + \deg_B(s) \le 9$, $\delta(A_0), \delta(B_0) \ge 3$, $e(A_0), e(B_0) \ge 11$, and $e(A_0) + e(B_0) \ge 25$. WLOG $e(A_0) \ge 13$ ($\le 2$ missing edges on 6v): every pair in $A_0$ has $P_3$ ($4 > 2$), $P_4$ ($12 - 2\cdot 3 > 0$), and $P_5$ ($24 - 2\cdot 8 > 0$). In $B_0$ ($\le 4$ missing edges on 6v, $\delta(B_0) \ge 3$), for any $b_1 \neq b_2$ with $R = B_0 \setminus \{b_1, b_2\}$ ($|R| = 4$) and $|N_R(b_i)| \ge 2$, either $N_R(b_1) \cap N_R(b_2) \neq \emptyset$ ($P_3 + P_5 = C_8$), or an edge joins them ($P_4 + P_4 = C_8$), or there are $\ge 2 + 2 + 4 = 8 > 4$ missing edges, contradiction!

#### Cell $(2, 5)$: $|U| = 2,\ T = 5$
Let $U = \{x_0, x_1\}$. If $x_0 \sim x_1$ in $G$, then $C_{\text{in}} \le 1$ and $n_0, n_1 \le 8$, so $|C| \ge 43 \implies e(H - U) \ge 26$; if $x_0 \not\sim x_1$, then $C_{\text{in}} = 0$ and $n_0, n_1 \le 9$, so $|C| \ge 43 \implies e(H - U) \ge 25$ (with $n_0 = n_1 = 9$ forced at $e = 25$). In particular, if $Q$ is the sole non-trivial component of $H - U$ with $e = e(H[Q]) \ge 25$, then:
- **Rule `(2,5)-QH`:** If $H[Q]$ admits no admissible pair $(S, T)$ (`K4D10Z.AdmS`) and every $P_7$-free subset $S \subseteq Q$ satisfies $|S| \le a$ with $2a < 43 - e - \mathbf{1}_{e \ge 26}$ (i.e. $a \le 8$ at $e = 25$; $a \le 7$ at $e = 26$), then no $C$-edge leaves $U \cup Q$, so $n_x \le a$ and $|C| \le \mathbf{1}_{e \ge 26} + 2a + e \le 42$.
- **Rule `Deg9SatEdge` (closes all 3 named 11v $e = 25$ survivors uniformly, plus 27 other 11v graphs and the sole surviving 10v $e = 25$ graph!):** Suppose $H[Q]$ has an edge $h_0 h_1 \in E(H[Q])$ with $\deg_{H[Q]}(h_0) = \deg_{H[Q]}(h_1) = 9$, and let $S_9 := \{v \in Q : \deg_{H[Q]}(v) = 9\}$. Since $\Delta(G) \le 9$, no vertex outside $Q$ is $G$-adjacent to any vertex of $S_9$. Therefore: (i) no $C$-edge $xw$ ($x \in U, w \notin U \cup Q$) can exist (contradicting strong-cliqueness with $h_0 h_1 \in C$), so $N^C_{\text{out}}(x) \subseteq N_G(x) \cap (Q \setminus S_9)$; and (ii) $N_G(x) \cap (Q \setminus S_9)$ is $P_7$-free in $H[Q]$. If either $|Q \setminus S_9| < \lceil (43 - e - \mathbf{1}_{e \ge 26}) / 2 \rceil$ or a single $P_7$ in $H[Q]$ has both endpoints in $Q \setminus S_9$ (giving $|N_G(x) \cap (Q \setminus S_9)| \le |Q \setminus S_9| - 1$), or more generally $\max\{|S| : S \subseteq Q \setminus S_9,\ S \text{ is } P_7\text{-free in } H[Q]\} \le a_{\text{sat}}$ with $2 a_{\text{sat}} < 43 - e - \mathbf{1}_{e \ge 26}$, then $|C| \le 42$! *(For `idx 0`, $S_9 = \{8,10\}$, $|Q \setminus S_9| = 9$ and any single $P_7$ between two vertices of $Q \setminus S_9$ already gives $n_x \le 8 < 9$, with actual $a_{\text{sat}} = 2$; for `idx 1` and `idx 9`, $|S_9| = 3 \implies |Q \setminus S_9| = 8 < 9$ immediately without even a $P_7$! We also check `Hub′` explicitly on `idx 0, 1` in §(2).)*

Checking all partitions of $T = 5$ reaching $e(H - U) \ge 25$:
- `[3,1,1]`, `[2,2,1]`, and finer partitions have $\sum U_{c,9} \le 23 < 25$.
- **Claim (2,5)-A (`[3, 2]`):** $6\text{v}+5\text{v}$ ($K_6 + K_5$) or $7\text{v} (e_1 \in \{15,16,17\}) + 5\text{v} (e_2 \in \{8,9,10\})$ with $e_1 + e_2 \ge 25$.
  *Pure-math closure (0 modules):* $K_6 + K_5$ closes by $P_4 + P_4$. For $7\text{v} + 5\text{v}$: every 5v graph $Q_2$ with $e_2 \ge 8$ has $\tau \ge 2$ and all-pairs $P_3, P_4$ (plus $P_5$ when $e_2 \ge 9$, as $K_5$ or $K_5 - e$). For $Q_1$ on 7v: if $e_1 = 17$, Claim (1,6)-A gives all-pairs $P_4$ ($+ P_4$ in $Q_2$). If $e_1 \in \{15, 16\}$ and $\exists v \in Q_1$ with $\deg(v) \le 1$, then $Q_1 \setminus \{v\} \in \{K_6, K_6 - e\}$ gives all-pairs $P_4$ ($+ P_4$ in $Q_2$). Otherwise $\delta(Q_1) \ge 2$: for any distinct $a_1, a_2 \in Q_1$, $R = Q_1 \setminus \{a_1, a_2\}$ ($|R| = 5$), $S_i = N_R(a_i)$ ($|S_i| \ge 1$). If $S_1 \cap S_2 \neq \emptyset$, we get $P_3$ ($+ P_5$ in $Q_2$, since $e_2 \ge 25 - 16 = 9$!). If $S_1 \cap S_2 = \emptyset$: at $e_1 = 16$ ($\le 5$ missing edges), $(5-|S_1|)+(5-|S_2|) \ge 5$ forces 0 missing edges inside $R = K_5$, giving an edge between $S_1, S_2 \implies P_4$ ($+ P_4$); at $e_1 = 15$ ($\le 6$ missing edges), $e_2 = 10$ ($Q_2 = K_5$), $|S_1|+|S_2| \le 2$ would force $\ge 8 > 6$ missing edges, so $|S_1||S_2| \ge 2 > 1$ (since at most $1$ missing edge lies in $R$), again yielding an edge between $S_1, S_2 \implies P_4$ ($+ P_4$).
- **Claim (2,5)-B (`[4, 1]`):** $9\text{v} (e = 22) + K_3$ (only possible pair reaching $25$, since $U(8)+3=22, U(9)+1=23$). Covered directly by our 9v base tree: the unique dense-free $C_8$-free 9v $e \ge 22$ survivor paired with $K_3$ closes by `SC-cut` (and `(2,5)-QH`).
- **Claim (2,5)-C (`[5]` 10v, $e \ge 25$):** Covered directly by our `9v -> 10v` induction: every strong-clique 10v $e \ge 25$ graph closes by `SC-cut` or `Deg9SatEdge` (and `(2,5)-QH`), leaving **0** survivors.
- **Claim (2,5)-D (`[5]` 11v, $e \ge 25$):** Covered directly by our `10v -> 11v` induction: every strong-clique 11v $e \ge 25$ graph closes by `SC-cut`, `(2,5)-QH`, or `Deg9SatEdge` (explicitly matching the 3 named `e = 25` survivors `idx 0, 1, 9` after `SC-cut + QH`, and closing all 3 via `Deg9SatEdge` + `Hub′` on `idx 0, 1`).

---

### 1.3 The list-free induction `9v e>=19 -> 10v e>=22 -> 11v e>=25` and why every graph arises this way

**Theorem `DeltaLe3` (No hidden `geng`/`genc8d7` dependence; eliminates ALL 10v and 11v cut-splits!):**
*Every strong-clique-realizable $C_8$-free induced subgraph $H[S]$ on $n \in \{9, 10, 11\}$ vertices satisfies $\delta(H[S]) \le 3$.*

*Proof:* Suppose for contradiction $\delta(H[S]) \ge 4$.
1. **2-connected:** Impossible by `No2ConnMinDeg4` (Dirac + `SCCyc(9..11)`).
2. **Disconnected:** $S = A \sqcup B$ with $|A|, |B| \ge \delta + 1 \ge 5$, so $(|A|, |B|) \in \{(5, 5), (6, 5)\}$ ($n = 9$ impossible). Here $H[B] = K_5$ has $\tau = 4 \ge 2$ and all-pairs $P_4$; and $H[A]$ on 5v ($K_5$) or 6v ($\delta \ge 4$: for any $a_1 \neq a_2$, pick $x \in N(a_1) \setminus \{a_2\}$, then $|N(x) \cap R'| \ge 2$ and $|N(a_2) \cap R'| \ge 2$ inside the 3-element set $R' = A \setminus \{a_1, a_2, x\}$ force a common neighbor $y$, giving $a_1 - x - y - a_2$) has $\tau \ge 2$ and all-pairs $P_4$. `SC-cut` ($P_4 + P_4$) gives $C_8$.
3. **Connected with cut vertex $s$:** $S \setminus \{s\} = A_0 \sqcup B_0$ with no $H$-edges between $A_0, B_0$. Every $a \in A_0$ has $N_{H[S]}(a) \subseteq (A_0 \setminus \{a\}) \cup \{s\}$, so $\delta(H[A_0]) \ge 3$ and $|A_0| \ge 4$; similarly $\delta(H[B_0]) \ge 3$ and $|B_0| \ge 4$. Any graph on $\ge 4$ vertices with $\delta \ge 3$ has $\tau \ge 2$. Since $|A_0| + |B_0| = n - 1 \in \{8, 9, 10\}$, WLOG $(|A_0|, |B_0|) \in \{(4,4), (5,4), (5,5), (6,4)\}$:
   - $|V| = 4, \delta \ge 3 \implies K_4$ (all-pairs $P_2, P_3, P_4$).
   - $|V| = 5, \delta \ge 3 \implies \Delta(\overline{G}) \le 1$, which gives all-pairs $P_4$: for $x \neq y$ and $R = V \setminus \{x, y\} = \{r_1, r_2, r_3\}$, at most one vertex of $R$ misses $x$ (say $r_2, r_3 \sim x$), at most one misses $y$, and if $r_1 \not\sim x$ then $r_1$ has no other non-neighbor ($r_1 \sim y, r_2, r_3$); picking $r_i \in \{r_2, r_3\}$ adjacent to $y$, either $r_2 \sim r_3$ gives $x - r_{5-i} - r_i - y$, or $r_2 \not\sim r_3$ forces $r_2, r_3 \sim y$ and $r_i \sim r_1$ (via $r_1 \sim y$ if $r_1 \not\sim x$, else both $r_1, r_2$ work) gives $x - r_2 - r_1 - y$.
   - $|V| = 6, \delta \ge 3 \implies$ 2-connected (no component or cut-side can have size $\le 3$ or $\le 2$ with $\delta \ge 3$), so Dirac gives a $C_6$, whose longer arc between any two vertices has $j_A \in \{4, 5, 6\}$ vertices.
   Hence $(4,4)$, $(5,4)$, $(5,5)$ close by `SC-cut` ($P_4 + P_4$), and $(6,4)$ closes by `SC-cut` ($j_A \in \{4,5,6\}$ + $j_B = 8 - j_A \in \{4,3,2\}$ in $K_4$). $\square$

**Consequence (the complete list-free induction):**
Define $\mathcal{S}(n, e_{\min})$ to be the class of all $n$-vertex strong-clique-realizable, $C_8$-free, 7-set dense-free, $\Delta \le 9$ graphs $H$ with $e(H) \ge e_{\min}$.
1. **Base (`n = 9, e >= 19`, NO-QH 2-level individualisation tree):**
   Because $e(H) \ge 19 > 0$, a maximum-degree vertex $v_0$ has $d_0 = \deg(v_0) \in \{1, \dots, 8\}$ and $N(v_0) \neq \emptyset$, so picking $v_1 \in N(v_0)$ of maximum degree and sorting the 6 cells (`K4D10Z.Norm`, verbatim — **automatically covers disconnected 9v graphs** since isolated vertices land in cell 5!) maps every $H \in \mathcal{S}(9, 19)$ into one of the 120 root patterns $(d_0, k_1, k_2)$. Running the NO-QH branching tree (propagating $C_8$-forbids with explicit 8-cycle witnesses, degree bounds `deg`/`sum`, and optionally up-closed `dense7` witnesses) produces a finite set of labelled survivors; every survivor is either closed by `dense7` or `SC-cut` or mapped via an explicit permutation `.iso` to a canonical representative list $\mathcal{R}_9$.
   - *Critique baseline (no early `dense7`):* `39,080` leaves $\to$ `2,589` labelled survivors (`747` `gen9lean` modules).
   - *With up-closed `dense7` inside the tree:* `37,960` leaves $\to$ `1,858` labelled survivors (`725` modules) $\to$ `397` dense-free iso classes (`395` connected + `2` disconnected) $\to$ **`384`** `SC-cut`-viable canonical 9v representatives $\mathcal{R}_9$ (`13` closed by hereditary `SC-cut`, as found by gate0b.py's *restricted* witness search: disconnected, cut-vertex and 2-core splits [erratum E1]).
2. **Step `9v -> 10v` (`n = 10, e >= 22`):**
   Let $H_{10} \in \mathcal{S}(10, 22)$. By Theorem `DeltaLe3`, $\exists v \in V(H_{10})$ with $\deg_{H_{10}}(v) \le 3$. Deleting $v$ leaves $H_9 := H_{10} - v \in \mathcal{S}(9, 19)$ (every hereditary property is preserved, and $e(H_9) \ge 22 - 3 = 19$), so $H_9 \cong R$ for some $R \in \mathcal{R}_9$. Thus $H_{10} \cong R +_N v_9$ for some $N \subseteq \{0..8\}$ with $\max(0, 22 - e(R)) \le |N| \le 3$. Checking every $(R, N)$ pair with explicit `.c8`, `.dense7`, or `.iso` certificates—and closing the `SC-cut`-killed 10v canonical classes once each—yields the exact canonical list $\mathcal{R}_{10}$ of strong-clique-viable 10v graphs (`141` graphs, including the `1` disconnected intermediate `(9v e=22) + K1`!).
3. **Step `10v -> 11v` (`n = 11, e >= 25`):**
   Let $H_{11} \in \mathcal{S}(11, 25)$. By Theorem `DeltaLe3`, $\exists v \in V(H_{11})$ with $\deg_{H_{11}}(v) \le 3$. Deleting $v$ leaves $H_{10} := H_{11} - v \in \mathcal{S}(10, 22)$, so $H_{10} \cong R$ for some $R \in \mathcal{R}_{10}$, and $H_{11} \cong R +_N v_{10}$ for some $N \subseteq \{0..9\}$ with $\max(0, 25 - e(R)) \le |N| \le 3$. Checking every $(R, N)$ pair closes every $H_{11}$ by `.deg_gt9`, `.c8`, `.dense7`, or `.iso` to a canonical 11v class, where:
   - Every $e \ge 27$ class closes by `SC-cut` alone (**no `QH`**, proving $U_{\text{sc}}(11) \le 26$!).
   - Every $e \in \{25, 26\}$ class closes by `SC-cut`, `(2,5)-QH`, or `Deg9SatEdge` (with the 3 named `e = 25` post-`SC-cut + QH` survivors `idx 0, 1, 9` explicitly identified and closed by `Deg9SatEdge`, plus `Hub′` verified on `idx 0, 1`).

---

### 1.4 Gaps identified in the plan & critique (and how they are closed here)
1. **Gap 1 — Missing `d = 0` attachments and disconnected intermediates in `crit3c_34_25_w70.py`:**
   The critique's `35,799` (`9v->10v`) and `44,725` (`10v->11v`) counts restricted to **connected** parents (`395` at 9v, `343` at 10v) and started at $d = \max(1, e_{\text{next}} - e_{\text{prev}})$, omitting:
   - the `2` disconnected 9v $e = 19$ graphs (`(8v e=19) + K1`, adding $2 \times \binom{9}{3} = 168$ attachments) and the `d = 0` attachment on the unique 9v $e = 22$ graph (`+1` attachment $\implies 35,968$ raw, producing the disconnected 10v intermediate `(9v e=22) + K1`),
   - the `1` disconnected 10v $e = 22$ graph (`(9v e=22) + K1`, adding $\binom{10}{3} = 120$ attachments—which **can** produce *connected* 11v $e = 25$ graphs when $v_{10}$ connects the isolated vertex to the 9v component!) and `d = 0` on the `2` 10v $e = 25$ graphs (`+2` attachments $\implies 44,847$ raw).
   *Fix:* Include all disconnected intermediates and $d \ge \max(0, e_{\text{next}} - e_{\text{prev}})$ in both steps.
2. **Gap 2 — Graphs with $\delta \ge 4$ (`1` at 9v, `9` at 10v, `117` at 11v) do NOT arise by degree-$\le 3$ attachment:**
   In `genc8d7`, `K_5 · K_5` (`9v e=20`), `9` graphs at `10v` (incl. `K_6 · K_5` at `e = 25`), and `117` graphs at `11v` (incl. `K_6 + K_5` at `e = 25` and `6+6`/`7+5` gluings up to `e = 29`) have $\delta \ge 4$. Without an explicit theorem eliminating $\delta \ge 4$, degree-$\le 3$ attachment alone is **incomplete**.
   *Fix:* Theorem `DeltaLe3` eliminates ALL $\delta \ge 4$ strong-clique graphs on 9/10/11 vertices purely mathematically (0 certificate modules), and our oracle cross-check (§(3)) verifies that every `genc8d7` graph not reached by our induction has a verified `SC-cut` witness.
3. **Gap 3 — Duplicate work & `SC-cut` 2-core:**
   The critique counted `99` `QH`-closed 11v graphs and `44,725` `10v->11v` checks without hereditary `SC-cut` pruning at 9v/10v. Because `SC-cut` is strictly hereditary, pruning the `13` `SC-cut`-killed 9v reps and `203` `SC-cut`-killed 10v reps cuts `10v->11v` from `44,847` down to **`18,051`** raw checks (only `141` viable 10v parents!), while adding 2-core `SC-cut` + `Deg9SatEdge` drops the number of 11v graphs strictly needing `(2,5)-QH` from `99` down to **`14`**.
4. **Gap 4 — `idx 9` misclassification (`MINOR-2`):**
   Confirmed: `idx 9` (`degs = [9,9,9,4,3^6,1]`, $\tau = 4$) is not a 3-hub `Hub′` graph, whereas `Deg9SatEdge` closes all three survivors (`idx 0`, `idx 1`, `idx 9`) uniformly in one 10-line lemma.

---

## (2) Implementation (`/tmp/k4d9_0b/gate0b.py`) & End-to-End Run Results

### 2.1 Explicit per-leaf certificate design (Lean kernel-evaluatable, zero SAT/solvers)
Implemented in `/tmp/k4d9_0b/gate0b.py` as two strictly separated layers: a **certificate generator** (no `geng`/`genc8d7`, no SAT) and an independent **pure kernel-style verifier** (`verify_*`, zero `networkx`, zero search, mirroring `K4D10S.CS` + `K4D10Z.{Sound,Chk}` bit-matrix evaluation on `Nat` bit `16*a + b`):

| Stage | Certificate leaf / node types | Explicit witness verified by `decide +kernel` mirror |
|---|---|---|
| **Stage 0: `SCCyc(9..15)`** | `forb`, `unit`, `contra`, `branch` | Explicit 8-vertex list `c` (`witOK L A c`) for every $C_8$ forbid; explicit strong-clique 4-clause index `ci` for unit propagation, branching, and empty-clause contradiction. |
| **Stage 1: `9v e>=19` NO-QH tree** | `forb`, `split`, `deg`, `sum`, `dense7`, `surv` | Exact `K4D10Z.Chk` semantics across all 120 root patterns `(d0, k1, k2)` with transitively closed `geOf`: explicit 8-vertex `c` on `forb`, direct `(i, j) ∈ ge` with `Dn F i < cntA A j` on `deg`, 1-pass `sumD ge F < 38` on `sum`, explicit 7-vertex list `S7` spanning $\ge 18$ edges in `A` on `dense7`, and complete-graph check `full(A, F)` on `surv`. |
| **Stage 2: 9v canon & `[4,1]`** | `iso`, `dense7`, `sc_cut` | Explicit bijection `perm: Fin 9 → Fin 9` (`A_src(i,j) == A_dst(perm[i],perm[j])`); explicit `SC-cut` witness `(A', B', tauA, tauB, pathsA, pathsB)` (disjoint sets, per-vertex avoiding edge in $H[A']/H[B']$ proving $\tau \ge 2$ and no isolated vertices, compact list of explicit simple paths covering complementary lengths $j_A + j_B = 8$ for all pairs). |
| **Stage 3: `9v -> 10v` (`e >= 22`)** | `c8`, `dense7`, `iso` + 10v `sc_cut`, `deg9_sat`/`qh25` | Exhaustive degree-$\le 3$ attachments (`d ∈ [max(0, 22-e) .. 3]`, incl. `d = 0`): explicit 8-cycle list `c8`, explicit 7-subset `S7`, or explicit `Fin 10` permutation `perm` to canonical 10v class; 10v hereditary `SC-cut` certs; explicit `Deg9SatEdge` + `(2,5)-QH` cert closing the sole viable 10v $e = 25$ class. |
| **Stage 4: `10v -> 11v` (`e >= 25`)** | `deg_gt`, `c8`, `dense7`, `iso` + 11v `sc_cut`, `qh25`, `deg9_sat` | Exhaustive degree-$\le 3$ attachments (`d ∈ [max(0, 25-e) .. 3]`, incl. `d = 0`): explicit vertex `v` with `deg(v) > 9`, explicit `c8`, explicit `S7`, or explicit `Fin 11` permutation `perm`. Reached canonical 11v classes closed by `SC-cut` (alone for all $e \ge 27$, proving $U_{\text{sc}}(11) \le 26$), `(2,5)-QH` (`R7, R6, w7, w6, a` + `abound` DFS + 4-class `nd` DFS), or `Deg9SatEdge` (`h0, h1, S9, w7, a_sat`). |

### 2.2 End-to-end execution results (`ulimit -v 1500000; timeout 600 nice -n 19 python3 /tmp/k4d9_0b/gate0b.py`)
We ran and verified **both** configurations end-to-end:
- **Mode A (Recommended):** early up-closed `.dense7` inside the 9v tree + hereditary `SC-cut` pruning at 9v and 10v.
- **Mode B (Critique baseline):** no early `.dense7` in 9v tree (reproducing `CRITIQUE_K4D9.md`'s exact `39,080` leaves / `2,589` labelled survivors / `747` `gen9lean` modules) and no hereditary `SC-cut` pruning at 9v/10v.

| Metric | Mode A (Recommended: early `dense7` + hered. `SC-cut`) | Mode B (Critique baseline: no early `dense7`, no hered. `SC-cut`) |
|---|---:|---:|
| **Stage 0 `SCCyc(9..15)`** | **7/7 VERIFIED**, `15` leaves, `379` C8-forbs (`0.014s`) | **7/7 VERIFIED**, `15` leaves, `379` C8-forbs (`0.009s`) |
| **Stage 1 `9v e>=19` NO-QH tree** | `75,850` nodes, **`37,960` leaves** (`15,589` deg, `20,146` sum, `367` d7, `1,858` surv), `69,176` forbs, **`725` `gen9lean` mods** | `78,090` nodes, **`39,080` leaves** (`16,332` deg, `20,159` sum, `0` d7, `2,589` surv), `69,546` forbs, **`747` `gen9lean` mods** |
| **Stage 2 9v canon + `[4,1]`** | `1,858` labelled $\to$ `397` dense-free iso classes $\to$ `13` `SC-cut` closed, **`384` viable parents**; `[4,1]` closed `1/1` | `2,589` labelled (`731` d7) $\to$ `397` dense-free iso classes $\to$ **`397` parents**; `[4,1]` closed `1/1` |
| **Stage 3 `9v -> 10v` (`e >= 22`)** | **`34,687` attachments** (`33,706` c8, `100` d7, `881` iso) $\to$ `307` 10v classes (`166` `SC-cut`, **`141` viable**; `10v e=25`: `1/1` closed) | **`35,968` attachments** (`34,570` c8, `160` d7, `1,238` iso) $\to$ `335` 10v classes (**`335` parents**; `10v e=25`: `1/1` closed) |
| **Stage 4 `10v -> 11v` (`e >= 25`)** | **`18,051` attachments** (`14,471` c8, `3,170` deg>9, `20` d7, `390` iso) $\to$ **`155` 11v classes** (`e=25: 149`, `e=26: 6`, **`e>=27: 0`**!) | **`43,466` attachments** (`36,322` c8, `4,404` deg>9, `320` d7, `2,420` iso) $\to$ **`662` 11v classes** (`e=25: 545`, `e=26: 112`, `e=27: 5`) |
| **11v closure breakdown** | `SC-cut`: `111` (`110` e25, `1` e26); `Deg9SatEdge` (also `QH`): `27` (`22` e25, `5` e26); `QH25`-only: **`14`** (all e25); named post-`(SC+QH)` survivors closed by `Deg9SatEdge`: **`3`** | `SC-cut`: `618` (`506` e25, `107` e26, `5` e27); `Deg9SatEdge` (also `QH`): `27` (`22` e25, `5` e26); `QH25`-only: **`14`**; named post-`(SC+QH)` survivors closed by `Deg9SatEdge`: **`3`** |
| **$U_{\text{sc}}(11) \le 26$ (no `QH`)** | **PROVED (`0` `e >= 27` classes even reached!)** | **PROVED (`5/5` reached `e = 27` classes closed by `SC-cut` alone)** |
| **Named 11v `e=25` survivors** | Exact **3** classes (`[9,9,8,3^8]`, `[9,9,9,3^7,2]`, `[9,9,9,4,3^6,1]`), **3/3 closed by `Deg9SatEdge`** (and single-hub `Hub′` F1+F2 also succeeds on all 3!) | Identical **3** classes, **3/3 closed by `Deg9SatEdge`** |
| **Total leaves (all stages)** | **`92,907`** | **`121,782`** |
| **Open cases / Closure %** | **`0` open / `100.0%` CLOSED (all stages VERIFIED OK)** | **`0` open / `100.0%` CLOSED (all stages VERIFIED OK)** |
| **End-to-end runtime** | **`9.49 s`** (pure verifier time: `~0.6 s`) | **`16.00 s`** (pure verifier time: `~0.7 s`) |
| **Peak RSS (`VmHWM`)** | **`80.3 MiB`** | **`124.2 MiB`** (cumulative same-process after Mode A) |
| **Projected Lean modules ($\le 100$ leaves/mod)** | **`1,317` modules** (`≤ 3,000` budget: **43.9% of cap!**) | **`1,627` modules** (`≤ 3,000` budget: **54.2% of cap!**) |

#### Module count breakdown (conservative packing, $\le 100$ leaves/module; `SC-cut` $\le 25$/mod; 11v `QH25` $\le 5$/mod)
- **Mode A (`1,317` modules):** `SCCyc(9..15)`: `2`; 9v base tree (`gen9lean` $L=400, \le 100$ leaves/mod + `Root/Roots/Sound/Chk`): `729`; 9v canon + `SC-cut`/`[4,1]`: `20`; `9v->10v` attachments: `347`; 10v `SC-cut` + `e=25`: `8`; `10v->11v` attachments: `181`; 11v `SC-cut`: `5`; 11v `Deg9SatEdge`: `2`; 11v `QH25` (`14` graphs): `3`; shared Mathlib bridges & pure-math lemmas (`DeltaLe3`, `SC-cut`, `7+6`, `8+6`, `7+7`, `[3,3]`, `[3,2]`, `Cell25`, `Cell16`): `20`.
- **Mode B (`1,627` modules):** `SCCyc`: `2`; 9v base tree: `751`; 9v canon: `27`; `9v->10v`: `360`; 10v `e=25`: `2`; `10v->11v`: `435`; 11v `SC-cut`: `25`; 11v `Deg9SatEdge`: `2`; 11v `QH25`: `3`; bridges: `20`.

**Key takeaway from Mode A:** Because hereditary `SC-cut` pruning eliminates `166` of the `307` reached 10v classes before Stage 4, **zero** 11v graphs with $e \ge 27$ are even reached by `10v -> 11v` (all `49` `e >= 27` graphs in `genc8d7` either have $\delta \ge 4$ or only delete down into `SC-cut`-killed 10v graphs), cutting total leaves to `92,907` and total modules to **`1,317`**. Also noteworthy: `Deg9SatEdge` closes **30/44** of the `SC-cut`-surviving 11v graphs (including all 3 named survivors, using 0 `P7` witnesses for `idx 1, 9` and 1 single `P7` witness for `idx 0`), leaving only **14** 11v graphs requiring `(2,5)-QH`.

---

## (3) Independent Oracle Cross-Check (`genc8d7`) & Brute-Force Self-Test of Every Rule

Implemented and run in `/tmp/k4d9_0b/crosscheck_selftest.py` (`45.93 s`, 0 failures).

### 3.1 Independent oracle cross-check against `exp04` (`genc8d7 -q -D9`)
We compared the exact isomorphism classes reached by our list-free induction against the exhaustive `genc8d7` enumerations (`9v e>=19: 397` [395 conn + 2 disc], `10v e>=22: 344` [343 conn + 1 disc], `11v e>=25: 885` [882 conn + 3 disc]):

| Level | `genc8d7` oracle | Mode A reached | Mode A unreached (all verified `SC-cut`!) | Mode B reached | Mode B unreached (all verified `SC-cut`!) | Spurious (A / B) |
|---|---:|---:|---:|---:|---:|---:|
| **9v ($e \ge 19$)** | `397` (`395c + 2d`) | **`397 / 397`** | `0` | **`397 / 397`** | `0` | `0 / 0` |
| **10v ($e \ge 22$)** | `344` (`343c + 1d`) | **`307 / 344`** | `37` (`9` $\delta \ge 4$ + `28` from `SC-cut` 9v; **37/37 `SC-cut`**) | **`335 / 344`** | `9` (exact `9` $\delta \ge 4$; **9/9 `SC-cut`**) | `0 / 0` |
| **11v ($e \ge 25$)** | `885` (`882c + 3d`) | **`155 / 885`** | `730` (`117` $\delta \ge 4$ + `613` from `SC-cut` 10v; **730/730 `SC-cut`**) | **`662 / 885`** | `223` (`117` $\delta \ge 4$ + `106` from $\delta \ge 4$ 10v; **223/223 `SC-cut`**) | `0 / 0` |

- **Completeness of strong-clique-viable graphs:** **44 / 44** (`100%`) of the `SC-cut`-surviving `11v e>=25` oracle graphs (`39` at $e=25$, `5` at $e=26$) are reached by Mode A (`0` missed), and every single unreached oracle graph in both modes is independently verified to carry an `SC-cut` obstruction (so no strong-clique graph is ever missed).
- **Reality of named survivors:** The 3 post-`(SC-cut + QH)` 11v $e = 25$ survivors produced by Mode A and Mode B match the exact `genc8d7 -c -D9 11 25:25` indices **`idx = 0`** (`[9,9,8,3^8]`, $\tau = 3$), **`idx = 1`** (`[9,9,9,3^7,2]`, $\tau = 3$), and **`idx = 9`** (`[9,9,9,4,3^6,1]`, $\tau = 4$), with `0` spurious graphs at any stage.

### 3.2 Brute-force self-test of every closing rule (`0` failures)
Every closing rule was re-verified by completely independent brute-force / PySAT / tamper-rejection tests:

1. **Rule 1 (`SCCyc(9..15)`):** Independent PySAT (`cadical195`) CEGAR encoding proved **`7/7` UNSAT** for $L = 9..15$; positive control $L = 7$ confirmed **SAT** ($K_7$); `2/2` tamper mutations (corrupted $C_8$ witness, false `contra`) rejected by `verify_sccyc_cert`.
2. **Rule 2 (9v NO-QH tree + `dense7`):** Tested `1,191` random vertex relabellings of all `397` real oracle 9v graphs (`3×` each) by normalizing via `K4D10Z.Norm` and tracing their exact root tree—**`1,191 / 1,191` reached a matching `.surv` leaf (`0` false closures)**! Also tested `1,000` random 9v graphs ($e \in [15..28]$): every invalid ($C_8$-containing, 7-set dense, or $e \le 18$) graph was closed (`0` false survivors), and `2/2` tamper mutations (`deg`, `dense7`) were rejected by `verify_9v_base_tree`.
3. **Rule 3 (`SC-cut` + all 6 pure-math lemmas):** Independently brute-force checked all **`908`** emitted `SC-cut` certificates across Mode A and Mode B, explicitly testing all **`146,202` vertex-disjoint cross 2-matchings** $a_1 b_1, a_2 b_2 \in A' \times B'$ for a real $C_8$ (`0` failures). Independently brute-force checked all 6 pure-math lemmas from §1.2–1.3 over `graph_atlas_g()` (`DeltaLe3` building blocks: `1 + 3 + 19` graphs; `[3,3]`: `10/10`; `7+6`: `9/9`; `8+6`: `64/64`; `7+7`: `13` graphs / `36/36` pairs; `[3,2]`: `123/123` pairs—`0` failures). Negative control $K_3 + K_3$ returned `None` and overlapping $A' \cap B'$ tamper was rejected.
4. **Rule 4 (`(2,5)-QH`):** Exhaustive $2^n$-subset brute-force check on all **`42`** `QH`-closed graphs (`1` at 10v + `41` at 11v) confirmed `0` admissible pairs and exact `2 * amax < min_need` (`0` false closures). Negative check confirmed all 3 named survivors possess real admissible pairs (`|AdmS| = 43` on `idx 0`, `43` on `idx 1`, `2` on `idx 9`); `2/2` tamper tests rejected.
5. **Rule 5 (`Deg9SatEdge` + `Hub′` + PySAT CEGAR):** Exhaustive $2^{|V \setminus S_9|}$-subset brute-force check on all **`31`** `Deg9SatEdge`-closed graphs (`1` at 10v + `30` at 11v, incl. `idx 0, 1, 9`) confirmed `0` failures and tamper rejection. Specifically on the 3 named survivors:
   - `idx 0` (`[9,9,8,3^8]`, $\tau = 3$): `Deg9SatEdge` closes with `|S9| = 2`, **`1` single $P_7$ witness**, `a_sat = 8 < 9`; single-hub `Hub′` (`F1 + F2`, `max_miss = 3 < deg_h`) also succeeds on all 3 hubs `(9, 9, 8)`.
   - `idx 1` (`[9,9,9,3^7,2]`, $\tau = 3$): `Deg9SatEdge` closes with `|S9| = 3`, **`0` $P_7$ witnesses**, `a_sat = 8 < 9`; single-hub `Hub′` also succeeds on all 3 hubs.
   - `idx 9` (`[9,9,9,4,3^6,1]`, $\tau = 4$): `Deg9SatEdge` closes with `|S9| = 3`, **`0` $P_7$ witnesses**, `a_sat = 8 < 9`. *(Nuance on `MINOR-2`: `idx 9` indeed has $\tau = 4$, not 3-hub vertex cover, yet single-hub `F1(h) + F2(h)` still holds for each of its three degree-9 hubs (`max_miss = 3 < 9`); `Deg9SatEdge` closes all three even more simply without `AdmS` DFS.)*
   - Independent PySAT CEGAR (`W = 8`, $N = 21$, arbitrary non-$C$ bridges, $G[U] \in \{I_2, K_2\}$, target $|C| \ge 43$) proved **`6/6` UNSAT** on `idx 0, 1, 9`.
6. **Rule 6 (attachment `deg_gt` / `c8` / `dense7` / `iso`):** `4/4` tamper tests (one per leaf type) rejected by `verify_attach_step`.

---

## (4) Calibration on $\Delta = 10$ (`LadU.k6k6` and `cor13_edges`)

Implemented and run in `/tmp/k4d9_0b/calib_d10.py` (`12.32 s`, 0 failures):

1. **Cell $(2, 5)$ unique $K_6 \cdot K_6$ (`K4D10M.LadU.k6k6`, 11v $e \ge 30$):**
   - Running our exact `generate_9v_base_tree` + `verify_9v_base_tree` (`use_dense7=True`, NO `QH`) at `emin9 = 24` (`11v e>=30 -> 10v e>=27 -> 9v e>=24`) yields `2,785` leaves (`107` `gen9lean` mods) and **`0` survivors** (verified OK; `genc8d7 -D10 9 24:36` = `0`). Running at `emin9 = 23` likewise yields `3,902` leaves (`123` mods) and **`0` survivors** (`genc8d7 -D10 9 23:36` = `0`), giving an independent list-free proof that $U(9) \le 22$!
   - Hence **zero** $\delta \le 3$ 11v graphs reach $e \ge 30$ (`genc8d7 -D10`: `10v e>=27: 0`, `10v e>=26: 0`). In the $\delta \ge 4$ branch without `SC-cut`, 2-connected fails `No2ConnMinDeg4`, disconnected reaches $\le 25$, `7+5` reaches $\le 27$, and `6+6` forces the **unique** $K_6 \cdot K_6$ (`genc8d7 -D10 11 30:45` = `1` graph, confirmed isomorphic to $K_6 \cdot K_6$, `degs = [10, 5^{10}]`).
   - Moreover, `generate_sc_cut_cert` directly produces a kernel-verified `SC-cut` certificate closing $K_6 \cdot K_6$ (`|A| = 5, |B| = 5`, `10 + 10` $P_4$ witnesses), immediately closing `(2, 5)` at $\Delta = 10$ without `Cell25`'s degree-10 argument!
2. **Deep $\Delta = 10$ pipeline calibration (`9v e>=21 -> 10v e>=24 -> 11v e>=27`, $D = 10$):**
   - Running the full 4-stage `gate0b.py` induction at $D = 10$ (both with and without hereditary `SC-cut`, `2.84 s` / `3.01 s`, verified OK):
     - `9v e>=21`: `7` classes (`6` viable; `genc8d7 -D10` = `7`).
     - `9v -> 10v (e>=24)`: `540` attachments $\to$ `5` classes (`5` viable; `genc8d7 -D10` = `10`, the `5` unreached all `SC-cut`).
     - `10v -> 11v (e>=27)`: `645` attachments $\to$ **exact `5` non-`SC-cut` 11v graphs** (`4` at $e=27$, `1` at $e=28$: $K_3 \vee (K_2 + 6K_1)$ with `degs = [10,10,10,4,4,3^6]`, `0` at $e \ge 29$).
   - Cross-check against `genc8d7 -D10 11 27:45` (`74` total: `69` `SC-cut`, **`5` non-`SC-cut`**): **5 / 5 exact match (`0` missed, `0` spurious)**! This also proves $U_{\text{sc}, 10}(11) = 28 < 30$ (and explains why $\Delta \le 9$ is sharp for $U_{\text{sc}}(11) \le 26$: all 5 non-`SC-cut` `11v e >= 27` graphs require a vertex of degree `10`, so they are eliminated by `.deg_gt` at $\Delta = 9$).
3. **Cell $(1, 6)$ `cor13_edges` (`K4D10M.LadE.cor13_edges`, $U(13) \le 36 < 40$):**
   - Exact reproduction of `K4D10M.Ladder.P(1..13) = [0, 2, 6, 12, 20, 30, 34, 40, 46, 52, 60, 66, 72]`, giving $U(13) = 36 < 40$ (and $U_{c, 9}(1..15) = [0, 1, 3, 6, 10, 15, 17, 19, 22, 25, 29, 32, 35, 38, 41]$ with `HamCert` + $\Delta \le 9$).

---

## Summary & Verdict

- **List-free end-to-end completeness & soundness:** Proved and verified with zero `geng`/`genc8d7`/SAT dependence (`SCCyc(9..15)` + `DeltaLe3` + NO-QH 9v `e >= 19` tree + exhaustive `d <= 3` attachments incl. `d = 0` and disconnected intermediates + hereditary `SC-cut` + `(2,5)-QH` + `Deg9SatEdge` + 6 elementary pure-math lemmas covering `12v 7+6`, `13v 8+6`, `13v 7+7`, `[3,3]`, `[3,2]`, and $\delta \ge 4$).
- **Closure & size:** **100.0% closed (`0` open)**, $U_{\text{sc}}(11) \le 26$ proved without `QH`, all 3 named `11v e=25` survivors (`idx 0, 1, 9`) matched and closed (`92,907` total leaves, `9.49 s`, `80.3 MiB` peak RSS, **`1,317` projected Lean modules** at $\le 100$ leaves/module in Mode A; or `1,627` modules in unpruned Mode B — both well below the `3,000`-module Gate 0B budget).
- **Verification:** `0` failures across all `genc8d7` oracle cross-checks (`397 / 344 / 885`), brute-force rule self-tests (`146,202` cross 2-matchings, $2^n$ `QH`/`Deg9SatEdge` scans, `1,191` 9v relabellings, `6/6` PySAT CEGAR runs on `idx 0, 1, 9`, tamper rejections), and $\Delta = 10$ calibrations.

Gate 0B: PASS (1,317 modules)


## Errata from the independent verification (VERDICT_K4D9_0AB.md, 2026-12-03; folded in natively)
- **E1 (minor, docs).** The SC-cut counts (9v: 13 killed / 384 viable; 10v: 203 killed / 141 viable) come from gate0b.py's
  *restricted* witness search (disconnected, cut-vertex and 2-core splits), not from the general lemma. The general lemma
  kills 131/397 at 9v (e ≥ 19) and 253/344 at 10v (e ≥ 22). Soundness is unaffected.
- **E2 (minor, wording, (1,6)-C 7+6).** One missing edge kills ≤ 4 (not ≤ 2) of the 6 orderings when it lies inside the middle
  triple. 4 < 6, so a Hamilton P5 remains and the conclusion stands. Fixed inline.

Status: **independently verified (VERDICT_K4D9_0AB)**: Gate 0B PASS.
