Neon gate-0A work, not a proof; native review pending

# GATE0A — Cell $(7, 0)$ Closure at $k = 4, \Delta = 9$ ($C_8$-free strong clique $|C| \le 42$)

> **Scope & epistemic status:** Pure-Python research, certificate design, and soundness/ground-truth verification for Gate 0A (`PLAN_K4D9_ERRATA.md` E1, `CRITIQUE_K4D9.md` `BLOCKING-1`). Not a formal Lean proof; native review pending. All commands run sequentially under `ulimit -v 1500000`, `timeout 600`, `nice -n 19`.

**Setting:** $|U| = 7$, $H - U$ edgeless (every $C$-edge meets $U$), $W = V(C) \setminus U$, $X_x := N^C_W(x) \subseteq N_W(x) \subseteq W$, $n_x := |X_x| \le |N_W(x)| \le \operatorname{cap}_x := 9 - \deg_{G[U]}(x)$, $|C| = C_{\text{in}} + \sum_{x \in U} n_x \ge 43$ with $C_{\text{in}} \le e(G[U])$ and deficit $g := e(G[U]) - C_{\text{in}} \ge 0$. Every closing rule below is strictly **$C_{\text{in}}$-free** (uses only exact $G$-adjacency in $U$, $\deg_G(u) \le \Delta \Rightarrow |N_W(u)| \le \operatorname{cap}_u$, strong-cliqueness of $C$, and lower bounds $|X_x| \ge m_x$) and **monotone in $n$**.

---

## (1) Classification of the 114 $g = 0$ Orbits & Brainstorming Closing Rules

### Verification of $g \ge 1$ dominance over $g = 0$
From `STRC6/k4d9/exp05/orbits141.json`, the 141 open `(F, m, g)` orbits after `w70d` + `ext7` + 3-set `cap[v]` `K4P` split as **$g = 0$: 114** (50 $F$-classes), **$g = 1$: 23** (14 $F$-classes), **$g = 2$: 4** (4 $F$-classes). Direct automorphism check (`/tmp/k4d9_0a/classify.py`) confirms **27 / 27** open $g \ge 1$ orbits coordinatewise dominate an open $g = 0$ orbit of the same $F$-class (0 failures). Hence any $C_{\text{in}}$-free, $n$-monotone rule set closing all 114 $g = 0$ orbits automatically closes all 141 orbits (and we still verify all 141 directly in §(2)).

### Classification of the 114 $g = 0$ orbits
- **By $e(G[U])$:** `14`: 1, `11`: 1, `10`: 8, `9`: 16, `8`: 20, `7`: 18, `6`: 27, `5`: 18, `4`: 5.
- **By clique number $\omega(G[U])$:** $\omega = 5$: 2 orbits (2 $F$-classes); $\omega = 4$: 33 (14 $F$); $\omega = 3$: 70 (28 $F$); $\omega = 2$ (triangle-free): 9 (6 $F$).
- **By connected components / isolated vertices:** 1 comp: 11, 2 comps: 55, 3 comps: 36, 4 comps: 12; isolated vertices: `0`: 52, `1`: 43, `2`: 8, `3`: 11.
- **By cap / degree-lower-bound pattern:**
  - Vertices at cap ($m_x = \operatorname{cap}_x$): `6`: 1, `5`: 23, `4`: 40, `3`: 35, `2`: 13, `1`: 2.
  - $\max_x m_x$: `9`: 40 (isolated vertex at cap), `8`: 34, `7`: 31, `6`: 8, `5`: 1.
  - $\min_x m_x$: `3`: 60, `2`: 49, `1`: 5 (**54 / 114** orbits have some vertex with $m_x \le 2$, where pairwise SL gives $c(v, x) = 0$).
  - Total slack $\sum_x (\operatorname{cap}_x - m_x)$ ranges from 6 (`F=314`) to 16 (`eGU=4`).
- **Seven structural families across the 50 $F$-classes:**

| Family | $G[U]$ structure | $g = 0$ orbits | $F$-classes | Representative $F$-ids & cap/m patterns | Existing $\Delta=10$ lemma that almost applies |
|---|---|---:|---:|---|---|
| **A** | Dense $\omega = 5$ (`K6-e+K1`, `K5+2K1`) | 2 | 2 | `314` (`m=[3,4,4,5,4,4,5]`), `790` (`m=[3^5,9,9]`) | `K4P` fails ($\min R = 1 < 3$); `C_in`-demand fails on `314` ($12 \le 26$); rich $P_5$ in core |
| **B** | Disconnected with $K_4$ ($\omega = 4$) | 30 | 11 | `1140` (`K4+K2+K1`, 7), `1184` (`K4+3K1`, 6), `898` (4), `934` (4), `1088` (`K4+P3`, 1) | `K4P`/`K4P′` near-misses (some $K_4$ vertex drops to $m \in \{1..4\}$ or $v$ has $m_v \le 3$); `801`/`934` supergraphs of Class 1 |
| **C** | Connected 7v with $K_4$ ($\omega = 4$) | 3 | 3 | `767` (`m=[5,2,2,6,6,8,4]`), `902`, `957` | `K4P′` near-miss (`v` has two edges to $K_4$, or $m = 2$ vertices) |
| **D** | Sparse $\ge 3$ comps with $K_3$ ($\omega = 3$) | 29 | 8 | `1229` (`K3+P3+K1`, 11), `1208` (`K3+K3+K1`, 8), `1217` (`K4-e+3K1`, 3), `1113` (3), `1240` (1) | $\Delta = 10$ Class 5 (`1229`, `1240`: `i1, i2 = 1` instead of $\ge 2$); `ext7` misses 5-path + forced $W$-$W$ |
| **E** | 2-component with $K_3$ ($\omega = 3$) | 34 | 13 | `1037` (`K2∨3K1+K2`, 9), `1206` (`K1,3+K3`, 8), `1169` (4), `958` (3), `1171` (2), `1119` (1) | `1037` is literally $\Delta=10$ Class 1 with $m_5, m_6 \in \{1, 2, 3\}$; `1206` is `K1,3`-pigeonhole near-miss |
| **F** | Connected 7v triangle-rich ($\omega = 3$) | 7 | 7 | `689`, `734`, `744`, `812`, `832`, `894`, `944` | All 7 have two vertices at $m = 2$ and rich $P_4/P_5$ in $G[U]$; `K1,3`-pigeonhole misses by 1–2 |
| **G** | Triangle-free ($\omega = 2$) | 9 | 6 | `1226` (`K1,3+P3`, 4), `1177`, `1211` (`C4+P3`), `1237`, `1238` (`C4+3K1`), `1242` (`P3+P3+K1`) | `K4P` inapplicable (no $K_4$); Class 5 misses by 1 (`1242`); `K1,3` / $P_5$ via $W$-connectors |

Near-miss counts on the 114 $g = 0$ orbits: **17** almost-`K4P`, **8** almost-Class-5 ($i_1, i_2 \ge 1$ on a $P_3$), **17** Class-1-shape ($K_2 \vee 3K_1 + K_2$ subgraph, of which 9 satisfy the direct generalized Class 1 bounds with $m_5, m_6 \ge 3$, while `F=1037` drops down to $m_5 = m_6 = 2$).

### Brainstorming $C_{\text{in}}$-free, $n$-monotone closing rules

All five candidate rule directions from the brief were analyzed; the key discovery is that **five elementary, single-leaf, explicit-witness lemmas** (combining generalized SL-pigeonhole inside bounded $N_W(v)$ with strong-clique-forced $W$-$W$ edges in the collapse regime) already close **100% of all 141 orbits without even requiring Venn-type branching**!

Let $c(x, y) := \max(0, \min(m_x, m_y) - 2)$ for $x \not\sim y$ (Sharp Lemma lower bound on $|CN(W, x, y)|$ where $CN(W, x, y) := N_W(x) \cap N_W(y)$), and $r(x, y) := \max\big(c(x, y),\, \max_{v \not\sim x, y} (c(v, x) + c(v, y) - \operatorname{cap}_v)\big)$ (triple-pigeonhole lower bound on $|CN(W, x, y)|$; erratum E3, VERDICT_K4D9_0AB: $c$ is defined only for $x \not\sim y$, so read $c = 0$ on $G[U]$-edges. This has no effect, since no TP connectors are used). A **$(U \cup W)$-path $P_L(x, y)$ of $L$ vertices avoiding $F_U \subseteq U$ with slack $s$** is a simple path from $x$ to $y$ alternating $G[U]$-edges (cost 1 vertex) and $W$-connectors $c_i \in CN(W, u_i, u'_i)$ (cost 2 vertices), visiting no vertex of $F_U$, whose sorted connector lower bounds $r_1 \le \dots \le r_k$ satisfy $r_i \ge s + i$ for all $1 \le i \le k$ (so distinct connectors in $W$ exist avoiding any $s$ given vertices of $W$).

1. **Rule `K13P` (Star-Pigeonhole inside $N_W(v)$; generalizes `K4P` & `K4P′`):**
   - *Hypotheses:* Distinct $v, u_0, x, y, z \in U$ with $u_0 \sim x, y, z$ and $v \not\sim x, y, z$ (note: edges among $\{x,y,z\}$ and between $v$ and $u_0$ are **not** used!). Set $R_t := CN(W, v, t) \subseteq N_W(v)$ ($|N_W(v)| \le \operatorname{cap}_v$). Require $c(v, t) \ge 3$ for $t \in \{x, y, z\}$ and $c(v, x) + c(v, y) + c(v, z) > \operatorname{cap}_v$.
   - *Explicit $C_8$:* Pigeonhole inside $N_W(v)$ gives a collision $c_0 \in R_y \cap R_z$ (WLOG); pick $b \in R_z \setminus \{c_0\}$ and $a \in R_x \setminus \{b, c_0\}$:
     $$v - a - x - u_0 - y - c_0 - z - b - v.$$
   - *Why it beats `K4P/K4P′`:* Works on any $K_{1,3}$ (even triangle-free graphs like `K1,3+P3`, `K1,3+K3`), and subsumes 3-set `cap[v]` `K4P` completely (see §(2)).

2. **Rule `P3W` (3-Set Inclusion-Exclusion inside $N_W(v)$; generalizes $\Delta=10$ Class 5):**
   - *Hypotheses:* Distinct $v, x, y, z \in U$ with $v \not\sim x, y, z$ (**no** $G[U]$-edges among $\{x, y, z\}$ required—noticing that `K4D10M.Class15.class5` never actually used $u_4 \sim u_5$ or $u_4 \sim u_6$!). Let $r_0 \le r_1 \le r_2$ be the sorted values of $c(v, x), c(v, y), c(v, z)$. Require $r_0 \ge 3$, $r_1 \ge 4$, $r_0 + r_1 + r_2 \ge \operatorname{cap}_v + 3$, and $r_0 + r_2 > \operatorname{cap}_v$.
   - *Explicit $C_8$:* Let $T = R_x \cap R_y \cap R_z$ and $P_{pq} = (R_p \cap R_q) \setminus T$. Inclusion-exclusion gives $|P_{xy}| + |P_{xz}| + |P_{yz}| + 2|T| \ge 3$.
     - If $|T| \ge 2$: pick distinct $c_0, d_0 \in T$ (giving $c_0 \in R_x \cap R_y$, $d_0 \in R_y \cap R_z$).
     - If $|T| = 1$: some $P_{pq} \neq \emptyset$; pick $c_0 \in T$ and $d_0 \in P_{pq}$ (distinct, sharing $q$ with $c_0 \in R_q \cap R_r$).
     - If $|T| = 0$: let $j$ achieve $r_2$ and $i, k$ the others; then $r_0 + r_2 > \operatorname{cap}_v$ and $r_1 + r_2 > \operatorname{cap}_v$ force $P_{ij} \neq \emptyset$ and $P_{jk} \neq \emptyset$ (disjoint since $T = \emptyset$), giving distinct $c_0 \in R_i \cap R_j, d_0 \in R_j \cap R_k$.
     In all cases, orienting $(i, k)$ so $|R_i| \ge 3, |R_k| \ge 4$, pick $a \in R_i \setminus \{c_0, d_0\}$ and $b \in R_k \setminus \{a, c_0, d_0\}$:
     $$v - a - i - c_0 - j - d_0 - k - b - v.$$

3. **Rule `P5_Pair` (Single-Anchor Collapse-or-$C_8$ with $P_5$; generalizes Class 1 $\beta$, `F=314`, `F=790`):**
   - *Hypotheses:* Distinct $v, x, y \in U$ with $v \not\sim x$, $v \not\sim y$, $m_v, m_x, m_y \ge 3$, and a 5-vertex $(U \cup W)$-path $P_5(x, y)$ avoiding $v$ with slack $s \ge 3$.
   - *Explicit $C_8$ (2 cases):* Let $R_x = CN(W, v, x)$, $R_y = CN(W, v, y)$. By SL, both are nonempty ($\ge 1$).
     - **Case $\alpha$:** $\exists a \in R_x, b \in R_y$ with $a \neq b$. Pick connectors of $P_5(x, y)$ avoiding $\{a, b\}$ ($s \ge 2$):
       $$v - a - x - P_5(x, y) - y - b - v.$$
     - **Case $\beta$:** Otherwise $R_x = R_y = \{z\}$ is a single vertex. Pick $w \in X_v \setminus \{z\}$ ($m_v \ge 2$), $a \in X_x \setminus \{z\}$ ($m_x \ge 2$), $b \in X_y \setminus \{z, a\}$ ($m_y \ge 3$). Then $w \not\sim x, y$ (so $w \neq a, b$) and $a, b \not\sim v$. Strong-cliqueness of $(vw, xa)$ and $(vw, yb)$ forces the $W$-$W$ edges $w \sim a$ and $w \sim b$. Pick connectors of $P_5(x, y)$ avoiding $\{w, a, b\}$ ($s \ge 3$):
       $$w - a - x - P_5(x, y) - y - b - w.$$

4. **Rule `P5P4_Pair` (Low-Degree $m \ge 2$ Collapse-or-$C_8$ with $P_5$ + $P_4$; eliminates SL need on $v$):**
   - *Hypotheses:* Distinct $v, x, y \in U$ with $v \not\sim x$, $v \not\sim y$, $m_v \ge 2$, $\min(m_x, m_y) \ge 2$, $\max(m_x, m_y) \ge 3$, a 5-vertex $(U \cup W)$-path $P_5(x, y)$ avoiding $v$ with slack $\ge 3$, **and** a 4-vertex $(U \cup W)$-path $P_4(x, y)$ avoiding $v$ with slack $\ge 3$.
   - *Explicit $C_8$ (3 cases):* Let $R_x = CN(W, v, x)$, $R_y = CN(W, v, y)$ (may be empty!).
     - **Case $\alpha$:** $\exists a \in R_x, b \in R_y$ with $a \neq b \implies v - a - x - P_5(x, y) - y - b - v$.
     - **Case $\beta$:** $\exists z$ with $R_x \cup R_y \subseteq \{z\}$ (covers both empty and shared singleton). Ordering $x, y$ with $m_y \ge 3$, pick $w \in X_v \setminus \{z\}$, $a \in X_x \setminus \{z\}$, $b \in X_y \setminus \{z, a\}$; SC forces $w \sim a$ and $w \sim b \implies w - a - x - P_5(x, y) - y - b - w$.
     - **Case $\gamma$:** Neither $\alpha$ nor $\beta$ holds, which forces one of $R_x, R_y$ to be empty and the other to have size $\ge 2$. WLOG $R_x = \emptyset$, $|R_y| \ge 2$. Pick $b \in R_y$, $w \in X_v \setminus \{b\}$ ($m_v \ge 2$), $a \in X_x$ ($m_x \ge 1$). Since $R_x = \emptyset$, $b, w \not\sim x$ (so $a \neq b, w$) and $a \not\sim v$; SC on $(vw, xa)$ forces $w \sim a$. Pick connectors of $P_4(y, x)$ avoiding $\{b, w, a\}$ (slack $\ge 3$):
       $$v - b - y - P_4(y, x) - x - a - w - v.$$

5. **Rule `P4_Edge` (Disjoint-Edge Collapse-or-$C_8$ with $P_4$):**
   - *Hypotheses:* Four distinct vertices $v_1, v_2, a_1, a_2 \in U$ with $v_1 \sim v_2$, $a_1 \sim a_2$, $v_1 \not\sim a_1$, $v_2 \not\sim a_2$, $\min(m_{v_1}, m_{v_2}, m_{a_1}, m_{a_2}) \ge 3$, $\max(m_{v_1}, m_{v_2}, m_{a_1}, m_{a_2}) \ge 4$, and a 4-vertex $(U \cup W)$-path $P_4(a_1, a_2)$ avoiding $\{v_1, v_2\}$ with slack $\ge 2$.
   - *Explicit $C_8$ (2 cases):* Let $R_1 = CN(W, v_1, a_1)$, $R_2 = CN(W, v_2, a_2)$ (both nonempty by SL).
     - **Case $\alpha$:** $\exists p \in R_1, q \in R_2$ with $p \neq q$. Pick connectors of $P_4(a_1, a_2)$ avoiding $\{p, q\}$ (slack $\ge 2$):
       $$v_1 - p - a_1 - P_4(a_1, a_2) - a_2 - q - v_2 - v_1.$$
     - **Case $\beta$:** Otherwise $R_1 = R_2 = \{z\}$. By symmetry between $(v_1, v_2) \leftrightarrow (a_1, a_2)$ and $(v_1, a_1) \leftrightarrow (v_2, a_2)$, WLOG $m_{a_2} \ge 4$. Pick $w_1 \in X_{v_1} \setminus \{z\}$ ($\ge 2$), $w_2 \in X_{v_2} \setminus \{z, w_1\}$ ($\ge 1$), $p_1 \in X_{a_1} \setminus \{z, w_2\}$ ($\ge 1$; $p_1 \neq w_1$ automatic since $w_1 \not\sim a_1$), $p_2 \in X_{a_2} \setminus \{z, w_1, p_1\}$ ($\ge 1$; $p_2 \neq w_2$ automatic since $w_2 \not\sim a_2$). SC forces $w_1 \sim p_1$ and $w_2 \sim p_2$:
       $$v_1 - w_1 - p_1 - a_1 - a_2 - p_2 - w_2 - v_2 - v_1.$$

*Note on Venn-type branching certificates & outside-degree-profile splits:* We also designed a Venn-type count/branching fallback (typing $w \in W$ by $N_U(w) \in 2^U$, branching on $|CN(W, u, v)|$ and forced $W$-$W$ degree bounds $|N_U(w)| + |\bigcup_{x \notin N_U(w) \cup N_U[s]} (X_x \setminus N_W(s))| \le \Delta$). Because the five single-leaf rules above already achieve **141/141** closure with **0 branching** (1 explicit witness leaf per orbit), no Venn-type branching tree is needed—keeping Lean formalization minimal (~200 lines of Mathlib soundness lemmas + 114 concrete witness records checked by `decide +kernel`).

---

## (2) Implementation (`/tmp/k4d9_0a/gate0a.py`) & Full 141-Orbit Sweep Results

Implemented the five $C_{\text{in}}$-free, $n$-monotone rules (`K13P`, `P3W`, `P5_Pair`, `P5P4_Pair`, `P4_Edge`) together with a zero-search Lean-mirror certificate verifier (`verify_cert`) in `/tmp/k4d9_0a/gate0a.py`, writing full structured output to `/tmp/k4d9_0a/results.json`.

### Summary of sweep on `orbits141.json` ($\Delta = 9$, need $= 43 - e(G[U]) + g$)

| Slice | Orbits | Closed | Open | Verified (`verify_cert`) | Total leaves | Rule breakdown |
|---|---:|---:|---:|---:|---:|---|
| $g = 0$ (downward-closure base) | 114 | **114** | **0** | 114 / 114 | **114** | `P5_Pair`: 79, `K13P`: 15, `P5P4_Pair`: 11, `P3W`: 8, `P4_Edge`: 1 |
| $g = 1$ (direct check) | 23 | **23** | **0** | 23 / 23 | **23** | `P5_Pair`: 18, `P3W`: 3, `K13P`: 2 |
| $g = 2$ (direct check) | 4 | **4** | **0** | 4 / 4 | **4** | `P5_Pair`: 3, `P3W`: 1 |
| **Total (all 141 orbits)** | **141** | **141** | **0** | **141 / 141** | **141** | **`P5_Pair`: 100, `K13P`: 17, `P3W`: 12, `P5P4_Pair`: 11, `P4_Edge`: 1** |

Additional structural & bonus checks:
- **Zero branching, 1 leaf per orbit:** `114` leaves cover all $g = 0$ orbits (and therefore all $g \ge 0$ by monotonicity + $C_{\text{in}}$-freeness), vs. the Gate 0A budget of $\le 200\text{k}$ leaves (a **>1,750×** margin).
- **Minimal connector structure (Lean simplicity):**
  - All **11 / 11** `P5P4_Pair` witnesses use **0 connectors** in both $P_5$ and $P_4$ (pure $G[U]$-paths).
  - The sole **1 / 1** `P4_Edge` witness (`#44`, `F=1088`) uses **0 connectors** in $P_4$ (pure $G[U]$-path `1-4-5-2`).
  - Across the **100** `P5_Pair` witnesses: 35 use 0 connectors, 46 use 1 connector, and 19 use 2 connectors.
  - **Every single connector (84 / 84)** across all 141 certificates uses a direct Sharp-Lemma (`SL`) bound—**0 triple-pigeonhole (`TP`) connectors** are needed! Moreover, **112 / 141** orbits (`P5_Pair`, `P5P4_Pair`, `P4_Edge`) do not even use $\operatorname{cap}_v$ ($\Delta$-free).
- **Bonus (`K4PCap` subsumption, `inspect_witnesses.py`):** Running the exact same 5 rules on all **234** `ext7`-open `(7, 0)` orbits ($g \in \{0, 1, 2\}$, **omitting** `k4p_ok` completely) closes **234 / 234** (`K13P`: 110, `P5_Pair`: 100, `P3W`: 12, `P5P4_Pair`: 11, `P4_Edge`: 1), so `K13P` also eliminates the need for a separate `K4D9M.K4PCap` module (`E4 / MAJOR-1`) in `(7, 0)`.
- **Tamper check:** Mutating `m` or `cap` in valid certificates was rejected in **170 / 170** tests by `verify_cert`.

### Per-orbit closure table (all 141 orbits; full JSON in `/tmp/k4d9_0a/results.json`)

| # | $g$ | `F_id` | $e_U$ | `m` | Status | Rule | Leaves | Explicit witness (`[c:b]` = SL connector, bound $b$) |
|---:|---:|---:|---:|---|---|---|---:|---|
| 0 | 0 | 314 | 14 | `[3, 4, 4, 5, 4, 4, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (1,2), P5=1-3-4-5-2` |
| 1 | 0 | 689 | 11 | `[2, 2, 6, 5, 5, 6, 6]` | **CLOSED** | `P5P4_Pair` | 1 | `v=1, (2,3), P5=2-0-5-4-3, P4=2-0-5-3` |
| 2 | 0 | 734 | 10 | `[7, 7, 7, 2, 2, 5, 3]` | **CLOSED** | `P5P4_Pair` | 1 | `v=0, (3,1), P5=3-4-6-5-1, P4=3-4-6-1` |
| 3 | 0 | 744 | 10 | `[2, 7, 2, 7, 7, 4, 4]` | **CLOSED** | `P5P4_Pair` | 1 | `v=0, (1,3), P5=1-5-4-6-3, P4=1-5-6-3` |
| 4 | 0 | 767 | 10 | `[5, 2, 2, 6, 6, 8, 4]` | **CLOSED** | `P5P4_Pair` | 1 | `v=1, (3,5), P5=3-4-6-0-5, P4=3-4-0-5` |
| 5 | 0 | 790 | 10 | `[3, 3, 3, 3, 3, 9, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (0,1), P5=0-2-3-4-1` |
| 6 | 0 | 801 | 10 | `[5, 5, 5, 6, 6, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (0,1), P5=0-3-2-4-1` |
| 7 | 0 | 812 | 10 | `[5, 2, 2, 7, 7, 5, 5]` | **CLOSED** | `P5P4_Pair` | 1 | `v=1, (3,4), P5=3-5-0-6-4, P4=3-5-6-4` |
| 8 | 0 | 814 | 10 | `[2, 3, 6, 5, 5, 6, 6]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (2,3), P5=2-0-5-4-3` |
| 9 | 0 | 832 | 10 | `[6, 6, 2, 5, 5, 7, 2]` | **CLOSED** | `P5P4_Pair` | 1 | `v=2, (0,1), P5=0-3-5-4-1, P4=0-3-4-1` |
| 10 | 0 | 894 | 9 | `[7, 7, 7, 2, 2, 5, 4]` | **CLOSED** | `P5P4_Pair` | 1 | `v=0, (3,1), P5=3-6-2-5-1, P4=3-6-5-1` |
| 11 | 0 | 898 | 9 | `[1, 9, 6, 6, 4, 6, 2]` | **CLOSED** | `K13P` | 1 | `v=1, u0=4, L=[2, 3, 5], R=[4, 4, 4] (sum>9)` |
| 12 | 0 | 898 | 9 | `[2, 8, 6, 6, 4, 6, 2]` | **CLOSED** | `K13P` | 1 | `v=1, u0=4, L=[2, 3, 5], R=[4, 4, 4] (sum>9)` |
| 13 | 0 | 898 | 9 | `[2, 9, 5, 6, 4, 6, 2]` | **CLOSED** | `K13P` | 1 | `v=1, u0=4, L=[2, 3, 5], R=[3, 4, 4] (sum>9)` |
| 14 | 0 | 898 | 9 | `[2, 9, 6, 6, 3, 6, 2]` | **CLOSED** | `K13P` | 1 | `v=1, u0=4, L=[2, 3, 5], R=[4, 4, 4] (sum>9)` |
| 15 | 0 | 902 | 9 | `[8, 2, 6, 6, 4, 6, 2]` | **CLOSED** | `K13P` | 1 | `v=0, u0=4, L=[2, 3, 5], R=[4, 4, 4] (sum>8)` |
| 16 | 0 | 924 | 9 | `[7, 6, 3, 6, 2, 5, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=2, (0,1), P5=0-5-3-4-1` |
| 17 | 0 | 934 | 9 | `[5, 7, 6, 3, 3, 5, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-2-5-6-1` |
| 18 | 0 | 934 | 9 | `[6, 6, 6, 3, 3, 5, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-2-5-6-1` |
| 19 | 0 | 934 | 9 | `[6, 7, 6, 2, 3, 5, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=4, (0,1), P5=0-2-5-6-1` |
| 20 | 0 | 934 | 9 | `[6, 7, 6, 3, 3, 4, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-2-5-6-1` |
| 21 | 0 | 944 | 9 | `[6, 7, 7, 2, 5, 5, 2]` | **CLOSED** | `P5P4_Pair` | 1 | `v=1, (6,2), P5=6-0-4-5-2, P4=6-0-4-2` |
| 22 | 0 | 957 | 9 | `[6, 2, 6, 2, 8, 6, 4]` | **CLOSED** | `K13P` | 1 | `v=4, u0=6, L=[0, 2, 5], R=[4, 4, 4] (sum>8)` |
| 23 | 0 | 958 | 9 | `[5, 3, 6, 6, 6, 3, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,2), P5=0-3-6-4-2` |
| 24 | 0 | 958 | 9 | `[6, 2, 6, 6, 6, 3, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (0,2), P5=0-3-6-4-2` |
| 25 | 0 | 958 | 9 | `[6, 3, 6, 6, 6, 3, 4]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,2), P5=0-3-6-4-2` |
| 26 | 0 | 1013 | 8 | `[7, 7, 7, 2, 3, 5, 4]` | **CLOSED** | `P5_Pair` | 1 | `v=4, (0,1), P5=0-5-2-6-1` |
| 27 | 0 | 1014 | 8 | `[2, 9, 6, 6, 2, 6, 4]` | **CLOSED** | `K13P` | 1 | `v=1, u0=6, L=[2, 3, 5], R=[4, 4, 4] (sum>9)` |
| 28 | 0 | 1014 | 8 | `[8, 9, 2, 2, 8, 2, 4]` | **CLOSED** | `P5P4_Pair` | 1 | `v=0, (2,4), P5=2-3-5-6-4, P4=2-3-6-4` |
| 29 | 0 | 1025 | 8 | `[6, 7, 6, 5, 5, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (0,1), P5=0-2-3-4-1` |
| 30 | 0 | 1028 | 8 | `[2, 7, 6, 3, 7, 5, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (1,2), P5=1-5-4-6-2` |
| 31 | 0 | 1037 | 8 | `[3, 5, 7, 7, 7, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (2,3), P5=2-0-4-1-3` |
| 32 | 0 | 1037 | 8 | `[4, 4, 7, 7, 7, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (2,3), P5=2-0-4-1-3` |
| 33 | 0 | 1037 | 8 | `[4, 5, 6, 7, 7, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (2,3), P5=2-0-4-1-3` |
| 34 | 0 | 1037 | 8 | `[4, 5, 7, 7, 7, 2, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=6, (2,3), P5=2-0-4-1-3` |
| 35 | 0 | 1037 | 8 | `[5, 5, 5, 7, 7, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (2,3), P5=2-0-4-1-3` |
| 36 | 0 | 1037 | 8 | `[5, 5, 6, 6, 7, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (2,3), P5=2-0-4-1-3` |
| 37 | 0 | 1037 | 8 | `[5, 5, 6, 7, 7, 2, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=6, (2,3), P5=2-0-4-1-3` |
| 38 | 0 | 1037 | 8 | `[5, 5, 7, 7, 7, 1, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=6, (2,3), P5=2-0-4-1-3` |
| 39 | 0 | 1037 | 8 | `[5, 5, 7, 7, 7, 2, 2]` | **CLOSED** | `P5P4_Pair` | 1 | `v=5, (2,3), P5=2-0-4-1-3, P4=2-0-1-3` |
| 40 | 0 | 1038 | 8 | `[6, 3, 6, 6, 6, 3, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,2), P5=0-3-6-4-2` |
| 41 | 0 | 1042 | 8 | `[2, 3, 8, 6, 4, 6, 6]` | **CLOSED** | `K13P` | 1 | `v=2, u0=4, L=[3, 5, 6], R=[4, 4, 4] (sum>8)` |
| 42 | 0 | 1042 | 8 | `[2, 9, 2, 6, 4, 6, 6]` | **CLOSED** | `K13P` | 1 | `v=1, u0=4, L=[3, 5, 6], R=[4, 4, 4] (sum>9)` |
| 43 | 0 | 1045 | 8 | `[5, 8, 4, 3, 3, 6, 6]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (1,2), P5=1-0-5-6-2` |
| 44 | 0 | 1088 | 8 | `[8, 3, 3, 7, 3, 3, 8]` | **CLOSED** | `P4_Edge` | 1 | `e1=(0,3), e2=(1,2), P4=1-4-5-2` |
| 45 | 0 | 1106 | 8 | `[3, 7, 7, 3, 6, 6, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (1,4), P5=1-[c:5]-2-5-4` |
| 46 | 0 | 1113 | 7 | `[6, 7, 7, 3, 3, 5, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-5-2-6-1` |
| 47 | 0 | 1113 | 7 | `[7, 7, 7, 2, 3, 5, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=4, (0,1), P5=0-5-2-6-1` |
| 48 | 0 | 1113 | 7 | `[7, 7, 7, 3, 3, 4, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-5-2-6-1` |
| 49 | 0 | 1116 | 7 | `[3, 2, 6, 6, 9, 6, 4]` | **CLOSED** | `K13P` | 1 | `v=4, u0=6, L=[2, 3, 5], R=[4, 4, 4] (sum>9)` |
| 50 | 0 | 1119 | 7 | `[9, 5, 2, 2, 2, 8, 8]` | **CLOSED** | `P5P4_Pair` | 1 | `v=0, (2,5), P5=2-4-3-1-5, P4=2-3-1-5` |
| 51 | 0 | 1140 | 7 | `[2, 4, 6, 3, 6, 6, 9]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2, 4, 5], R=[4, 4, 4] (sum>9)` |
| 52 | 0 | 1140 | 7 | `[3, 3, 6, 3, 6, 6, 9]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2, 4, 5], R=[4, 4, 4] (sum>9)` |
| 53 | 0 | 1140 | 7 | `[3, 4, 5, 3, 6, 6, 9]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2, 4, 5], R=[3, 4, 4] (sum>9)` |
| 54 | 0 | 1140 | 7 | `[3, 4, 6, 3, 6, 6, 8]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2, 4, 5], R=[4, 4, 4] (sum>9)` |
| 55 | 0 | 1140 | 7 | `[7, 3, 3, 8, 3, 3, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,3), P5=0-[c:5]-6-[c:6]-3` |
| 56 | 0 | 1140 | 7 | `[8, 2, 3, 8, 3, 3, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=2, (0,3), P5=0-[c:6]-6-[c:6]-3` |
| 57 | 0 | 1140 | 7 | `[8, 3, 3, 8, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,3), P5=0-[c:6]-6-[c:6]-3` |
| 58 | 0 | 1169 | 7 | `[5, 7, 7, 3, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-6-[c:5]-2-1` |
| 59 | 0 | 1169 | 7 | `[6, 6, 7, 3, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-6-[c:5]-2-1` |
| 60 | 0 | 1169 | 7 | `[6, 7, 7, 2, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=4, (0,1), P5=0-6-[c:5]-2-1` |
| 61 | 0 | 1169 | 7 | `[6, 7, 7, 3, 3, 3, 7]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-6-[c:5]-2-1` |
| 62 | 0 | 1171 | 7 | `[2, 3, 3, 7, 7, 7, 7]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (3,6), P5=3-4-[c:5]-5-6` |
| 63 | 0 | 1171 | 7 | `[3, 3, 3, 6, 7, 7, 7]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,6), P5=3-4-[c:5]-5-6` |
| 64 | 0 | 1177 | 6 | `[8, 2, 5, 3, 3, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,5), P5=0-2-6-[c:6]-5` |
| 65 | 0 | 1184 | 6 | `[1, 3, 3, 9, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (3,4), P5=3-[c:7]-5-[c:7]-4` |
| 66 | 0 | 1184 | 6 | `[2, 2, 3, 9, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=2, (3,4), P5=3-[c:7]-5-[c:7]-4` |
| 67 | 0 | 1184 | 6 | `[2, 3, 3, 8, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (3,4), P5=3-[c:6]-5-[c:7]-4` |
| 68 | 0 | 1184 | 6 | `[3, 3, 3, 7, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,4), P5=3-[c:5]-5-[c:7]-4` |
| 69 | 0 | 1184 | 6 | `[3, 3, 3, 8, 8, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,4), P5=3-[c:6]-5-[c:6]-4` |
| 70 | 0 | 1184 | 6 | `[4, 6, 6, 3, 3, 9, 6]` | **CLOSED** | `K13P` | 1 | `v=5, u0=0, L=[1, 2, 6], R=[4, 4, 4] (sum>9)` |
| 71 | 0 | 1193 | 6 | `[3, 3, 3, 3, 8, 8, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (4,5), P5=4-[c:6]-6-[c:6]-5` |
| 72 | 0 | 1203 | 6 | `[7, 7, 6, 3, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-2-6-[c:5]-1` |
| 73 | 0 | 1206 | 6 | `[4, 3, 3, 3, 8, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (4,5), P5=4-0-6-[c:6]-5` |
| 74 | 0 | 1206 | 6 | `[5, 2, 3, 3, 8, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=2, (4,5), P5=4-0-6-[c:6]-5` |
| 75 | 0 | 1206 | 6 | `[5, 3, 3, 3, 7, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (4,5), P5=4-0-6-[c:6]-5` |
| 76 | 0 | 1206 | 6 | `[6, 1, 3, 3, 8, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=2, (4,5), P5=4-0-6-[c:6]-5` |
| 77 | 0 | 1206 | 6 | `[6, 2, 2, 3, 8, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (4,5), P5=4-0-6-[c:6]-5` |
| 78 | 0 | 1206 | 6 | `[6, 2, 3, 3, 7, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=2, (4,5), P5=4-0-6-[c:6]-5` |
| 79 | 0 | 1206 | 6 | `[6, 3, 3, 3, 6, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (4,5), P5=4-0-6-[c:6]-5` |
| 80 | 0 | 1206 | 6 | `[6, 3, 3, 3, 7, 7, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (4,5), P5=4-0-6-[c:5]-5` |
| 81 | 0 | 1208 | 6 | `[1, 7, 7, 7, 3, 3, 9]` | **CLOSED** | `P3W` | 1 | `v=6, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |
| 82 | 0 | 1208 | 6 | `[2, 6, 7, 7, 3, 3, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=4, (1,6), P5=1-2-3-[c:5]-6` |
| 83 | 0 | 1208 | 6 | `[2, 7, 7, 7, 2, 3, 9]` | **CLOSED** | `P3W` | 1 | `v=6, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |
| 84 | 0 | 1208 | 6 | `[2, 7, 7, 7, 3, 3, 8]` | **CLOSED** | `P3W` | 1 | `v=6, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |
| 85 | 0 | 1208 | 6 | `[3, 5, 7, 7, 3, 3, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (1,6), P5=1-2-3-[c:5]-6` |
| 86 | 0 | 1208 | 6 | `[3, 6, 6, 7, 3, 3, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (1,6), P5=1-2-3-[c:5]-6` |
| 87 | 0 | 1208 | 6 | `[3, 6, 7, 7, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (1,6), P5=1-2-3-[c:5]-6` |
| 88 | 0 | 1208 | 6 | `[3, 7, 7, 7, 3, 3, 7]` | **CLOSED** | `P3W` | 1 | `v=6, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |
| 89 | 0 | 1210 | 6 | `[3, 3, 3, 6, 8, 7, 7]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,5), P5=3-[c:4]-4-6-5` |
| 90 | 0 | 1211 | 6 | `[7, 7, 7, 3, 3, 3, 7]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-2-[c:5]-6-1` |
| 91 | 0 | 1217 | 5 | `[2, 3, 3, 9, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (3,4), P5=3-[c:7]-5-[c:7]-4` |
| 92 | 0 | 1217 | 5 | `[3, 2, 3, 9, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,4), P5=3-[c:7]-5-[c:7]-4` |
| 93 | 0 | 1217 | 5 | `[3, 3, 3, 8, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,4), P5=3-[c:6]-5-[c:7]-4` |
| 94 | 0 | 1226 | 5 | `[7, 8, 6, 3, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-2-6-[c:6]-1` |
| 95 | 0 | 1226 | 5 | `[8, 8, 5, 3, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-2-6-[c:6]-1` |
| 96 | 0 | 1226 | 5 | `[8, 8, 6, 2, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=4, (0,1), P5=0-2-6-[c:6]-1` |
| 97 | 0 | 1226 | 5 | `[8, 8, 6, 3, 3, 2, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-2-6-[c:6]-1` |
| 98 | 0 | 1229 | 5 | `[6, 3, 3, 3, 7, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,5), P5=0-[c:4]-6-4-5` |
| 99 | 0 | 1229 | 5 | `[7, 3, 3, 3, 6, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,5), P5=0-[c:5]-6-4-5` |
| 100 | 0 | 1229 | 5 | `[8, 3, 3, 3, 5, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,5), P5=0-[c:6]-6-4-5` |
| 101 | 0 | 1229 | 5 | `[8, 7, 7, 7, 3, 3, 3]` | **CLOSED** | `P3W` | 1 | `v=0, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |
| 102 | 0 | 1229 | 5 | `[9, 2, 3, 3, 5, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=2, (0,5), P5=0-[c:6]-6-4-5` |
| 103 | 0 | 1229 | 5 | `[9, 3, 3, 3, 4, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,5), P5=0-[c:6]-6-4-5` |
| 104 | 0 | 1229 | 5 | `[9, 3, 3, 3, 5, 7, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,5), P5=0-[c:6]-6-4-5` |
| 105 | 0 | 1229 | 5 | `[9, 3, 3, 3, 6, 7, 7]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,5), P5=0-[c:5]-6-4-5` |
| 106 | 0 | 1229 | 5 | `[9, 6, 7, 7, 3, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=4, (0,1), P5=0-[c:5]-2-3-1` |
| 107 | 0 | 1229 | 5 | `[9, 7, 7, 7, 2, 3, 3]` | **CLOSED** | `P3W` | 1 | `v=0, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |
| 108 | 0 | 1229 | 5 | `[9, 7, 7, 7, 3, 2, 3]` | **CLOSED** | `P3W` | 1 | `v=0, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |
| 109 | 0 | 1235 | 4 | `[9, 9, 9, 3, 3, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-[c:7]-2-[c:7]-1` |
| 110 | 0 | 1237 | 4 | `[8, 8, 6, 8, 3, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=4, (0,1), P5=0-2-3-[c:6]-1` |
| 111 | 0 | 1238 | 4 | `[3, 3, 3, 9, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,4), P5=3-[c:7]-5-[c:7]-4` |
| 112 | 0 | 1240 | 4 | `[7, 7, 7, 3, 3, 3, 9]` | **CLOSED** | `P3W` | 1 | `v=6, T=[0, 1, 2], R=[5, 5, 5] (cap=9)` |
| 113 | 0 | 1242 | 4 | `[3, 3, 3, 5, 8, 8, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (4,6), P5=4-3-5-[c:6]-6` |
| 114 | 1 | 898 | 9 | `[2, 9, 6, 6, 4, 6, 2]` | **CLOSED** | `K13P` | 1 | `v=1, u0=4, L=[2, 3, 5], R=[4, 4, 4] (sum>9)` |
| 115 | 1 | 934 | 9 | `[6, 7, 6, 3, 3, 5, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-2-5-6-1` |
| 116 | 1 | 958 | 9 | `[6, 3, 6, 6, 6, 3, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,2), P5=0-3-6-4-2` |
| 117 | 1 | 1037 | 8 | `[4, 5, 7, 7, 7, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (2,3), P5=2-0-4-1-3` |
| 118 | 1 | 1037 | 8 | `[5, 5, 6, 7, 7, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (2,3), P5=2-0-4-1-3` |
| 119 | 1 | 1037 | 8 | `[5, 5, 7, 7, 7, 2, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=6, (2,3), P5=2-0-4-1-3` |
| 120 | 1 | 1113 | 7 | `[7, 7, 7, 3, 3, 5, 5]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-5-2-6-1` |
| 121 | 1 | 1140 | 7 | `[3, 4, 6, 3, 6, 6, 9]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2, 4, 5], R=[4, 4, 4] (sum>9)` |
| 122 | 1 | 1140 | 7 | `[8, 3, 3, 8, 3, 3, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,3), P5=0-[c:6]-6-[c:6]-3` |
| 123 | 1 | 1169 | 7 | `[6, 7, 7, 3, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-6-[c:5]-2-1` |
| 124 | 1 | 1171 | 7 | `[3, 3, 3, 7, 7, 7, 7]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,6), P5=3-4-[c:5]-5-6` |
| 125 | 1 | 1184 | 6 | `[2, 3, 3, 9, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (3,4), P5=3-[c:7]-5-[c:7]-4` |
| 126 | 1 | 1184 | 6 | `[3, 3, 3, 8, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,4), P5=3-[c:6]-5-[c:7]-4` |
| 127 | 1 | 1206 | 6 | `[5, 3, 3, 3, 8, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (4,5), P5=4-0-6-[c:6]-5` |
| 128 | 1 | 1206 | 6 | `[6, 2, 3, 3, 8, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=2, (4,5), P5=4-0-6-[c:6]-5` |
| 129 | 1 | 1206 | 6 | `[6, 3, 3, 3, 7, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (4,5), P5=4-0-6-[c:6]-5` |
| 130 | 1 | 1208 | 6 | `[2, 7, 7, 7, 3, 3, 9]` | **CLOSED** | `P3W` | 1 | `v=6, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |
| 131 | 1 | 1208 | 6 | `[3, 6, 7, 7, 3, 3, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (1,6), P5=1-2-3-[c:5]-6` |
| 132 | 1 | 1208 | 6 | `[3, 7, 7, 7, 3, 3, 8]` | **CLOSED** | `P3W` | 1 | `v=6, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |
| 133 | 1 | 1217 | 5 | `[3, 3, 3, 9, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,4), P5=3-[c:7]-5-[c:7]-4` |
| 134 | 1 | 1226 | 5 | `[8, 8, 6, 3, 3, 3, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=3, (0,1), P5=0-2-6-[c:6]-1` |
| 135 | 1 | 1229 | 5 | `[9, 3, 3, 3, 5, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (0,5), P5=0-[c:6]-6-4-5` |
| 136 | 1 | 1229 | 5 | `[9, 7, 7, 7, 3, 3, 3]` | **CLOSED** | `P3W` | 1 | `v=0, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |
| 137 | 2 | 1037 | 8 | `[5, 5, 7, 7, 7, 3, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (2,3), P5=2-0-4-1-3` |
| 138 | 2 | 1184 | 6 | `[3, 3, 3, 9, 9, 9, 3]` | **CLOSED** | `P5_Pair` | 1 | `v=0, (3,4), P5=3-[c:7]-5-[c:7]-4` |
| 139 | 2 | 1206 | 6 | `[6, 3, 3, 3, 8, 8, 8]` | **CLOSED** | `P5_Pair` | 1 | `v=1, (4,5), P5=4-0-6-[c:6]-5` |
| 140 | 2 | 1208 | 6 | `[3, 7, 7, 7, 3, 3, 9]` | **CLOSED** | `P3W` | 1 | `v=6, T=[1, 2, 3], R=[5, 5, 5] (cap=9)` |

---

## (3) Soundness Self-Tests (`/tmp/k4d9_0a/selftest_0a.py`, `/tmp/k4d9_0a/selftest_results.json`)

Every rule was tested in both directions—positive pattern-to-$C_8$ confirmation and negative ground-truth non-refutation on real $C_8$-free graphs—in pure Python with exact brute-force $C_8$ detection (`find_c8`, explicitly verifying all 8 distinct vertices and 8 edges of every returned cycle).

### Part A — Pattern-to-$C_8$ brute-force self-tests (0 failures required)
For every one of the 141 $\Delta = 9$ certificates, all 13 $\Delta = 10$ certificates, and bare-minimum abstract templates (keeping **only** the exact $G[U]$-edges required by the rule and setting $C_{\text{in}} = 0$): we sampled random subsets $X_u \subseteq N_W(u) \subseteq W$ satisfying $|X_u| = m_u$ and $|N_W(u)| \le \operatorname{cap}_u$ (including non-zero slack $X_u \subsetneq N_W(u)$), added **only** the minimal $W$-$W$ edges forced by strong-cliqueness of $C$, and ran adversarial subcase-forcing regimes (singleton collapse $R_x = R_y = \{z\}$; double empty $R_x = R_y = \emptyset$; asymmetric empty+large $R_x = \emptyset, |R_y| \ge 2$ with both $X_v \subseteq R_y$ and $X_v \not\subseteq R_y$; `P3W` triple-intersection sizes $|T| \in \{0, 1, \ge 2\}$; `P4_Edge` all four positions of the $m = 4$ vertex and maximal $X$-overlap; 0-, 1-, and 2-connector paths).

| Rule | Minimal concrete graphs tested | Confirmed real $C_8$ (brute force) | Failures |
|---|---:|---:|---:|
| `K13P` | 1,086 | 1,086 | **0** |
| `P3W` | 1,436 | 1,436 | **0** |
| `P5_Pair` | 3,302 | 3,302 | **0** |
| `P5P4_Pair` | 1,772 | 1,772 | **0** |
| `P4_Edge` | 1,032 | 1,032 | **0** |
| **Total (Part A)** | **8,628** | **8,628** | **0** |

### Part B — Randomized ground-truth test on real $C_8$-free graphs ($\Delta \le 9$)
We generated **6,001** real concrete graphs $G$ on $U \cup W$ ($|U| = 7$, $|W| \in [4, 21]$) with a strong clique $C \subseteq E(G)$ such that every $C$-edge meets $U$ (mixing $C_{\text{in}} = 0$, random valid $C_{\text{in}}$, and maximal valid $C_{\text{in}}$), independently asserting by brute force for every single graph that $\Delta(G) \le 9$, $G$ is $C_8$-free, $C$ is a strong clique of $G$, and every $C$-edge meets $U$. All 5 Gate 0A rules were tested individually against the realized $(G[U], n, \operatorname{cap})$:

| Ground-truth family | Real graphs tested | False refutations | Notes |
|---|---:|---:|---|
| `random_GU` (random $G[U]$, $p \in [0.15, 0.75]$, greedy SC saturation) | 2,000 | **0** | Random $|W| \in [4, 16]$, random $C_{\text{in}}$ |
| `targeted_50F` (all 50 $F$-classes of `orbits141.json`, 60 each) | 3,000 | **0** | Biased toward orbit $m$; half with $C_{\text{in}} = 0$ |
| `structured_extremal` (exact hairy $K_7$ at $|C| = 42$ + 500 $K_{3,9}$-seeded) | 501 | **0** | Reaches $|C| = 42$ and $\sum n_u = 31$ |
| `shared_hub_50F` (1–2 universal $W$-hubs + 50-$F$ saturation) | 500 | **0** | Targets near-boundary high-$n$ regimes |
| **Total (Part B)** | **6,001** | **0** | **526 / 6,001** closed at $n + e_i$ (sharpness) |

Additionally, `/tmp/k4d9_0a/sharpness_check.py` verified an explicit knife-edge real $C_8$-free $\Delta \le 9$ construction on `F=314` (`(K_6-e)+K_1` + universal hub + pendants, $n = [1, 4, 4, 5, 4, 4, 1]$, $|C| = 37$, 0 refutations at $n$, immediately closed by `P5P4_Pair` at $n + e_0$). Total runtime for Part A + Part B: **24.50 s** (0 failures).

---

## (4) Calibration at $\Delta = 10$ (`STRC6/k4d10/search/bad13.json`, §M)

Running the exact same five rules and zero-search verifier `verify_cert(..., D=10)` (need $= 50$, $\operatorname{cap}_x = 10 - \deg_{G[U]}(x)$) on all **13** $\Delta = 10$ residues from `k4d10 §M` (`bad13.json`) closes **13 / 13** in **13 total leaves** (1 leaf per vector, **0 connectors** used anywhere, collapsing all five §M hand classes into just three rules: `P5_Pair`, `K13P`, `P3W`):

| `bad13` # | §M class | `m` | `cap` | Status | Rule | Leaves | Explicit witness |
|---:|---|---|---|---|---|---:|---|
| 0 | Class 1 | `[6, 6, 8, 8, 8, 3, 3]` | `[6, 6, 8, 8, 8, 9, 9]` | **CLOSED** | `P5_Pair` | 1 | `v=5, (2,3), P5=2-0-4-1-3` (0 connectors!) |
| 1 | Class 2 | `[6, 9, 7, 3, 3, 7, 7]` | `[6, 9, 7, 9, 9, 7, 7]` | **CLOSED** | `K13P` | 1 | `v=1, u0=0, L=[2,5,6], R=[5,5,5] (sum>9)` |
| 2 | Class 3 | `[2, 7, 7, 3, 7, 7, 10]` | `[9, 7, 7, 9, 7, 7, 10]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2,4,5], R=[5,5,5] (sum>10)` |
| 3 | Class 3 | `[3, 6, 7, 3, 7, 7, 10]` | `[9, 7, 7, 9, 7, 7, 10]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2,4,5], R=[5,5,5] (sum>10)` |
| 4 | Class 3 | `[3, 7, 6, 3, 7, 7, 10]` | `[9, 7, 7, 9, 7, 7, 10]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2,4,5], R=[4,5,5] (sum>10)` |
| 5 | Class 3 | `[3, 7, 7, 2, 7, 7, 10]` | `[9, 7, 7, 9, 7, 7, 10]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2,4,5], R=[5,5,5] (sum>10)` |
| 6 | Class 3 | `[3, 7, 7, 3, 6, 7, 10]` | `[9, 7, 7, 9, 7, 7, 10]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2,4,5], R=[5,4,5] (sum>10)` |
| 7 | Class 3 | `[3, 7, 7, 3, 7, 6, 10]` | `[9, 7, 7, 9, 7, 7, 10]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2,4,5], R=[5,5,4] (sum>10)` |
| 8 | Class 3 | `[3, 7, 7, 3, 7, 7, 9]` | `[9, 7, 7, 9, 7, 7, 10]` | **CLOSED** | `K13P` | 1 | `v=6, u0=1, L=[2,4,5], R=[5,5,5] (sum>10)` |
| 9 | Class 4 | `[7, 7, 7, 3, 3, 10, 7]` | `[7, 7, 7, 10, 10, 10, 7]` | **CLOSED** | `K13P` | 1 | `v=5, u0=0, L=[1,2,6], R=[5,5,5] (sum>10)` |
| 10 | Class 4 | `[7, 7, 7, 3, 10, 3, 7]` | `[7, 7, 7, 10, 10, 10, 7]` | **CLOSED** | `K13P` | 1 | `v=4, u0=0, L=[1,2,6], R=[5,5,5] (sum>10)` |
| 11 | Class 4 | `[7, 7, 7, 10, 3, 3, 7]` | `[7, 7, 7, 10, 10, 10, 7]` | **CLOSED** | `K13P` | 1 | `v=3, u0=0, L=[1,2,6], R=[5,5,5] (sum>10)` |
| 12 | Class 5 | `[10, 3, 3, 3, 8, 9, 9]` | `[10, 8, 8, 8, 8, 9, 9]` | **CLOSED** | `P3W` | 1 | `v=0, T=[4,5,6], R=[6,7,7] (cap=10)` |

---

## Lean-Formalization Blueprint (Zero Solver, ~200 Lines + 114 Leaves)

Because all five rules are **$C_{\text{in}}$-free**, **$n$-monotone**, and **single-leaf**, formalizing Gate 0A in Lean requires:
1. Five small Mathlib soundness lemmas (`K13P`, `P3W`, `P5_Pair` with 0/1/2 SL connectors, `P5P4_Pair` with 0 connectors, `P4_Edge` with 0 connectors) built directly on `K4D10M.SL.sl_cn` and `K4D10M.c8_list` (~200 lines total, standard axioms only, zero SAT/bv_decide/native_decide).
2. A single tiny kernel-evaluated witness table of **114** concrete records covering all $g = 0$ `Aut(F)`-orbits (or **234** records if also replacing `K4PCap` directly after `ext7`), fitting in 1–2 Lean modules well under the 1,000 MiB VmHWM cap.

Gate 0A: CLOSED (141/141)


## Errata from the independent verification (VERDICT_K4D9_0AB.md, 2026-12-03; folded in natively)
- **E3 (minor, wording, §1).** r(x,y) contains c(x,y), which is defined only for x ≁ y. Read it as c = 0 on G[U]-edges. There
  is no effect, since 0 TP connectors are used. Fixed inline.

Status: **independently verified (VERDICT_K4D9_0AB)**: Gate 0A CLOSED (141/141).
