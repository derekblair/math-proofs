Neon independent verification of gates 0A/0B; not a proof; native review pending

# Independent Verification of Gates 0A and 0B ($k = 4, \Delta = 9$, Target $|C| \le 42$)

> **Method & scope:** Fresh, independent verification from scratch. Zero code reused from `STRC6/k4d9/neon_scripts/`, `/tmp/k4d9_0a`, `/tmp/k4d9_0b`, `exp06`, or `exp07`. All checkers, finders, soundness tests, and enumerations are newly written under `/tmp/k4d9_v0ab/` and executed sequentially under `ulimit -v 1500000`, `timeout 600`, `nice -n 19`.

---

## (A) Gate 0A Verification (Cell $(7, 0)$, 141 Orbits)

### (A.1) Hand Audit of Gate 0A Proofs

**Setting check (`GATE0A.md:7`, `PROOF_K4D10.md:106-114`):**
Let $G = (V, E(G))$ be simple, $C_8$-free, $\Delta(G) \le \Delta = 9$, and $C \subseteq E(G)$ a strong clique with $|U| = 7$ and $H - U$ edgeless ($H = (V, C)$). Taking $W := V \setminus U$ (or equivalently restricting to $G[U \cup V(C)]$, which preserves $C_8$-freeness, $\Delta \le 9$, and strong-cliqueness of $C$), every $C$-edge leaving $U$ has its other endpoint in $W$. For $x \in U$, $X_x := \{w \in W : xw \in C\} \subseteq N_W(x) := N_G(x) \cap W$, so $n_x := |X_x| \le |N_W(x)| = \deg_G(x) - \deg_{G[U]}(x) \le 9 - \deg_{G[U]}(x) =: \operatorname{cap}_x$, and $|C| = C_{\text{in}} + \sum_{x \in U} n_x$ where $C_{\text{in}} := |C[U]| \le e(G[U])$ and $g := e(G[U]) - C_{\text{in}} \ge 0$. **Sound.**

1. **Sharp Lemma (SL), Triple Pigeonhole (TP), and Connector Slack (`GATE0A.md:43`, `PROOF_K4D10.md:111-112`):**
   - *SL bound:* For distinct $x, y \in U$ with $x \not\sim_G y$, define $A := X_x \setminus N_W(y)$ and $B := X_y \setminus N_W(x)$. Since $A \subseteq N_W(x)$ and $B \cap N_W(x) = \emptyset$, we have $A \cap B = \emptyset$. For any $a \in A, b \in B$, the $C$-edges $xa, yb$ are vertex-disjoint; since $x \not\sim y$, $x \not\sim b$, and $a \not\sim y$, strong-cliqueness forces $a \sim_G b$. If $|A|, |B| \ge 3$, picking distinct $a_1, a_2, a_3 \in A$ and $b_1, b_2, b_3 \in B$ yields the 8-cycle $x - a_1 - b_1 - a_2 - b_2 - y - b_3 - a_3 - x$ on 8 pairwise distinct vertices (since $U \cap W = \emptyset$ and $A \cap B = \emptyset$), contradiction. Hence $\min(|A|, |B|) \le 2$, giving $|CN(W, x, y)| := |N_W(x) \cap N_W(y)| \ge \max(0, \min(n_x, n_y) - 2) \ge \max(0, \min(m_x, m_y) - 2) =: c(x, y)$.
     *Note:* Non-adjacency $x \not\sim_G y$ is strictly required for SL.
   - *TP bound:* For distinct $x, y, v \in U$ with $v \not\sim_G x$ and $v \not\sim_G y$, $CN(W, v, x), CN(W, v, y) \subseteq N_W(v)$ with $|N_W(v)| \le \operatorname{cap}_v$, so $|CN(W, x, y)| \ge |CN(W, v, x) \cap CN(W, v, y)| \ge c(v, x) + c(v, y) - \operatorname{cap}_v$. (Note a minor prose imprecision in `GATE0A.md:43`: $r(x, y) := \max(c(x, y), \max_{v \not\sim x,y} \dots)$ only includes the $c(x, y)$ term when $x \not\sim_G y$; TP itself remains valid even if $x \sim_G y$, and `GATE0A.md:107` notes 0 TP connectors are actually used in the 141 certificates, verified independently in §A.2.)
   - *$(U \cup W)$-path $P_L(x, y)$ and connector slack:* Given pairwise distinct $u_0 = x, u_1, \dots, u_t = y \in U \setminus F_U$ where each step $(u_j, u_{j+1})$ is either a $G[U]$-edge (`e`, adding 1 vertex) or a $W$-connector (`c`, adding 2 vertices via $w_j \in CN(W, u_j, u_{j+1})$), the path length is $L = (t + 1) + k$ where $k$ is the number of `c`-steps. Given any forbidden set $B_W \subseteq W$ with $|B_W| \le s$, if the $k$ connector lower bounds sorted non-decreasingly satisfy $r_1 \le \dots \le r_k$ with $r_i \ge s + i$ for all $1 \le i \le k$, then greedy selection in increasing order of $r_i$ avoids $B_W$ and all $i - 1$ previously chosen connectors (at most $s + i - 1 < r_i$ forbidden elements), yielding pairwise distinct $W$-connectors disjoint from $U$ and $B_W$. **Sound.**

2. **Rule `K13P` (`GATE0A.md:45-49`):**
   - *Hypotheses:* Distinct $v, u_0, x, y, z \in U$; $u_0 \sim x, y, z$; $v \not\sim x, y, z$; $c(v, t) \ge 3$ ($t \in \{x, y, z\}$); $c(v, x) + c(v, y) + c(v, z) > \operatorname{cap}_v$.
   - *Proof check:* $R_t := CN(W, v, t) \subseteq N_W(v)$ satisfy $|R_t| \ge c(v, t) \ge 3$ (by SL, since $v \not\sim t$) and $\sum |R_t| > \operatorname{cap}_v \ge |N_W(v)|$, so two sets intersect. By full symmetry in $\{x, y, z\}$, WLOG $c_0 \in R_y \cap R_z$. Pick $b \in R_z \setminus \{c_0\}$ ($\ge 2$ choices) and $a \in R_x \setminus \{b, c_0\}$ ($\ge 1$ choice). Vertices $v, x, u_0, y, z \in U$ and $a, c_0, b \in W$ are all 8 pairwise distinct, and all 8 edges of $v - a - x - u_0 - y - c_0 - z - b - v$ lie in $E(G)$. Adjacency between $v$ and $u_0$ is not needed (if present, it only lowers $\operatorname{cap}_v$). **Sound, 0 gaps.**

3. **Rule `P3W` (`GATE0A.md:51-58`):**
   - *Hypotheses:* Distinct $v, x, y, z \in U$; $v \not\sim x, y, z$; sorted $r_0 \le r_1 \le r_2$ of $c(v, x), c(v, y), c(v, z)$ satisfy $r_0 \ge 3$, $r_1 \ge 4$, $r_0 + r_1 + r_2 \ge \operatorname{cap}_v + 3$, $r_0 + r_2 > \operatorname{cap}_v$.
   - *Proof check:* Writing $T = R_x \cap R_y \cap R_z$ and $P_{pq} = (R_p \cap R_q) \setminus T$, exact counting of multiplicities inside $N_W(v)$ gives $|P_{xy}| + |P_{xz}| + |P_{yz}| + 2|T| = (|R_x| + |R_y| + |R_z|) - |R_x \cup R_y \cup R_z| \ge (r_0 + r_1 + r_2) - \operatorname{cap}_v \ge 3$.
     - $|T| \ge 2$: pick distinct $c_0, d_0 \in T$, let $i$ have $c(v, i) = r_0 \ge 3$ and $k$ have $c(v, k) = r_2 \ge 4$.
     - $|T| = 1$: then $P_{pq} \neq \emptyset$ for some $\{p, q, r\} = \{x, y, z\}$. Pick $c_0 \in T$ and $d_0 \in P_{pq}$ ($c_0 \neq d_0$ since $P_{pq} \cap T = \emptyset$). Setting $j = q$ makes the outer pair $\{r, p\}$; since at most one of $\{p, q, r\}$ has $|R| < 4$ and all three have $|R| \ge 3$, at least one of $r, p$ has $|R| \ge 4$, so orienting $(i, k)$ (swapping $c_0, d_0$ if needed) gives $c'_0 \in R_i \cap R_j$, $d'_0 \in R_j \cap R_k$, $c'_0 \neq d'_0$, $|R_i| \ge 3$, $|R_k| \ge 4$.
     - $|T| = 0$: let $j$ achieve $r_2$, $i$ achieve $r_0$, $k$ achieve $r_1$. Then $|R_i| + |R_j| \ge r_0 + r_2 > \operatorname{cap}_v \implies R_i \cap R_j \neq \emptyset$ and $|R_k| + |R_j| \ge r_1 + r_2 \ge r_0 + r_2 > \operatorname{cap}_v \implies R_j \cap R_k \neq \emptyset$. Any $c_0 \in R_i \cap R_j$ and $d_0 \in R_j \cap R_k$ are distinct (else in $T = \emptyset$), with $|R_i| \ge r_0 \ge 3$ and $|R_k| \ge r_1 \ge 4$.
     - In all cases, pick $a \in R_i \setminus \{c_0, d_0\}$ ($\ge 1$) and $b \in R_k \setminus \{a, c_0, d_0\}$ ($\ge 1$): $v - a - i - c_0 - j - d_0 - k - b - v$ is a simple $C_8$ in $G$. **Sound, 0 gaps.**

4. **Rule `P5_Pair` (`GATE0A.md:60-66`):**
   - *Hypotheses:* Distinct $v, x, y \in U$; $v \not\sim x, y$; $m_v, m_x, m_y \ge 3$; $P_5(x, y)$ avoiding $v$ with slack $\ge 3$.
   - *Proof check:* SL gives $|R_x|, |R_y| \ge 1$.
     - Case $\alpha$ ($\exists a \in R_x, b \in R_y, a \neq b$): realize $P_5(x, y)$ avoiding $\{a, b\}$ (slack $\ge 3 \ge 2$). Cycle $v - a - x - P_5 - y - b - v$ has 8 distinct vertices ($v \notin P_5$, $a, b \notin P_5$) and 8 $G$-edges.
     - Case $\beta$ (otherwise): $R_x, R_y \neq \emptyset$ forces $R_x = R_y = \{z\}$. Pick $w \in X_v \setminus \{z\}$ ($m_v \ge 3 > 1$), $a \in X_x \setminus \{z\}$ ($m_x \ge 3 > 1$), $b \in X_y \setminus \{z, a\}$ ($m_y \ge 3 > 2$). Then $w \neq a$ (else $w \in R_x = \{z\}$) and $w \neq b$ (else $w \in R_y = \{z\}$), so $w, a, b \in W$ are pairwise distinct. For $(vw, xa) \in C \times C$: disjoint endpoints, $v \not\sim x$, $v \not\sim a$ (else $a \in R_x = \{z\}$), $w \not\sim x$ (else $w \in R_x = \{z\}$), so SC forces $w \sim_G a$; identically SC on $(vw, yb)$ forces $w \sim_G b$. Realize $P_5(x, y)$ avoiding $\{w, a, b\}$ (slack $\ge 3$): $w - a - x - P_5 - y - b - w$ is a simple $C_8$ in $G$. **Sound, 0 gaps.**

5. **Rule `P5P4_Pair` (`GATE0A.md:68-74`):**
   - *Hypotheses:* Distinct $v, x, y \in U$; $v \not\sim x, y$; $m_v \ge 2$, $\min(m_x, m_y) \ge 2$, $\max(m_x, m_y) \ge 3$; $P_5(x, y)$ and $P_4(x, y)$ both avoiding $v$ with slack $\ge 3$.
   - *Proof check:* Set-theoretic trichotomy on $(R_x, R_y)$:
     - Case $\alpha$: $\exists a \in R_x, b \in R_y, a \neq b \implies$ $C_8$ via $P_5$ as in `P5_Pair`.
     - Case $\beta$: $|R_x \cup R_y| \le 1$, so $R_x \cup R_y \subseteq Z$ with $|Z| \le 1$ (handles both $R_x = R_y = \emptyset$ and singleton $R_x \cup R_y = \{z\}$). By symmetry of $P_5(x, y)$, WLOG $m_y \ge 3, m_x \ge 2$; pick $w \in X_v \setminus Z$ ($\ge 1$), $a \in X_x \setminus Z$ ($\ge 1$), $b \in X_y \setminus (Z \cup \{a\})$ ($\ge 1$). Distinctness ($w \neq a, b$ since $w \notin Z$) and SC ($w \sim a, w \sim b$) hold identically to `P5_Pair` Case $\beta$, yielding $w - a - x - P_5 - y - b - w$.
     - Case $\gamma$: $\neg \alpha \land \neg \beta$. Then $|R_x \cup R_y| \ge 2$. If both $R_x, R_y$ were nonempty, picking $a \in R_x$ and $c \in (R_x \cup R_y) \setminus \{a\}$ yields either $c \in R_y$ (contradicting $\neg\alpha$) or $c \in R_x$ (so $|R_x| \ge 2$ and any $b \in R_y$ differs from one of $a, c$, again contradicting $\neg\alpha$). Hence exactly one of $R_x, R_y$ is empty and the other has size $\ge 2$. Since the remaining requirements ($m_v \ge 2, m_x, m_y \ge 2$, undirected $P_4(x, y)$ avoiding $v$ with slack $\ge 3$) are symmetric in $x, y$, WLOG $R_x = \emptyset$ and $|R_y| \ge 2$. Pick $b \in R_y$, $w \in X_v \setminus \{b\}$ ($m_v \ge 2$), $a \in X_x$ ($m_x \ge 2 \ge 1$). Since $R_x = \emptyset$, $a \neq b$ (else $b \in R_x$) and $a \neq w$ (else $w \in R_x$), so $b, w, a \in W$ are distinct; also $v \not\sim a$ and $w \not\sim x$ (else $\in R_x = \emptyset$), so SC on $(vw, xa)$ forces $w \sim_G a$. Realize $P_4(y, x)$ avoiding $v$ and $\{b, w, a\}$ (slack $\ge 3$): $v - b - y - P_4 - x - a - w - v$ has $1 + 1 + 4 + 1 + 1 = 8$ distinct vertices and 8 $G$-edges. **Sound, 0 gaps.**

6. **Rule `P4_Edge` (`GATE0A.md:76-82`):**
   - *Hypotheses:* Distinct $v_1, v_2, a_1, a_2 \in U$; $v_1 \sim v_2$, $a_1 \sim a_2$, $v_1 \not\sim a_1$, $v_2 \not\sim a_2$; $\min(m_{v_1}, m_{v_2}, m_{a_1}, m_{a_2}) \ge 3$, $\max \ge 4$; $P_4(a_1, a_2)$ avoiding $\{v_1, v_2\}$ with slack $\ge 2$.
   - *Proof check:* SL gives $|R_1|, |R_2| \ge 1$ for $R_i = CN(W, v_i, a_i)$.
     - Case $\alpha$ ($\exists p \in R_1, q \in R_2, p \neq q$): realize $P_4(a_1, a_2)$ avoiding $\{v_1, v_2\}$ and $\{p, q\}$ (slack $\ge 2$); $v_1 - p - a_1 - P_4 - a_2 - q - v_2 - v_1$ has 8 distinct vertices and 8 $G$-edges.
     - Case $\beta$ (otherwise): $R_1 = R_2 = \{z\}$. Case $\beta$ does not use $P_4(a_1, a_2)$, and all its hypotheses are invariant under $(v_1, v_2) \leftrightarrow (a_1, a_2)$ and $(v_1, a_1) \leftrightarrow (v_2, a_2)$, which acts transitively on $\{v_1, v_2, a_1, a_2\}$; thus WLOG $m_{a_2} \ge 4$. Pick $w_1 \in X_{v_1} \setminus \{z\}$ ($\ge 2$), $w_2 \in X_{v_2} \setminus \{z, w_1\}$ ($\ge 1$), $p_1 \in X_{a_1} \setminus \{z, w_2\}$ ($\ge 1$; $p_1 \neq w_1$ since $w_1 \notin R_1 = \{z\}$), $p_2 \in X_{a_2} \setminus \{z, w_1, p_1\}$ ($\ge 1$; $p_2 \neq w_2$ since $w_2 \notin R_2 = \{z\}$). Thus $w_1, w_2, p_1, p_2 \in W \setminus \{z\}$ are pairwise distinct. SC on $(v_1 w_1, a_1 p_1)$ forces $w_1 \sim_G p_1$ (since $v_1 \not\sim a_1$ and $v_1 \sim p_1$ or $w_1 \sim a_1$ would place a vertex in $R_1 = \{z\}$), and symmetrically SC on $(v_2 w_2, a_2 p_2)$ forces $w_2 \sim_G p_2$. Hence $v_1 - w_1 - p_1 - a_1 - a_2 - p_2 - w_2 - v_2 - v_1$ is a simple $C_8$ in $G$. **Sound, 0 gaps.**

7. **$C_{\text{in}}$-freeness, $n$-monotonicity, and $g \ge 1 \Rightarrow$ dominated-by-$g = 0$ reduction:**
   - Every rule uses only exact $G[U]$-adjacencies, $\operatorname{cap}_u = \Delta - \deg_{G[U]}(u)$ (which depends only on $G[U]$, not $C[U]$), lower bounds $n_u \ge m_u$, and strong-cliqueness on $U$-$W$ $C$-edges. None uses $C[U]$ edges, so all five rules are **strictly $C_{\text{in}}$-free**.
   - Every inequality in SL ($c(x, y)$), TP ($r(x, y)$), connector slack, and all five rules is non-decreasing in $m$, so all five rules are **$n$-monotone**.
   - *Validity of $g \ge 1 \Rightarrow$ dominated-by-$g = 0$:* Because the upstream filters (`w70d`, `ext7`, 3-set `cap[v]` `K4P`) are also $C_{\text{in}}$-free and $n$-monotone, any realized vector $n \le \operatorname{cap}$ with $\sum n_u \ge 43 - e(G[U]) + g$ ($g \ge 1$) that survives the upstream filters dominates coordinatewise any vector $m \le n$ with $\sum m_u = 43 - e(G[U])$ (since $43 - e(G[U]) \ge 22 > 0$, decrementing $g$ units is always possible), and any such $m$ must also survive the upstream filters (contrapositive of monotonicity). Hence closing all $g = 0$ surviving orbits by a $C_{\text{in}}$-free, $n$-monotone rule set validly closes all $g \ge 0$ cases—resolving `CRITIQUE_K4D9.md` `BLOCKING-1` cleanly. (Note: this assumes the upstream census `orbits141.json` truly used only $C_{\text{in}}$-free monotone filters, which we also cross-check directly on the 27 $g \ge 1$ orbits in §A.2.)

### (A.2) Independent Re-Verification of All 141 Certificates & Independent Rule Finder

Written from scratch in `/tmp/k4d9_v0ab/check_gate0a.py` (no reused code). Recomputes `eGU`, `cap[u] = 9 - deg_{G[U]}(u)`, `sum_m`, `need = 43 - eGU + g`, and all SL/TP bounds and connector slacks strictly from `GU_edges`, `m`, and $\Delta = 9$, ignoring cached certificate fields (while also checking cached fields for consistency).

- **Data integrity & alignment (`orbits141.json` vs `results.json`):** `141 / 141` orbits across `50` distinct `F_id` graphs (`g = 0`: `114`, `g = 1`: `23`, `g = 2`: `4`). Recomputed `eGU`, `cap`, `sum_m`, `need` match both `orbits141.json` and `results.json` with `0` discrepancies, and `0 <= m[u] <= cap[u]` holds everywhere.
- **Independent $g \ge 1$ dominance check:** Computing full `Aut(G[U])` over $7! = 5040$ permutations for each of the 50 `F_id` graphs confirms **`27 / 27`** $g \ge 1$ orbits (`23` at $g = 1$, `4` at $g = 2$) coordinatewise dominate a $g = 0$ orbit of the same `F_id` up to `Aut(G[U])` (`0` failures).
- **Zero-trust certificate re-verification of `results.json`:** **`141 / 141` PASS (`0` FAIL, `0` cached-field mismatches)**.
  - Rule breakdown matches `GATE0A.md` verbatim: `P5_Pair`: `100`, `K13P`: `17`, `P3W`: `12`, `P5P4_Pair`: `11`, `P4_Edge`: `1`.
  - Connector audit matches `GATE0A.md:104-107` verbatim: `84` total connectors, **`0` TP connectors** (100% SL), `0` connectors in all 11 `P5P4_Pair` and 1 `P4_Edge` certificates, and `35 / 46 / 19` (`0 / 1 / 2` connectors) across the 100 `P5_Pair` certificates. Every SL connector connects a verified non-edge in $G[U]$.
- **Independent from-scratch rule finder:** Running our own rule finder directly on `orbits141.json` closes and verifies **`141 / 141` (`0` OPEN)** with `0` TP connectors (`104` total SL connectors without global min-connector tie-breaking; identical rule distribution `P5_Pair: 100, K13P: 17, P3W: 12, P5P4_Pair: 11, P4_Edge: 1`).
  - *Individual / unique rule coverage across the 141 orbits:* `P5_Pair` alone covers `120` (`17` unique), `P5P4_Pair` covers `92` (`11` unique), `P4_Edge` covers `64` (`1` unique), `K13P` covers `17` (`0` unique), `P3W` covers `12` (`0` unique). Thus all 5 rules are valid, while `K13P` and `P3W` are redundant over the 141 orbits (they remain worthwhile for Lean simplicity and for subsuming `K4PCap` on the broader 234 `ext7`-open orbits).
- **$\Delta = 10$ calibration (`bad13.json`):** Our strict verifier confirms **`13 / 13`** $\Delta = 10$ certificates in `results.json` (`0` connectors), and our independent finder closes **`13 / 13`**.
- **Negative tamper check on our verifier:** `13 / 13` mutated certificates (zeroed `m`, forbidden-vertex injection, SL connector on an adjacent pair) rejected.

### (A.3) Concrete Soundness Tests (Random Constructions + PySAT CEGAR)

Written from scratch in `/tmp/k4d9_v0ab/soundness_0a.py` and `/tmp/k4d9_v0ab/soundness_0a_sat.py`. Every concrete graph $(G, C, U, W)$ with $|U| = 7$ is independently verified by brute force to satisfy: simple undirected $G$, $\Delta(G) \le 9$ on all vertices of $U \cup W$, $C \subseteq E(G)$, every $C$-edge meets $U$ ($H - U$ edgeless), $C$ is a strong clique in $G$ (checked over all pairs of $C$-edges), and $G$ is $C_8$-free (exact bitmask DFS over all 8-cycles). All 5 rules (`K13P`, `P3W`, `P5_Pair`, `P5P4_Pair`, `P4_Edge`, including both SL and TP connectors) are then tested on $(G[U], n, \Delta = 9)$ via our independent finder.

| Concrete soundness batch | Verified valid graphs | Rule firings | Sharp ($n + e_i$ closed) | Max $|C|$ | Max $\sum n_u$ | Notes |
|---|---:|---:|---:|---:|---:|---|
| `random_GU` (random $G[U]$, $|W| \in [4, 14]$) | 600 | **0** | 51 | 31 | 28 | Mix $C_{\text{in}} = 0$, partial, max; non-$C$ bridges |
| `targeted_50F` (all 50 $F$-classes $\times 12$, $|W| \in [5, 13]$) | 600 | **0** | 99 | 34 | 31 | 0/1/2 hub seeds; $C_{\text{in}} = 0$/partial/max; bridges |
| `pysat_cegar` (`Cadical195` CEGAR, $C_{\text{in}} = 0$, $|W| \in [5, 7]$) | 84 | **0** | 9 | 23 | 23 | 5 near-orbit + 79 high-$\sum n$ (all 50 $F$ + random $G[U]$) |
| `extremal_hairyK7_314` (hairy $K_7$ $|C|=42$ + $C_{\text{in}}=0$ + $F=314$) | 12 | **0** | 10 | 42 | 21 | Exact $|C|=42$ hairy $K_7$ and hub-seeded $F=314$ |
| **Total** | **1,296** | **0** | **169** | **42** | **31** | **0 false refutations across all 5 rules** |

Additionally, a direct PySAT exact-orbit probe on 12 un-lowered orbits at $C_{\text{in}} = 0$ and $|W| = \max(7, \max m)$ returned `0` SAT models (`1` UNSAT, `11` timeouts under the 2 s budget).

---

## (B) Gate 0B Verification (Cells $(2, 5)$ and $(1, 6)$, List-Free $9\text{v} \to 10\text{v} \to 11\text{v}$ Induction)

### (B.1) Hand Audit of Gate 0B Proofs

1. **Inherited hereditary hypotheses & `No2ConnMinDeg4` (`GATE0B.md:14-24`):**
   - For any induced subgraph $H[S]$ ($S \subseteq V$) of $H = (V, C) \subseteq G$: $C_8$-freeness, $\Delta(H[S]) \le 9$, 7-set dense-freeness ($e(H[K]) \le 17$ for $|K| = 7$ via `K4D10M.K7.k7c` at $\Delta = 9 \ge 6$, since $e(H[K]) \ge 18 > 11$ implies $\tau(C[K]) \ge 3$ and $G[K]$ has $\le 3$ non-edges, giving $|C| \le 7(9-3) = 42$), and strong-clique realizability in $G$ (ambient $G$-chords lie inside $G[S]$) are all strictly hereditary under vertex deletion.
   - `No2ConnMinDeg4`: If $8 \le |S| \le 15$ and $H[S]$ is 2-connected with $\delta(H[S]) \ge 4$, Dirac's theorem (`KGLow.dirac_two_connected_cycle`, $s = 4$) yields a simple cycle $C_L \subseteq H[S]$ with $8 = \min(|S|, 8) \le L \le |S| \le 15$. Length $L = 8$ violates $C_8$-freeness; lengths $L \in \{9, \dots, 15\}$ violate `SCCyc(9..15)` (independently verified UNSAT by PySAT in §B.2). **Sound, 0 gaps.**

2. **`SC-cut` Lemma and Strict Heredity (`GATE0B.md:20-21`):**
   - Given disjoint $A', B' \subseteq S$ with $\tau(H[A']) \ge 2$, $\tau(H[B']) \ge 2$, and for every distinct $a_1, a_2 \in A'$ and distinct $b_1, b_2 \in B'$ paths $P_A(a_1, a_2) \subseteq H[A']$ and $P_B(b_1, b_2) \subseteq H[B']$ of vertex counts $j_A, j_B \in \{2, \dots, 6\}$ with $j_A + j_B = 8$:
   - *Kőnig-free 2-matching proof:* $\tau \ge 2$ implies $E(H[A']), E(H[B']) \neq \emptyset$. SC on any $e_A \in E(H[A'])$ and $e_B \in E(H[B'])$ gives $a_0 b_0 \in M$ (cross $G$-edges). Since $\tau(H[A']) \ge 2$, some $e_1 \in E(H[A'])$ avoids $a_0$; SC with $e_B$ gives $a_1 b_1 \in M$ with $a_1 \neq a_0$. If $b_1 \neq b_0$, $\{a_0 b_0, a_1 b_1\}$ is a 2-matching; if $b_1 = b_0$, $\tau(H[B']) \ge 2$ gives $e_2 \in E(H[B'])$ avoiding $b_0$, and SC with $e_A$ gives $a_2 b_2 \in M$ with $b_2 \neq b_0$, pairing with whichever of $a_0 b_0, a_1 b_0$ avoids $a_2$. Concatenating the 2-matching with $P_A, P_B$ yields a simple $C_8$ in $G$ (since $A' \cap B' = \emptyset$ and $j_A + j_B = 8$).
   - *Strict heredity:* Nowhere does the proof require $E_H(A', B') = \emptyset$ or $E_G(A', B') = \emptyset$. Thus an `SC-cut` witness $(A', B')$ in $H[S]$ remains valid verbatim in any supergraph $H[S^+]$ ($S \subseteq S^+$, even with additional edges), so `SC-cut`-freeness is strictly hereditary under vertex deletion. Pruning `SC-cut`-obstructed 9v/10v graphs before attachment is **100% sound**.

3. **Theorem `DeltaLe3` (`GATE0B.md:61-71`):**
   - Suppose $n = |S| \in \{9, 10, 11\}$ and $\delta(H[S]) \ge 4$.
   - *2-connected:* Closed by `No2ConnMinDeg4`.
   - *Disconnected:* Components have size $\ge 5$, so $n = 9$ is impossible and $(|A|, |B|) \in \{(5, 5), (6, 5)\}$. Here $K_5$ has $\tau = 4 \ge 2$ and all-pairs $P_4$; for $|A| = 6, \delta \ge 4$, $\tau \ge 2$ and for any $a_1 \neq a_2$, picking $x \in N(a_1) \setminus \{a_2\}$ leaves $R' = A \setminus \{a_1, a_2, x\}$ ($|R'| = 3$) with $|N(x) \cap R'| \ge 2$ and $|N(a_2) \cap R'| \ge 2$, forcing a common neighbor $y \in R'$ and $P_4$: $a_1 - x - y - a_2$. `SC-cut` ($P_4 + P_4$) closes both.
   - *Cut vertex $s$:* $S \setminus \{s\} = A_0 \sqcup B_0$ with $\delta(A_0), \delta(B_0) \ge 3$, hence $|A_0|, |B_0| \ge 4$, $\tau \ge 2$, and WLOG $(|A_0|, |B_0|) \in \{(4, 4), (5, 4), (5, 5), (6, 4)\}$.
     - $|V| = 4, \delta \ge 3 \implies K_4$ (all-pairs $P_2, P_3, P_4$).
     - $|V| = 5, \delta \ge 3 \implies \Delta(\overline{G}) \le 1$, which implies all-pairs $P_4$.
       > **Minor prose slip in `GATE0B.md:69` (theorem holds):** In the subcase $r_2 \not\sim r_3$ with $r_1 \sim x$, the text writes `"gives x - r_2 - r_1 - y"`, which fails when $r_1 \not\sim y$ (allowed when $\overline{G}$ has the matching $\{r_2 r_3, r_1 y\}$). *Fix (1 line):* When $r_2 \not\sim r_3$, $\Delta(\overline{G}) \le 1$ forces $r_2$ adjacent to all of $\{x, y, r_1\}$; if $r_1 \sim y$ use $x - r_2 - r_1 - y$, whereas if $r_1 \not\sim y$ then $\Delta(\overline{G}) \le 1$ forces $r_1 \sim x$ and $x - r_1 - r_2 - y$ is a valid $P_4$.
     - $|V| = 6, \delta \ge 3$: must be 2-connected (disconnected needs $\ge 8$ vertices; a cut vertex leaves two sides of $\delta \ge 2$, hence $\ge 3 + 3 + 1 = 7 > 6$ vertices). Dirac gives a $C_6$, whose longer arc between any two vertices has $j_A \in \{4, 5, 6\}$ vertices, pairing with $j_B = 8 - j_A \in \{4, 3, 2\}$ in $K_4$.
   - **Mathematically sound** (after the 1-line prose fix at line 69).

4. **`(2,5)-QH` and `Deg9SatEdge` (`GATE0B.md:45-47`):**
   - *Threshold check:* With $U = \{x_0, x_1\}$ and $e = e(H - U) \ge 25$: if $x_0 \sim_G x_1$, then $C_{\text{in}} \le 1$ and $n_0, n_1 \le 8$, so $|C| \ge 43$ requires $e \ge 26$. Hence at $e = 25$ we must have $x_0 \not\sim_G x_1$ and $C_{\text{in}} = 0$, while at $e \ge 26$ we have $C_{\text{in}} \le 1$. Thus $n_0, n_1 \le a$ forces $|C| \le \mathbf{1}_{e \ge 26} + 2a + e \le 42$ whenever $2a < 43 - e - \mathbf{1}_{e \ge 26}$ (i.e. $a \le 8$ at $e = 25$; $a \le 7$ at $e = 26$).
   - *`(2,5)-QH`:* For $v \notin Q$, $N_G(v) \cap Q$ is $P_7$-free in $H[Q]$ (else $v - P_7 - v$ is a $C_8$). For a $C$-edge $xw$ ($x \in U, w \in W = V \setminus (U \cup Q)$), $(N_G(x) \cap Q, N_G(w) \cap Q)$ is an admissible pair (both $P_7$-free, union covers $E(H[Q])$ by SC, no distinct $p \in S, q \in T$ joined by a $P_6$ in $H[Q]$ else $x - w - P_6 - x$ is a $C_8$). No admissible pair $\implies$ no $U$-$W$ $C$-edges $\implies n_x \le A(H[Q])$. **Sound, 0 gaps.**
   - *`Deg9SatEdge`:* For $v \in S_9 := \{u \in Q : \deg_{H[Q]}(u) = 9\}$, $\Delta(G) \le 9$ forces $N_G(v) \subseteq Q$ (zero $G$-neighbors outside $Q$). If $h_0 h_1 \in E(H[Q])$ has $h_0, h_1 \in S_9$, strong-cliqueness with $h_0 h_1 \in C$ prohibits any $C$-edge $xw$ ($x \in U, w \notin U \cup Q$), because both $x, w \notin Q$ have no $G$-edge to $\{h_0, h_1\}$. Thus $N^C_{\text{out}}(x) \subseteq N_G(x) \cap (Q \setminus S_9)$, which is also $P_7$-free in $H[Q]$ (interior vertices of a $P_7$ may lie in $S_9$; only the two endpoints must lie in $N_G(x) \cap (Q \setminus S_9)$). Therefore $n_x \le a_{\text{sat}} := \max\{|S| : S \subseteq Q \setminus S_9,\ S\text{ is }P_7\text{-free in }H[Q]\}$, and $2 a_{\text{sat}} < 43 - e - \mathbf{1}_{e \ge 26} \implies |C| \le 42$. **Sound, 0 gaps.**

5. **Supporting pure-math closures for Cells $(1, 6)$ and $(2, 5)$ (`GATE0B.md:25, 31-53`):**
   - Ladder $U_{c,9}(1..13) = [0, 1, 3, 6, 10, 15, 17, 19, 22, 25, 29, 32, 35]$ re-verified by hand from Dirac + cut-splits ($6+6$ loses $\ge 1$ edge at $\Delta \le 9$).
   - Cell $(1, 6)$ partitions (`[3, 3]`, $n = 12$ `7+6`, $n = 13$ `8+6` and `7+7`) and Cell $(2, 5)$ partition `[3, 2]` all checked step-by-step: all mathematically **sound**, with one minor arithmetic slip in prose:
     > **Minor prose slip in `GATE0B.md:39` (`12v 7+6`, theorem holds):** For $B_0 \in \{K_5, K_5 - e\}$, the text claims `"≤ 1 missing edge kills ≤ 2 of the 6 orderings of the remaining 3 vertices"`. In fact a missing edge inside $R = B_0 \setminus \{b_1, b_2\}$ kills **$4$** of the $6$ orderings (e.g. missing $12$ kills `123, 213, 312, 321`, leaving `132, 231`). Since $6 - 4 = 2 > 0$, all-pairs $P_5$ still holds in $B_0$.

6. **Completeness of the induction `9v e >= 19 -> 10v e >= 22 -> 11v e >= 25` (`GATE0B.md:73-85`):**
   - *Existence of a degree-$\le 3$ vertex:* Guaranteed for every $H \in \mathcal{S}(10, 22)$ and $H \in \mathcal{S}(11, 25)$ (connected or disconnected) by `DeltaLe3`.
   - *Heredity under deletion:* Deleting $v$ of degree $\le 3$ preserves $C_8$-freeness, $\Delta \le 9$, 7-set dense-freeness, and strong-clique realizability (`SC-cut`-freeness), and keeps edges $\ge 22 - 3 = 19$ (at 9v) and $\ge 25 - 3 = 22$ (at 10v).
   - *Base case (`9v e >= 19`, NO-QH tree):* `K4D10Z.Norm` selects a max-degree vertex $v_0$ ($d_0 \in \{1..8\}$ since $e \ge 19 > 0$) and $v_1 \in N(v_0)$ of max degree; disconnected vertices simply land in the non-neighbor cell $V \setminus (N[v_0] \cup N[v_1])$, so disconnected 9v graphs are covered without loss of generality (120 root patterns = $\sum_{d_0=1}^8 d_0 (9 - d_0)$, of which 70 satisfy $1 + k_1 + k_2 \le d_0$).
   - *Attachment ranges & disconnected intermediates:* Testing $d \in [\max(0, e_{\text{next}} - e(R)), 3]$ includes $d = 0$ (producing disconnected `(9v e=22) + K1` at 10v and `(10v e=25) + K1` at 11v) and keeps disconnected 9v/10v intermediates in $\mathcal{R}_9, \mathcal{R}_{10}$. At 10v, $\Delta \le 9$ is automatic; at 11v, degree 10 is caught by `.deg_gt`.
   - **Induction architecture is complete and sound.**

### (B.2) Independent Re-Derivation of Key Gate 0B Numbers & Comparison with `GATE0B.md`

Written from scratch in `/tmp/k4d9_v0ab/verify_gate0b.py`, `/tmp/k4d9_v0ab/check_sccut_diff.py`, and `/tmp/k4d9_v0ab/check_puremath_0b.py` (using `genc8d7`, `geng`, pure-Python exact isomorphism matching, exhaustive `SC-cut`/`(2,5)-QH`/`Deg9SatEdge` checkers, and independent PySAT CEGAR).

1. **Independent `SCCyc(9..15)` verification (PySAT CEGAR, `Cadical195`, `0.11 s`):**
   - Lengths `L = 9, 10, 11, 12, 13, 14, 15`: **7 / 7 UNSAT** (`22, 63, 106, 113, 235, 246, 415` CEGAR iterations).
   - Positive control `L = 7`: **SAT** (`1` iteration). **Exact agreement with `GATE0B.md`.**

2. **Independent `genc8d7` counts & brute-force graph audit (`exp04/counts.out`):**
   - Reproduced exact counts: `8v (e>=16): 392 conn / 424 all`; `9v (e>=19): 395 / 397`; `10v (e>=22): 343 / 344`; `11v (e>=25): 882 / 885` (`11v` by edge count: `e=25: 646, e=26: 190, e=27: 43, e=28: 5, e=29: 1`).
   - Also audited `k4d10/tools/nauty2_8_9/c8prune.c` by eye and verified all `397 + 344 + 885` enumerated graphs in pure Python: `0` contain a $C_8$, `0` have $\Delta > 9$, `0` have a 7-subset with $\ge 18$ edges.

3. **Every $\delta \ge 4$ graph at 9v, 10v, 11v is `SC-cut`, and $U_{\text{sc}}(11) \le 26$:**
   - **$\delta \ge 4$ counts:** `9v`: **`1`** (`e = 20`, $K_5 \cdot K_5$, `1/1` verified `SC-cut`); `10v`: **`9`** (`9/9` verified `SC-cut`); `11v`: **`117`** (`117/117` verified `SC-cut`). **Exact agreement with `GATE0B.md:94-95`.**
   - **`9v e >= 22 + K3` (`[4, 1]`):** Unique `1` graph at `9v e = 22`; its disjoint union with $K_3$ passes brute-force `SC-cut` (`|A'| = 9, |B'| = 3`). **Exact agreement.**
   - **`10v e >= 25`:** Exact `2` graphs (`1` `SC-cut` = $K_6 \cdot K_5$, `1` non-`SC-cut`). The sole non-`SC-cut` `10v e = 25` graph closes by **both** `(2,5)-QH` (`|AdmS| = 0, A = 3`) and `Deg9SatEdge` (`|S9| = 3, a_sat = 1`). **Exact agreement.**
   - **$U_{\text{sc}}(11) \le 26$:** All **`49 / 49`** `11v` graphs with $e \ge 27$ (`e=27: 43, e=28: 5, e=29: 1`) carry a brute-force-verified `SC-cut` witness (`0` survivors with $e \ge 27$). **Exact agreement.**

4. **The 3 named `11v e = 25` survivors (`genc8d7 -c -D9 11 25:25`):**
   Exhaustive $2^{11}$ `(2,5)-QH` + `Deg9SatEdge` verification on all `SC-cut`-surviving `11v` graphs yields **exact agreement** with `GATE0B.md:129, 160, 170-172` (`0` open):
   - **`idx = 0`:** connected, `e = 25`, `degs = [9, 9, 8, 3^8]`, $\tau = 3$, `|AdmS| = 43`, `A = 4`; closed by `Deg9SatEdge` (`|S9| = 2`, `has_P7_out = True`, exact `a_sat = 2 < 9`).
   - **`idx = 1`:** connected, `e = 25`, `degs = [9, 9, 9, 3^7, 2]`, $\tau = 3$, `|AdmS| = 43`, `A = 4`; closed by `Deg9SatEdge` (`|S9| = 3`, `|Q \ S9| = 8 < 9`, exact `a_sat = 1`).
   - **`idx = 9`:** connected, `e = 25`, `degs = [9, 9, 9, 4, 3^6, 1]`, $\tau = 4$, `|AdmS| = 2`, `A = 4`; closed by `Deg9SatEdge` (`|S9| = 3`, `|Q \ S9| = 8 < 9`, exact `a_sat = 2`).

5. **Independent `9v -> 10v -> 11v` induction replay & comparison with `GATE0B.md`:**

| Quantity | `GATE0B.md` Mode B | Independent Mode B | `GATE0B.md` Mode A | Independent Mode A (separated `SC-cut`) | Independent Mode A (general `SC-cut`) |
|---|---:|---:|---:|---:|---:|
| 9v `SC-cut` / viable parents | `0 / 397` | `0 / 397` | `13 / 384` | **`13 / 384`** | `131 / 266` |
| `9v -> 10v` raw attachments | `35,968` | **`35,968`** | `34,687` | **`34,687`** | `23,515` |
| `9v -> 10v` `(c8, d7, iso)` | `(34570, 160, 1238)` | **`(34570, 160, 1238)`** | `(33706, 100, 881)` | **`(33706, 100, 881)`** | `(22980, 0, 535)` |
| 10v reached / unreached (all `SC-cut`) | `335 / 9` | **`335 / 9`** | `307 / 37` | **`307 / 37`** | `171 / 173` |
| 10v viable parents for Stage 4 | `335` | **`335`** | `141` | **`141`** | `91` |
| `10v -> 11v` raw attachments | `43,466` | **`43,466`** | `18,051` | **`18,051`** | `12,006` |
| `10v -> 11v` `(deg>9, c8, d7, iso)` | `(4404, 36322, 320, 2420)` | **`(4404, 36322, 320, 2420)`** | `(3170, 14471, 20, 390)` | **`(3170, 14471, 20, 390)`** | `(2549, 9240, 0, 217)` |
| 11v reached `(e25, e26, e27)` | `662 (545, 112, 5)` | **`662 (545, 112, 5)`** | `155 (149, 6, 0)` | **`155 (149, 6, 0)`** | `41 (36, 5, 0)` |
| 11v `SC-cut`-viable `(both, QH-only, Sat-only)` | `44 (27, 14, 3)` | **`44 (27, 14, 3)`** | `44 (27, 14, 3)` | **`44 (27, 14, 3)`** | `38 (27, 8, 3)` |

   - **Exact agreement:** Every single integer in both Mode B and Mode A of `GATE0B.md:126-129, 155-160` is reproduced to the last digit when `SC-cut` is restricted to separated pairs $E_H(A', B') = \emptyset$, with `0` spurious graphs and `0` missed viable graphs at any stage.
   - **Helpful finding (stronger general `SC-cut`):** Allowing $E_H(A', B') \neq \emptyset$ (which the exact same `SC-cut` proof in `GATE0B.md:20-21` already permits!) prunes `131` (vs `13`) 9v graphs, `253` (vs `203`) 10v graphs, and `847` (vs `841`) 11v graphs. Independent PySAT CEGAR confirmed **`131 / 131`** general-`SC-cut` 9v graphs and **`6 / 6`** extra general-`SC-cut` 11v graphs are genuinely NOT strong-clique realizable (while `33 / 38` remaining 11v graphs ARE realizable as positive controls). Using general `SC-cut` in Lean would cut Stage 3–4 attachments by `~33%` (`52,738 -> 35,521`) and `QH`-only 11v graphs from `14 -> 8` at zero extra theorem cost.

6. **Exhaustive `geng` verification of the 6 pure-math building blocks (`check_puremath_0b.py`, `0.10 s`):**
   - `DeltaLe3` blocks: `4v (d>=3)`: `1/1`, `5v (d>=3)`: `3/3`, `6v (d>=3)`: `19/19`, `6v (d>=4)`: `4/4` — all pass.
   - `[3, 3]` (`7v e = 17`): `10/10` pass.
   - `12v 7+6`: `B0 (5v e>=9)`: `2/2` all-pairs $P_5$; `A0 (6v e>=12)`: `9/9` all-pairs $P_3$.
   - `13v 8+6`: `A0 (7v e>=15, d>=3)`: `64/64` all-pairs $\{P_3, P_4\}$.
   - `13v 7+7`: `A0 (6v e>=13)`: `4/4` all-pairs $P_3, P_4, P_5$; `B0 (6v e>=11, d>=3)`: `13/13` all-pairs $\{P_3, P_4\}$.
   - `[3, 2]` (`7v + 5v`, $e_1 + e_2 \ge 25$): `123/123` pairs closed by `SC-cut`.
   - **Exact agreement with `GATE0B.md:167`** (`0` discrepancies).

*Note on scope of verification:* Our Gate 0B code independently verified `SCCyc(9..15)`, the `genc8d7` oracle graphs, `DeltaLe3`, `SC-cut`, `(2,5)-QH`, `Deg9SatEdge`, the `9v -> 10v -> 11v` attachment counts/classes, and all 6 pure-math claims; we did not re-implement the `K4D10Z.Norm` 9v branching-tree module counter (`725` / `747` `gen9lean` modules), though the mathematical completeness of `K4D10Z.Norm` on connected and disconnected 9v graphs was audited in §B.1.

---

Gate 0A verify: PASS (all 5 rules + SL/slack + C_in-free/n-monotone + g>=1 dominance sound by hand; 141/141 certs + 13/13 d=10 certs re-verified zero-trust; 141/141 independently re-derived; 0/1,296 rule firings on verified C8-free Delta<=9 SC graphs)
Gate 0B verify: PASS (all proofs & 9v->10v->11v induction sound, noting 2 harmless prose slips at GATE0B.md:39,69; SCCyc(9..15) UNSAT; exact match on all Mode A/B counts, delta>=4 all SC-cut, U_sc(11)<=26, and the 3 named 11v e=25 survivors idx 0,1,9)
