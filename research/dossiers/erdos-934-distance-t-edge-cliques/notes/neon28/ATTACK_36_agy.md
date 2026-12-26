# Adversarial Referee Report on `ANSWER_35.md` (Round 36)

Each piece `(P1)`–`(P5)` and each suspicion `(a)`–`(e)` from `BRIEF_36_attack.md` has been stress-tested line by line.

---

## Executive Summary of Verdicts

| Piece | Verdict | Key Finding |
|---|---|---|
| **(P1) Theorem 5, Steps 3–4** | **HOLDS** *(conditional on all-root completeness; see (e))* | Both `6-loc` at `cp2 > 0` (`Q2 = 0` at Line 30) and $m_{u_i}(x) = 6 - m_v(x)$ for $x \in D_i$ at `cp2 > 0` are airtight. Zero circularity within `RESIDUAL_35.txt`. |
| **(P2) Proposition 4 (`(3,1,3,2)`)** | **HOLDS** *(unconditional, single-root)* | Verified via exact $m$-sum ($738$) and $w$-sum ($746$) on Lines 34, 36, 39; confirms `(3,1,3,2)` truly had $m=1, w=3$, impossible when $cp_3 = 0$. |
| **(P3) Theorem 1 (Conclusions 1 & 2)** | **NEEDS-REPAIR (minor wording)** *(unconditional, single-root)* | Proof is sound; line 72 only rules out $m_v = 2$ for the 4th vertex of $A_r$ and should say $m_v \le 2$ to explicitly cover $m_v = 1$. |
| **(P4) Theorem 2 (Conclusions 1 & 2)** | **NEEDS-REPAIR (minor clarity)** *(unconditional, single-root)* | Bipartite $V_2(T)$–$V_4(\bar T)$ bound and $T$-splitting are airtight; line 119 should state explicitly why $x_5' = x_5^*$ forces $d_5 = 2$, so $d_5 = 1$ forces $x_5' \in W$. |
| **(P5a) Lemma 3a & Theorem 3 (`e=1`)** | **NEEDS-REPAIR (minor wording)** *(unconditional, single-root)* | Sound; same $m_v \le 2$ wording repair as in (P3) at line 183/188. |
| **(P5b) Theorem 5, Step 2 ($R(v)=0$) & Global Closure** | **NEEDS-REPAIR (load-bearing external hypothesis; see (e))** | Valid **if and only if** `RESIDUAL_35.txt` (via the upstream 508 list + Stage 1/2 + duality + `gen27` + rounds 31–34) is provably exhaustive for **every** vertex $u \in V(G)$, with no un-enumerated root class (e.g., $k \ne 4$ roots, $e \ge 2$, $cp_{\ge 4}$, $f \ge 4$). |

**Bottom line:** No internal mathematical flaw or counterexample breaks any single-root theorem (`Theorems 1, 2, 3, Proposition 4`) or the internal logic of `Theorem 5`. The **single genuine vulnerability** in closing the $|E|=1299$, girth-$6$ case is **Suspicion (e)**: all-root completeness of the upstream profile list.

---

## Detailed Adversarial Audit by Piece and Suspicion

### (P1) Theorem 5, Steps 3–4 — **VERDICT: HOLDS** *(conditional on all-root completeness; see (e))*

#### Testing Suspicion (a): Does `6-loc` hold at `cp2 > 0` roots, and can $Q_2$ be nonzero at Line 30?
- **Can $Q_2(v) > 0$ at Line 30?** **No.** By definition (`ANSWER_29.md` lines 202–203), a triple $(i, \{y_1, y_2\}, w)$ counted by $Q_2(v)$ has $w \in N_2(v) \setminus N_2^{(i)}$ and distinct $y_1, y_2 \in N(w) \cap N_3(v)$ with $d(u_i, y_1) = d(u_i, y_2) = 2$. Then $y_1$ has a parent in $N_2^{(i)}$ and a distinct parent $w \notin N_2^{(i)}$, so $p(y_1) \ge 2$; likewise $p(y_2) \ge 2$. Since $y_1 \ne y_2$, this requires at least **two** distinct $p \ge 2$ vertices in $N_3(v)$. At Line 30, $cp_2(v) = 1$, $cp_3(v) = 0$, and $|N_3(v)| = 149 = 150 - 1$, so there is only **one** vertex with $p \ge 2$. Hence $Q_2(v) = 0$ unconditionally.
- **Does `6-loc` hold at `cp2 > 0` roots (specifically Line 30) with `(3,3,4,1)` vertices?** **Yes.** Let $y^*$ be the unique $p = 2$ vertex at Line 30, with parents $z_1^* \in N_2^{(1)}$ and $z_2^* \in N_2^{(2)}$. Consider all potential edge cases in the bijection of `ANSWER_29.md` lines 210–214:
  1. *Can $y^*$ contribute $+2$ to $f_x(i)$ for a single $i$?* No: $y^*$ has at most one parent in $N_2^{(i)}$ (else $u_i - z_a - y^* - z_b - u_i$ is a $C_4$, contradicting girth $6$).
  2. *For a `(3,3,4,1)` vertex $x \sim y^*$, does $\sum_i \binom{f_x(i)}{2} = 1$ always give a genuine, simple, avoiding-$v$ $6$-cycle?* Yes. Since $k = |\{i : f_x(i) \ge 1\}| = 3$ and $w = \sum_i f_x(i) = 4$, the multiset of positive entries of $f_x$ is uniquely $\{2, 1, 1\}$, so $\sum_i \binom{f_x(i)}{2} = 1$. Let $i$ be the unique branch with $f_x(i) = 2$, realized by two distinct vertices $y_1, y_2 \in N(x) \cap N_3(v)$ with $d(u_i, y_1) = d(u_i, y_2) = 2$ (one of which may be $y^*$). Their unique $N_2^{(i)}$-parents $z_1, z_2$ must be distinct (else $z_1 - y_1 - x - y_2 - z_1$ is a $C_4$). Thus $u_i - z_1 - y_1 - x - y_2 - z_2 - u_i$ is a simple $6$-cycle through $u_i$ avoiding $v$, and $u_i$ is its unique vertex in $N_1(v)$ (so it is never double-counted at another $u_j$).
  3. *Could a $6$-cycle $C$ through $u_i$ avoiding $v$ escape the three buckets ($w \in N_4, N_3, N_2 \setminus N_2^{(i)}$)?* No. In $C = u_i - z_1 - y_1 - w - y_2 - z_2 - u_i$, $z_1, z_2 \in N_2^{(i)}$ are distinct; neither can be adjacent to $N_1(v) \setminus \{u_i\}$ ($C_4$) or to $N_2(v)$ ($C_3/C_5$), so $y_1, y_2 \in N_3^{(i)}$ are distinct ($C_4$); $w \in N(y_1) \cap N(y_2)$ cannot lie in $N_0 \cup N_1$ (since $y_1 \in N_3$) and cannot lie in $N_2^{(i)}$ (else $w = z_1$ and $w = z_2$). Since $e(v) = 0$ at Line 30, $P_2^{\text{same}}(v) = 0$.
  4. *Could $c_6(u) \ne 1$ on Line 30 or $c_6(u) \ne 2$ on Lines 38, 40, 41?* No: in any girth-$6$ graph, $c_6(u) = \sum_{y \in N_3(u)} \binom{p_u(y)}{2}$ is exact (two $N_2$-parents of $y$ must have distinct $N_1$-parents by $C_4$-freeness). Line 30 has $cp_2 = 1, cp_{\ge 3} = 0 \implies c_6 = 1$; Lines 38, 40, 41 have $cp_2 = 2, cp_{\ge 3} = 0 \implies c_6 = 2$.
  5. *Boundary cases $|V_1| = 0$ or $|V_2| = 0$ in Step 4:* Handled automatically by $3|V_1| = 6|V_2|$ and $|V_1| + |V_2| = 433$.

#### Testing Suspicion (b): Is $m_{u_i}(x) = 6 - m_v(x)$ valid for $x \in D_i$ when `cp2 > 0`, and is there any circularity in $n_{m=4}(u) \le 3$?
- **Validity of $m_{u_i}(x) = 6 - m_v(x)$ when `cp2 > 0` (and $e(v) = 0$, $N_5 = \emptyset$):** **Holds unconditionally.** Re-checking every layer from $u_i$:
  - $N_1(u_i) = \{v\} \cup N_2^{(i)}$ ($N_1(v)$ independent).
  - $N_2(u_i) = (N_1(v) \setminus \{u_i\}) \sqcup N_3^{(i)}$ ($N_2(v)$ independent, no $C_4$ between $N_2^{(i)}$ and $N_1(v) \setminus \{u_i\}$). If a $p = 2$ vertex $y^*$ has $i \in B(y^*)$, then $y^* \in N_3^{(i)} \subseteq N_2(u_i)$.
  - $N_3(u_i) = A_i \sqcup B_i$, where $A_i = N_2(v) \setminus N_2^{(i)}$ and $B_i = \{x \in N_4(v) : i \in S(x)\}$. Check the `cp2 > 0` wrinkle: if $y^* \in N_3^{(i)}$ is a $p = 2$ vertex with second parent $z_2^* \in N_2(v) \setminus N_2^{(i)}$, then $z_2^*$ already lies in $A_i$; this raises $p_{u_i}(z_2^*)$ from $1$ to $2$ but does **not** alter the set $N_3(u_i) = A_i \sqcup B_i$. Because $e(v) = 0$, $N_3^{(i)}$ has no neighbors in $N_3(v)$, so no other vertices enter $N_3(u_i)$.
  - Since $N_5(u_i) = \emptyset$, $N_4(u_i) = C_i \sqcup D_i$ with $C_i = N_3(v) \setminus N_3^{(i)}$ and $D_i = \{x \in N_4(v) : i \notin S(x)\}$.
  - Take any $x \in D_i$. Because $N_5(v) = \emptyset$, $N(x)$ splits into $m_v(x)$ neighbors in $N_3(v)$ and $6 - m_v(x)$ neighbors in $N_4(v)$. Since $i \notin S(x)$, no neighbor of $x$ in $N_3(v)$ lies in $N_3^{(i)}$ (even if $x$ is adjacent to a $p = 2$ vertex $y^*$, we must have $i \notin B(y^*)$, so $y^* \in C_i$). Hence all $m_v(x)$ $N_3(v)$-neighbors of $x$ lie in $C_i \subseteq N_4(u_i)$. Meanwhile, for every $x' \in N(x) \cap N_4(v)$, the clique rule $S(x) \cup S(x') = [6]$ forces $i \in S(x')$, so all $6 - m_v(x)$ $N_4(v)$-neighbors of $x$ lie in $B_i \subseteq N_3(u_i)$. Therefore $N(x) \cap N_3(u_i) = N(x) \cap N_4(v)$, giving $m_{u_i}(x) = 6 - m_v(x)$ identically.
- **Circularity check for $n_{m=4}(u) \le 3$:** **No circularity within `RESIDUAL_35.txt`.** The elimination DAG is strictly acyclic:
  1. Single-root kills (no dependence on other roots): Theorems 1, 2, 3 and Proposition 4 eliminate Lines 10–18, 20–28, 34, 36, 39.
  2. Step 1: every remaining profile in `RESIDUAL_35.txt` has $e = 0$.
  3. Step 2: Theorem 3B forces $R = 0$ at every root, eliminating Lines 1–9, 19, 29, 31, 32, leaving strictly $\mathcal{S} = \{30, 33, 35, 37, 38, 40, 41\}$.
  4. Step 3: checking $n_{m=4}$ on $\mathcal{S}$ directly gives $3$ (Line 30), $2$ (Line 33), $1$ (Lines 35, 37), and $0$ (Lines 38, 40, 41)—all $\le 3$ (and every $m=2$ vertex in $\mathcal{S}$ is `(3,2,3,1)` or `(3,2,4,2)`, both with $k = 3$, so $6 - k = 3$ is exact).

---

### (P2) Proposition 4 (`(3,1,3,2)` impossible when $cp_3 = 0$) — **VERDICT: HOLDS** *(unconditional, single-root)*

- **Definition-mismatch check:** To rule out the possibility that `(3,1,3,2)` used a different convention for its second coordinate $m$, we verified the exact sums on Lines 34, 36, 39 of `RESIDUAL_35.txt` (all have $cp_2 = 2, cp_3 = 0, e = 0$, so $|N_3| = 148$, $|N_4| = 248$, $e(N_3, N_4) = 146(5) + 2(4) = 738$, and $\sum_{x \in N_4} w_v(x) = 146(5) + 2(8) = 746$):
  - Line 34: $\sum m = 239(3) + 1(1) + 6(2) + 2(4) = 738$; $\sum w = 239(3) + 1(3) + 6(3) + 2(4) = 746$.
  - Line 36: $\sum m = 240(3) + 1(1) + 5(2) + 1(3) + 1(4) = 738$; $\sum w = 240(3) + 1(3) + 5(3) + 1(4) + 1(4) = 746$.
  - Line 39: $\sum m = 241(3) + 1(1) + 4(2) + 2(3) = 738$; $\sum w = 241(3) + 1(3) + 4(3) + 2(4) = 746$.
  Thus `(3,1,3,2)` literally has $m_v(x) = 1$ and $w_v(x) = 3$.
- **Proof check:** In any $C_4$-free graph, $150 - |N_3(v)| = \sum_{y \in N_3(v)} (p(y) - 1)$, so $|N_3(v)| = 150 - cp_2(v)$ is strictly equivalent to $p(y) \le 2$ for all $y \in N_3(v)$. Then $m_v(x) = 1 \implies N(x) \cap N_3(v) = \{y\} \implies w_v(x) = p(y) \le 2 < 3$. Airtight.
- **Note for code audit:** The presence of `(3,1,3,2)` in `RESIDUAL_35.txt` indicates a generator bug where `mode = 2` allowed $w - m = 2$ with $m = 1$ even when $cp_3 = 0$. Audit `gen27` to confirm this bug was strictly *over*-permissive (never falsely excluding a valid type).

---

### (P3) Theorem 1 (Conclusions 1 & 2) — **VERDICT: NEEDS-REPAIR (minor wording only)** *(unconditional, single-root)*

#### Testing Suspicion (d):
1. **Could $x_5$ be adjacent to $A$ through some other path?** **No** (for $D_i(x)$). By definition, $D_i(x) = \sum_{x' \in N(x) \cap N_4(v)} \delta_{x'}(i)$ only counts *direct $N_4$-edges* incident to $x$; paths through $N_3$ are already counted by $F_i(y_r)$. Because $G$ is $6$-regular, $N_5(v) = \emptyset$, and $m_v(x_5) = 5$, $x_5$ has $N_4$-degree $6 - 5 = 1$. In Conclusion 2 ($d_0 = 1$), $x_5 \sim x_0$, so $N(x_5) \cap N_4(v) = \{x_0\}$. Since $x_0 \notin A$, $x_5$ has zero $N_4$-neighbors in $A$. Also $x_5 \notin A$ by $C_3$-freeness ($x_0 - y_r - x_5 - x_0$).
2. **Can members of $A_r$ have $m = 1$?** **Minor wording defect at line 72.**
   - *Exact line:* `ANSWER_35.md` line 72 writes *"If the fourth vertex in $A_r$ had $m_v = 2$, then $\sum_{i \ne j_r} F_i(y_r) \le f_{x_0}(j_r') + 3(3) + 1(1) = f_{x_0}(j_r') + 10 < f_{x_0}(j_r') + 11$... Thus the fourth vertex has $m_v = 3$."* Because Theorem 1's hypotheses do not assume `n111 = 0`, the case $m_v = 1$ was omitted in words.
   - *Repair:* Replace *"had $m_v = 2$"* with *"had $m_v \le 2$"*. An $m_v = 1$ vertex contributes $m_v(x) - f_x(j_r) = 1 - 1 = 0 \le 1$, so the upper bound $\le f_{x_0}(j_r') + 10 < f_{x_0}(j_r') + 11$ still holds (indeed $\le f_{x_0}(j_r') + 9$), forcing $m_v = 3$.
- **Other checks on Theorem 1:**
  - *Double-counting check on line 83:* In $S_r = \sum_{x \in A_r} (D_{j_r'}(x) + D_3(x))$, since $j_r' \in \{1, 2\}$ and $3 \notin \{1, 2\}$, $j_r' \ne 3$, so any single edge $x x'$ ($x \in A_r$, $x' \in N_4(v) \setminus \{x_0, x_5\}$) contributes at most $\delta_{x'}(j_r') + \delta_{x'}(3) \le \delta_{x'}(1) + \delta_{x'}(2) + \delta_{x'}(3) \le \Delta(x')$. Because $A_1, \dots, A_4$ are pairwise disjoint, each $x'$ contributes at most $(6 - m_v(x'))\Delta(x')$. Airtight.
  - *Case exhaustiveness in lines 75–77 ($a_4(r) = 4$):* All integer pairs $(F_{j_r'}, F_3)$ with $F_{j_r'} \ge f_{x_0}(j_r')$, $F_3 \ge 2$, and $F_{j_r'} + F_3 \le f_{x_0}(j_r') + 3$ are covered: $\{(2,2), (2,3), (3,2)\}$ for $f=2$, and $\{(1,2), (1,3), (2,2)\}$ for $f=1$.
  - *Arithmetic on Lines 10, 11, 14–18, 20:* All 8 re-checked and exact.

---

### (P4) Theorem 2 (Conclusions 1 & 2) — **VERDICT: NEEDS-REPAIR (minor clarity only)** *(unconditional, single-root)*

#### Testing Suspicion (c): Bipartite $V_2(T)$–$V_4(\bar T)$ bound and $T$-splitting subcases, plus line 119
1. **Minor clarity gap at line 119:**
   - *Exact line:* `ANSWER_35.md` line 119 writes *"If $d_5 = 1$: as above $x_5'$ must be `(3,4,4)` and excluded from $A$..."* A hostile referee could ask: *could $x_5' = x_5^*$ (the other `(3,5,5)` vertex) give $d_5 = 1$?*
   - *Repair:* Insert one sentence: *"If $x_5' = x_5^*$, the clique rule $S(x_5) \cup S(x_5^*) = [6]$ with $|S(x_5)| = |S(x_5^*)| = 3$ forces $S(x_5^*) = [6] \setminus S(x_5)$, so all doubled branches of $x_5^*$ lie outside $S(x_5)$ and $d_5 = \sum_{i \notin S(x_5)} \delta_{x_5^*}(i) = \Delta(x_5^*) = 2 \ne 1$. Hence $d_5 = 1$ forces $x_5' \ne x_5^*$, so $m_v(x_5') \le 4$ and $x_5'$ must be `(3,4,4)`."*
2. **Bipartite $V_2(T)$–$V_4(\bar T)$ bound (lines 122–125):** **Airtight.**
   - In Conclusion 2, the only types with $k \ge 4$ are `(4,4,4)` ($V_4$), so by the clique rule all $4 n_T$ $N_4$-edges from $V_2(T)$ land in $V_4(\bar T)$.
   - Distinct $2$-subsets $T$ have disjoint $\bar T$, hence disjoint $V_4(\bar T)$.
   - Every vertex of $V_4(\bar T)$ has degree $\le 2$ into $V_2(T)$; by $C_4$-freeness, $d_2 \le \binom{n_T}{2}$. With $2 d_2 + d_1 = 4 n_T$ and $d_1 \ge 0$, both $|V_4(\bar T)| \ge d_1 + d_2 = 4 n_T - d_2 \ge 4 n_T - \binom{n_T}{2}$ and $|V_4(\bar T)| \ge 2 n_T$ hold.
   - All 6 partitions of $5$ into $\ge 2$ parts give $\sum f(n_T) \in \{14, 16, 17, 18, 19, 20\} > 11 \ge |V_4|$. Thus all $5$ vertices of $V_2$ share one $T = \{1, 2\}$, $|V_4(\bar T)| \ge 10$, and $e_T = n_{444} - 10 \in \{0, 1\}$, with $n_{344} + e_T = 3$ for both Line 23 ($2+1$) and Line 24 ($3+0$).
3. **$T$-splitting subcases (lines 126–135):** **Airtight.**
   - Since $S(x_5) \sqcup S(x_5^*) = [6]$, either one of $S(x_5), S(x_5^*)$ contains $T$ (Subcase (i)) or each meets $T$ in $1$ element (Subcase (ii)).
   - In Subcase (ii), $f_{x_5}(1) = 1$ and $f_{x_5^*}(2) = 1$ (by the same $3 \ge 4$ contradiction if $\ge 2$). Since $x_5^*$ is the unique $N_4$-neighbor of $x_5$ and $\delta_{x_5^*}(2) = 0$, $D_2(x_5) = 0$ is exact, giving $F_2(y_r) \ge 4$ for all $r \in \{2,3,4,5\}$.
   - No `(2,2,2)` vertex lies in $A_r$ (since $S = \{1,2\}$ is disjoint from $j_r \in \{3,4,5,6\}$), and $x_5^* \notin A_r$ ($C_3$-freeness). The upper bound $4 \le (4 - q_r - u_r - w_r) + u_r + 2w_r = 4 - q_r + w_r$ gives $w_r \ge q_r$; combined with $q_r + u_r + w_r \ge 2$, this gives $2 w_r + u_r \ge 2 \implies w_r + u_r \ge 1$ for $w_r, u_r \in \mathbb{Z}_{\ge 0}$. At $y_1 \in N_3^{(1)}$, $q_1 = 0 \implies w_1 + u_1 \ge 2$. Summing over the disjoint sets $A_1, \dots, A_5$ gives $3 \ge 6$. Airtight.

---

### (P5) Lemma 3a, Theorem 3 (`e = 1`), and Step 2 ($R(v) = 0$)

#### (P5a) Lemma 3a and Theorem 3 — **VERDICT: NEEDS-REPAIR (minor wording only)** *(unconditional, single-root)*
- **Lemma 3a (lines 147–158):** Every step checked—$b^* \ne b^{**}$ by girth $6$; excluded pair $(y, i) \in \{(y^*, b^{**}), (y^{**}, b^*)\}$ covers both $d(u_i, y) = 3$ and $d(z, y) = 2$; $d(z, y) = 3$ with $w_2 \in N_3(v)$ would require two distinct edges in $E(N_3(v))$ (since $w_1 \in N_3^{(z)}$ and $y \notin N_3^{(z)}$), contradicting $e(v) = 1$; $d(z, x) = 3$ with $w_2 \in N_3(v)$ adds at most $\varepsilon_i(x) \in \{0, 1\}$ (and $x$ cannot touch both $y^*$ and $y^{**}$ by $C_3$-freeness). **Airtight.**
- **Theorem 3 (lines 160–201):**
  - *Minor wording repair:* At line 183/188 ("Exactly as in Theorem 1 (Step 3)"), inherit the same fix "$m_v \le 2$" (instead of "$m_v = 2$") to explicitly exclude $m_v = 1$ as the 4th vertex of $A_r$ when $a_4(r) = 3$.
  - All defect bounds verified: at $y_4 = y^*$, $x \in A_4 \implies x \not\sim y^{**}$ ($C_3$), so $\varepsilon_2(x) = 0$; at $y_r$ ($r \in \{1,2,3\}$), $x \in A_r \implies x \not\sim y^*$ ($C_4$ with $x_0, y^*, y_r$), so $\varepsilon_3(x) = 0$, and at most one $x \in A_r$ touches $y^{**}$ ($C_4$ with $y_r, y^{**}$), so $\sum_{x \in A_r} \varepsilon_1(x) \le 1$, while $\varepsilon_2(x) = 0$ since $2 \notin \{b^*, b^{**}\} = \{1, 3\}$.
  - All arithmetic on the $(2,2)$, $(3,1)$, $(1,3)$ distributions ($\min = 11$) and on Lines 25–28 ($6, 8, 8, 8 < 11$) is exact.

#### (P5b) Theorem 5, Step 2 (and global closure) & Suspicion (e) — **VERDICT: NEEDS-REPAIR (external all-root completeness must be verified)**

**This is the one genuinely dangerous point in the entire proof.**

- **What `ANSWER_35.md` actually proved:** Theorem 5 (line 219) explicitly assumes:
  $$\text{(Complete-List Hypothesis): every vertex } v \in V(G) \text{ has its root profile in } \texttt{RESIDUAL\_35.txt}.$$
  Under that hypothesis, Steps 1–4 are 100% valid.
- **How Theorem 5 BREAKS if Suspicion (e) occurs (roots outside the 508 list, e.g., $k \ne 4$ roots):**
  Notice `BRIEF_29.md` line 1 and `BRIEF_35.md` line 1 say *"girth 6, $k = 4$ roots, $n = 433$"*, and `BRIEF_36_attack.md` line 14 specifically asks *"are there roots whose profile is outside the 508 list (for example roots with $k \ne 4$)?"*
  If **even a single vertex $u \in V(G)$** can realize a root profile $P^*$ outside the original 508 list (whether from $k \ne 4$, from an unproved cap on $cp_2, cp_3, cp_{\ge 4}, e, f_x(i)$, from $|N_5| > 0$, or from an upstream extremal-root filter), then **Theorem 5 collapses at Step 1**:
  - **Concrete break of Step 1 & Step 2:** If an unlisted root profile $P^*$ has $e(P^*) \ge 1$ (e.g. $e = 2$), then a Line 19 root ($R = 2$) can have five $e = 0$ neighbors and one neighbor of type $P^*$ with $e = 2$, satisfying $\sum_{i=1}^6 e(u_i) = R(v) = 2$. Then $R(v) = 0$ fails, rescuing Lines 1–9, 19, 29, 31, 32.
  - **Concrete break of Step 3:** If an unlisted $e = 0$ profile $P^*$ has $n_{m=4}(P^*) \ge 4$, then $\sum_{i=1}^6 n_{m=4}(u_i)$ can reach $24$, rescuing Lines 33, 35, 37.
  - **Concrete break of Step 4:** If an unlisted $e = 0$ profile $P^*$ can neighbor $V_1$ or $V_2$ (e.g., with $c_6(P^*) = 0$ or $c_6(P^*) \ge 3$), then $V(G) = V_1 \sqcup V_2$ and $3|V_1| = 6|V_2|$ fail, escaping the $3 \mid 433$ contradiction.
  - *(Recall also from Round 26 that Lemma 24.1 itself—which was used earlier to prune down to the 508 list and force $|N_5| = 0$—already required the pre-duality list to be complete for **every** root of $G$, not merely $k = 4$ roots.)*

- **Required repair / verification checklist before declaring $|E| = 1299$, girth $6$ closed:**
  1. **Verify what "$k = 4$ roots" means upstream:**
     - If $k$ means root eccentricity $\max_x d(v, x) = 4$: note $\max_x d(v, x) \le 3$ is impossible for every root (since $1 + 6 + 30 + 150 = 187 < 433$), so the only alternative is $|N_5(v)| > 0$. Confirm that $|N_5(v)| = 0$ was proved for **every** vertex of $G$ from an all-root-complete pre-duality enumeration.
     - If $k = 4$ means a different per-root invariant (e.g., $\max_{x \in N_4} k_v(x) = 4$—wait, Lines 17 and 20 already contain `(5,5,5)`, so it is not $\max k_v \le 4$—or some other filter used to generate the 508 list): you must prove **every** vertex of $G$ satisfies that condition, or include all $k \ne 4$ profiles in the complete list before applying Lemma 24.1 and Theorem 5.
  2. **Verify all enumeration bounds in the 508 list:** Confirm rigorous all-root proofs (not heuristic caps) for any upper bounds imposed on $cp_2, cp_3, cp_{\ge 4}, e, \operatorname{lam}_2$, and $f_x(i) \le 3$, and audit `gen27` (especially around the `(3,1,3,2)` bug caught by Proposition 4) to ensure no valid profile was falsely discarded.
  3. **Scope reminder:** All results assume $G$ is $6$-regular ($n = 433$). Non-regular graphs with $\Delta = 6$, $|E| = 1299$, girth $6$ ($n > 433$) are outside this proof's scope.
