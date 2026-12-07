> **ERRATUM (round 37):** see `ERRATUM_35.md`. Theorem 5 Step 1 overstates the hand kills, and the complete-list hypothesis of Theorem 5 is not met by the upstream list. `notes/CLOSURE_1299.md` is the version of record.

# Round 35 Response: Complete Elimination of All 41 Residual Profiles

**Summary.** The results proved below eliminate **all 41 profiles** in `RESIDUAL_35.txt`:
- **21 profiles are killed at a single root** (hence in all mixtures):
  - **Theorem 1** (Part A, extending Round 29's Theorem 1 to $m = 5$): kills **Lines 10, 11, 14, 15, 16, 17, 18, 20**.
  - **Theorem 2** (Part A, `(3,5,5)` single-root theorem): kills **Lines 12, 13, 21, 22, 23, 24**.
  - **Theorem 3** (extending Theorem 1 to $e = 1$): kills all four $e = 1$ profiles, **Lines 25, 26, 27, 28**.
  - **Proposition 4** (Part B, `(3,1,3,2)` impossible when $cp_3 = 0$): kills **Lines 34, 36, 39**.
- **The remaining 20 profiles are killed together by Theorem 5** (Parts B & C, combining Theorems 3A and 3B with $n = 433 \not\equiv 0 \pmod 3$):
  - Once Lines 25–28 die, every root has $e(v) = 0$; by Theorem 3B ($\sum_{i=1}^6 e(u_i) = R(v)$), every root must have $R(v) = 0$, killing **Lines 1–9, 19, 29, 31, 32** (which includes both `(3,4,4)×6` profiles from Request (C)!).
  - On the 7 remaining profiles (**Lines 30, 33, 35, 37, 38, 40, 41**), Theorem 3B's $m_{u_i}(x) = 6 - m_v(x)$ gives $\sum_{i=1}^6 n_{m=4}(u_i) \ge 3 n_{m=2}(v)$, killing **Lines 33, 35, 37** immediately and forcing every neighbor of **Lines 38, 40, 41** to be **Line 30**. Theorem 3A then forces every Line-30 root to have exactly $3$ neighbors in $\{38, 40, 41\}$, yielding $3|V_1| = 6|V_2|$ and $433 = 3|V_2|$, contradiction.

Throughout, $G$ is a $6$-regular graph of girth $6$ on $n = 433$ vertices with $L(G)^4$ complete and $N_5(v) = \emptyset$ at every root $v$. Notation is identical to `BRIEF_29`, `ANSWER_29`, and `BRIEF_35`.

---

## Part (A): Extending Theorem 1 to $w > 4$ Types (Theorems 1 and 2)

### Where $w \le 4$ entered Round 29's Theorem 1

At a root $v$ with $cp_{\ge 2}(v) = e(v) = 0$ (so $w_v(x) = m_v(x)$ for all $x \in N_4(v)$), containing a `(2,4,4)` vertex $x_0$ with $S(x_0) = \{1,2\}$ and $N_3$-neighbors $y_1, y_2, y_3, y_4$, the hypothesis $m_v(x) \le 4$ entered Round 29's Theorem 1 in **exactly two places**:
1. **Step 1 ($D_i(x_0)$ for $i \in \{3,4,5,6\}$):** By the clique rule $S(x_0) \cup S(x') = [6]$, any $x' \in N(x_0) \cap N_4(v)$ satisfies $k_v(x') \ge 4$. When $m_v(x) \le 5$, the only possible types for $x'$ are `(4,4,4)` ($\Delta = 0$), `(5,5,5)` ($\Delta = 0$), and `(4,5,5)` ($\Delta = 1$, $N_4$-degree $1$); type `(3,5,5)` has $k = 3 < 4$ and **cannot** be adjacent to $x_0$. Thus $d_0 := \sum_{i=3}^6 D_i(x_0)$ equals the number of `(4,5,5)` vertices adjacent to $x_0$, so $d_0 \le \min(2, n_{455})$.
2. **Step 3 (upper bound on $\sum_{i \ne j_r} F_i(y_r)$):** Each $x \in A_r := (N(y_r) \cap N_4(v)) \setminus \{x_0\}$ with $m_v(x) = 5$ contributes $m_v(x) - f_x(j_r) \le 4$ instead of $\le 3$ (a gain of $+1$ over $m = 4$, or $+2$ over $m = 3$). Crucially, any `(4,5,5)` vertex contributing to $d_0$ is adjacent to $x_0$ and therefore **cannot** belong to $A := \bigsqcup_{r=1}^4 A_r$ (by girth $\ge 4$, no $C_3$ $x_0 - y_r - x' - x_0$).

Tracking both effects exactly yields Theorem 1.

---

### Theorem 1 (Single-root elimination of `(2,4,4)` with $m = 5$ types)

**Hypotheses.** Let $v$ be a root with $cp_{\ge 2}(v) = e(v) = 0$, $N_5(v) = \emptyset$, and $m_v(x) \le 5$ for every $x \in N_4(v)$. Suppose $N_4(v)$ contains a vertex $x_0$ of type `(2,4,4)`. Set $n_4 := |\{x \in N_4(v) : m_v(x) = 4\}|$, $n_5 := |\{x \in N_4(v) : m_v(x) = 5\}|$, and $n_{455} := |\{x \in N_4(v) : \operatorname{type}_v(x) = (4,5,5,0)\}|$.

**Conclusions.**
1. *(General bound):* Letting $d_0 := \sum_{i \notin S(x_0)} D_i(x_0) \le \min(2, n_{455})$, we have
   $$n_4 + 2 n_5 \;\ge\; 17 - 2 d_0.$$
   In particular, if $n_{455} = 0$ (so $d_0 = 0$), then $n_4 + 2 n_5 \ge 17$; and if in addition $n_5 = 1$, then
   $$\sum_{x' \in N_4(v) \setminus \{x_0\}} (6 - m_v(x'))\Delta(x') \;\ge\; 12.$$
2. *(The $n_5 = n_{455} = 1$, $n_4 = 14$ case):* If $n_5 = n_{455} = 1$ (with unique `(4,5,5)` vertex $x_5$) and $n_4 = 14$, then necessarily $x_5 \sim x_0$ (so $d_0 = 1$) and
   $$\sum_{x' \in N_4(v) \setminus \{x_0, x_5\}} (6 - m_v(x'))\Delta(x') \;\ge\; 14.$$

### Proof of Theorem 1

WLOG $S(x_0) = \{1, 2\}$, so $f_{x_0}(1) + f_{x_0}(2) = 4$. Let $N(x_0) \cap N_3(v) = \{y_1, y_2, y_3, y_4\}$, with $y_r \in N_3^{(j_r)}$ ($j_r \in \{1,2\}$) and $j_r' \in \{1,2\} \setminus \{j_r\}$. Since $cp_{\ge 2}(v) = e(v) = 0$, each $A_r := (N(y_r) \cap N_4(v)) \setminus \{x_0\}$ has size $4$. By girth $6$ ($C_4$-freeness), $A_1, A_2, A_3, A_4$ are pairwise disjoint and do not contain $x_0$ (if $x \in A_r \cap A_s$ for $r \ne s$, then $x_0 - y_r - x - y_s - x_0$ is a $C_4$). By girth $6$ ($C_3$-freeness), no vertex in $A := \bigsqcup_{r=1}^4 A_r$ is adjacent to $x_0$ (else $x_0 - y_r - x - x_0$ is a $C_3$).

**Step 1: $d_0$ equals the number of `(4,5,5)` neighbors of $x_0$ in $N_4(v)$.**
Let $x' \in N(x_0) \cap N_4(v)$ ($|N(x_0) \cap N_4(v)| = 6 - 4 = 2$). By the clique rule $S(x_0) \cup S(x') = [6]$, we have $\{3,4,5,6\} \subseteq S(x')$, so $k_v(x') \ge 4$. Since $w_v(x') = m_v(x') \le 5$, the only possible types for $x'$ are `(4,4,4)` ($\Delta = 0$), `(5,5,5)` ($\Delta = 0$), and `(4,5,5)` ($\Delta = 1$, with $S(x') = \{3,4,5,6\}$ and unique doubled branch in $\{3,4,5,6\}$). Hence each `(4,5,5)` neighbor of $x_0$ contributes $1$ to $d_0 = \sum_{i=3}^6 D_i(x_0)$, and every other $N_4$-neighbor contributes $0$. Thus $d_0 \le \min(2, n_{455})$.

**Step 2: Local count at each $y_r$ and proof of Conclusion 1.**
Fix $r \in \{1,2,3,4\}$. Let $a_m(r) := |\{x \in A_r : m_v(x) = m\}|$.
- *Lower bound:* Since $\beta_i(y_r) = 0$ ($cp_{\ge 2} = 0$) and $m_v(x_0) = 4$, applying $(\star')$ to $(x_0, y_r, i)$ for $i \in \{3,4,5,6\}$ gives $F_i(y_r) \ge 3 - D_i(x_0)$. Also $F_{j_r'}(y_r) \ge f_{x_0}(j_r')$. Summing over all $i \in [6] \setminus \{j_r\}$:
  $$\sum_{i \ne j_r} F_i(y_r) \;\ge\; f_{x_0}(j_r') + 12 - d_0. \tag{1}$$
- *Upper bound:* $x_0$ contributes $4 - f_{x_0}(j_r) = f_{x_0}(j_r')$. Each $x \in A_r$ has $f_x(j_r) \ge 1$, so it contributes $m_v(x) - f_x(j_r) \le m_v(x) - 1$: at most $2$ if $m_v(x) \le 3$, at most $3$ if $m_v(x) = 4$, and at most $4$ if $m_v(x) = 5$. Since $|A_r| = 4$:
  $$\sum_{i \ne j_r} F_i(y_r) \;\le\; f_{x_0}(j_r') + 2(4) + a_4(r) + 2 a_5(r) = f_{x_0}(j_r') + 8 + a_4(r) + 2 a_5(r). \tag{2}$$

Comparing (1) and (2) gives
$$a_4(r) + 2 a_5(r) \;\ge\; 4 - d_0 \qquad (r = 1, 2, 3, 4). \tag{3}$$
Let $a_4(A) := \sum_{r=1}^4 a_4(r)$ and $a_5(A) := \sum_{r=1}^4 a_5(r)$. Because $A_1, A_2, A_3, A_4$ are pairwise disjoint and avoid $x_0$, we have $a_4(A) \le n_4 - 1$. Because the $d_0$ neighbors of $x_0$ of type `(4,5,5)` are adjacent to $x_0$, they cannot lie in $A$ (by $C_3$-freeness), so $a_5(A) \le n_5 - d_0$. Summing (3) over $r = 1,2,3,4$:
$$(n_4 - 1) + 2(n_5 - d_0) \;\ge\; a_4(A) + 2 a_5(A) \;\ge\; 16 - 4 d_0 \implies n_4 + 2 n_5 \;\ge\; 17 - 2 d_0.$$

Now suppose $n_{455} = 0$ (so $d_0 = 0$) and $n_5 = 1$. Since $A_1, A_2, A_3, A_4$ are pairwise disjoint, the unique $m = 5$ vertex lies in at most one $A_r$, so at least three indices $r \in \{1,2,3,4\}$ satisfy $a_5(r) = 0$. For each such $r$, (1) and (2) give $f_{x_0}(j_r') + 12 \le \sum_{i \ne j_r} F_i(y_r) \le f_{x_0}(j_r') + 8 + a_4(r) \le f_{x_0}(j_r') + 12$, forcing equality everywhere: $a_4(r) = 4$ and $F_{j_r'}(y_r) = f_{x_0}(j_r')$, so every $x \in A_r$ has $m_v(x) = 4$ and misses branch $j_r'$. Applying $(\star')$ to $(x, y_r, j_r')$ gives $D_{j_r'}(x) \ge 3 - f_{x_0}(j_r')$ for all $4$ vertices $x \in A_r$.
- If $\{f_{x_0}(1), f_{x_0}(2)\} = \{2, 2\}$, each of the $\ge 3$ clean sets $A_r$ contributes $\ge 4(3-2) = 4$ to $\sum_{x \in A} (D_1(x) + D_2(x))$, giving total $\ge 12$.
- If $\{f_{x_0}(1), f_{x_0}(2)\} = \{3, 1\}$, at least $2$ of the $\ge 3$ clean sets $A_r$ lie in the $f = 3$ branch (so $f_{x_0}(j_r') = 1$), contributing $\ge 2 \cdot 4(3-1) = 16 \ge 12$.

Since no $x \in A$ is adjacent to $x_0$, each $x' \in N_4(v) \setminus \{x_0\}$ appears at most $6 - m_v(x')$ times in $\sum_{x \in A} (D_1(x) + D_2(x))$, proving $\sum_{x' \in N_4(v) \setminus \{x_0\}} (6 - m_v(x'))\Delta(x') \ge 12$.

**Step 3: Proof of Conclusion 2 ($n_5 = n_{455} = 1$, $n_4 = 14$).**
If $d_0 = 0$, Conclusion 1 gives $14 + 2(1) = 16 \ge 17$, contradiction. Thus $d_0 = 1$, meaning the unique `(4,5,5)` vertex $x_5$ is adjacent to $x_0$. WLOG its unique doubled branch is $3 \in \{3,4,5,6\}$, so $D_3(x_0) = 1$ and $D_4(x_0) = D_5(x_0) = D_6(x_0) = 0$. Note:
- By $C_3$-freeness, $x_5 \notin A$, so $a_5(r) = 0$ for all $r \in \{1,2,3,4\}$.
- Since $x_5$ has $N_4$-degree $6 - 5 = 1$, its *only* $N_4$-neighbor is $x_0$; hence $x_5$ has no neighbor in $A$ and contributes $0$ to $D_i(x)$ for all $x \in A$.

From (3) with $a_5(r) = 0$ and $d_0 = 1$, we have $a_4(r) \ge 3$ for all $r \in \{1,2,3,4\}$. Since $\sum_{r=1}^4 a_4(r) \le n_4 - 1 = 13$, at least three indices $r$ have $a_4(r) = 3$, and at most one has $a_4(r) = 4$. Write $S_r := \sum_{x \in A_r} (D_{j_r'}(x) + D_3(x))$.
- **When $a_4(r) = 3$:** If the fourth vertex in $A_r$ had $m_v = 2$, then $\sum_{i \ne j_r} F_i(y_r) \le f_{x_0}(j_r') + 3(3) + 1(1) = f_{x_0}(j_r') + 10 < f_{x_0}(j_r') + 11$, contradicting (1). Thus the fourth vertex has $m_v = 3$, and (1)–(2) hold with exact equality: $F_{j_r'}(y_r) = f_{x_0}(j_r')$, $F_3(y_r) = 2$, and $F_4(y_r) = F_5(y_r) = F_6(y_r) = 3$. Hence all $4$ vertices in $A_r$ miss $j_r'$, and at most $2$ vertices in $A_r$ contain branch $3$ (so at least $3 - 2 = 1$ of the three $m = 4$ vertices in $A_r$ misses branch $3$, needing $D_3 \ge 3 - 2 = 1$ by $(\star')$). Applying $(\star')$ on branch $j_r'$ as well:
  - if $f_{x_0}(j_r') = 2$: $S_r \ge 3(3 - 2) + 1 = 4$;
  - if $f_{x_0}(j_r') = 1$: $S_r \ge 3(3 - 1) + 1(2 - 1) + 1 = 8$.
- **When $a_4(r) = 4$:** By (1)–(2), $F_{j_r'}(y_r) + F_3(y_r) \le (f_{x_0}(j_r') + 12) - 9 = f_{x_0}(j_r') + 3$, with $F_{j_r'}(y_r) \ge f_{x_0}(j_r')$ and $F_3(y_r) \ge 2$.
  - If $f_{x_0}(j_r') = 2$: either $F_{j_r'} = 2$ (all $4$ vertices of $m=4$ miss $j_r'$, giving $\sum D_{j_r'} \ge 4$), or $F_{j_r'} = 3$ and $F_3 = 2$ (at least $4 - 2 = 2$ vertices of $m=4$ miss $3$, giving $\sum D_3 \ge 2$). In both cases $S_r \ge 2$.
  - If $f_{x_0}(j_r') = 1$: either $F_{j_r'} = 1$ (all $4$ of $m=4$ miss $j_r'$, giving $\sum D_{j_r'} \ge 8$), or $F_{j_r'} = 2$ and $F_3 = 2$ (at least $4 - 1 = 3$ of $m=4$ miss $j_r'$ and at least $4 - 2 = 2$ miss $3$, giving $S_r \ge 3 + 2 = 5$).

Summing $S_r$ over the pairwise disjoint sets $A_1, A_2, A_3, A_4$:
- If $\{f_{x_0}(1), f_{x_0}(2)\} = \{2, 2\}$: at least three $r$'s have $a_4(r) = 3$ ($S_r \ge 4$) and the fourth has $S_r \ge 2$, so $\sum_{r=1}^4 S_r \ge 3(4) + 2 = 14$.
- If $\{f_{x_0}(1), f_{x_0}(2)\} = \{3, 1\}$: among the three $r$'s with $f_{x_0}(j_r') = 1$, at least two have $a_4(r) = 3$ ($S_r \ge 8$) and the third has $S_r \ge 5$, so $\sum_{r=1}^4 S_r \ge 8 + 8 + 5 = 21 > 14$.

Since neither $x_0$ nor $x_5$ has any neighbor in $A$, every $x' \in N_4(v) \setminus \{x_0, x_5\}$ contributes at most $(6 - m_v(x'))(\delta_{x'}(1) + \delta_{x'}(2) + \delta_{x'}(3)) \le (6 - m_v(x'))\Delta(x')$ to $\sum_{r=1}^4 S_r$, yielding Conclusion 2. $\square$

**Profiles killed by Theorem 1 (8 lines of `RESIDUAL_35.txt`):**
- **Lines 14, 15, 17, 18**: $n_{455} = 0$, $n_4 = 14$, $n_5 = 1 \implies n_4 + 2n_5 = 16 < 17$.
- **Line 20**: $n_{455} = 0$, $n_5 = 1$, and $\sum_{x' \ne x_0} (6-m)\Delta = 1(2)(2) = 4 < 12$.
- **Lines 10, 11, 16**: $n_5 = n_{455} = 1$, $n_4 = 14$, and $\sum_{x' \notin \{x_0, x_5\}} (6-m)\Delta$ equals $9$ (Line 10), $7$ (Line 11), and $6$ (Line 16), all $< 14$.

---

### Theorem 2 (Single-root elimination of all `(3,5,5)` profiles in `RESIDUAL_35.txt`)

**Hypotheses.** Let $v$ be a root with $cp_{\ge 2}(v) = e(v) = 0$, $N_5(v) = \emptyset$, $m_v(x) \le 5$ for all $x \in N_4(v)$, and no `(2,4,4)` vertex. Suppose $N_4(v)$ contains a vertex $x_5$ of type `(3,5,5)`. Set $n_4 := |\{x \in N_4(v) : m_v(x) = 4\}|$ and $n_5 := |\{x \in N_4(v) : m_v(x) = 5\}|$.

**Conclusions.**
1. If $n_5 = 1$, then $n_4 \ge 16$.
2. If $n_5 = 2$ (both of type `(3,5,5)`), $n_{222} = 5$, $n_{444} \in \{10, 11\}$, $n_{344} = 13 - n_{444}$ (so $n_4 = 13$), and all remaining vertices are `(3,3,3)`, then no such root exists.

### Proof of Theorem 2

Let $N(x_5) \cap N_3(v) = \{y_1, \dots, y_5\}$ with $y_r \in N_3^{(j_r)}$, and set $A_r := (N(y_r) \cap N_4(v)) \setminus \{x_5\}$ ($|A_r| = 4$). By girth $6$, $A_1, \dots, A_5$ are pairwise disjoint ($C_4$-free), avoid $x_5$, and contain no $N_4$-neighbor of $x_5$ ($C_3$-free). Let $x_5'$ be the unique $N_4$-neighbor of $x_5$ ($6 - m_v(x_5) = 1$), and let $d_5 := \sum_{i \notin S(x_5)} D_i(x_5) \le \Delta(x_5')$.

For each $r \in \{1,\dots,5\}$:
- *Lower bound:* Applying $(\star')$ to $(x_5, y_r, i)$ for the three branches $i \notin S(x_5)$ (with $m_v(x_5) - 1 = 4$, $\beta_i = 0$) gives $\sum_{i \notin S(x_5)} F_i(y_r) \ge 12 - d_5$. Also $\sum_{i \in S(x_5) \setminus \{j_r\}} F_i(y_r) \ge \sum_{i \in S(x_5) \setminus \{j_r\}} f_{x_5}(i) = 5 - f_{x_5}(j_r)$.
- *Upper bound:* $x_5$ contributes $5 - f_{x_5}(j_r)$ to $\sum_{i \ne j_r} F_i(y_r)$, and $A_r$ contributes at most $2(4) + a_4(r) + 2 a_5(r) = 8 + a_4(r) + 2 a_5(r)$.

Cancelling $5 - f_{x_5}(j_r)$ gives
$$a_4(r) + 2 a_5(r) \;\ge\; 4 - d_5 \qquad (r = 1, 2, 3, 4, 5). \tag{4}$$

**Proof of Conclusion 1 ($n_5 = 1$).**
Here $a_5(r) = 0$ for all $r$. Since $k_v(x_5) = 3$, the clique rule forces $k_v(x_5') \ge 3$; since $n_5 = 1$, $m_v(x_5') \le 4$.
- If $d_5 = 0$: summing (4) over $r = 1, \dots, 5$ gives $n_4 \ge \sum_{r=1}^5 a_4(r) \ge 20 \ge 16$.
- If $d_5 \ge 1$: since $k_v(x_5') \ge 3$, $m_v(x_5') \le 4$, and $\Delta(x_5') \ge 1$, $x_5'$ must have type `(3,4,4)`, so $d_5 = \Delta(x_5') = 1$ and $m_v(x_5') = 4$. Because $x_5' \sim x_5$, $x_5' \notin \bigsqcup_{r=1}^5 A_r$ (no $C_3$), so $n_4 - 1 \ge \sum_{r=1}^5 a_4(r) \ge 5(4 - 1) = 15$, hence $n_4 \ge 16$.

**Proof of Conclusion 2.**
Let $x_5, x_5^*$ be the two `(3,5,5)` vertices, and $n_4 = 13$.
- If $d_5 = 0$: summing (4) gives $n_4 + 2(n_5 - 1) = 15 \ge 20$, contradiction.
- If $d_5 = 1$: as above $x_5'$ must be `(3,4,4)` and excluded from $A := \bigsqcup_{r=1}^5 A_r$, giving $(n_4 - 1) + 2(1) = 14 \ge 15$, contradiction.
- Hence $d_5 = 2$, which forces $\Delta(x_5') = 2$, so $x_5' = x_5^*$ (i.e. $x_5 \sim x_5^*$). By the clique rule, $S(x_5) \cap S(x_5^*) = \emptyset$ and $S(x_5) \cup S(x_5^*) = [6]$. By $C_3$-freeness, $x_5^* \notin A$, so $a_5(r) = 0$ and $a_4(r) \ge 4 - 2 = 2$ for all $r = 1,\dots,5$ (and symmetrically for $x_5^*$).

Now consider the $5$ vertices $V_2$ of type `(2,2,2)` and the $n_{444} = 10 + e_T$ ($e_T \in \{0,1\}$) vertices $V_4$ of type `(4,4,4)` (the only vertices with $k \ge 4$). By the clique rule, every $N_4$-edge of $V_2$ lands in $V_4$, and for each $2$-subset $T \subseteq [6]$ with $n_T := |\{x \in V_2 : S(x) = T\}| \ge 1$, the $4 n_T$ edges from $V_2(T)$ land in the disjoint class $V_4(\bar T) = \{x \in V_4 : S(x) = [6]\setminus T\}$. In the $C_4$-free bipartite graph between $V_2(T)$ (degree $4$) and $V_4(\bar T)$ (degree $\le 2$ into $V_2(T)$), letting $d_2, d_1$ count vertices of $V_4(\bar T)$ with degree $2, 1$ into $V_2(T)$, we have $2 d_2 + d_1 = 4 n_T$ and $d_2 \le \binom{n_T}{2}$ (by $C_4$-freeness), so
$$|V_4(\bar T)| \;\ge\; d_1 + d_2 = 4 n_T - d_2 \;\ge\; \max\!\Big(2 n_T,\; 4 n_T - \binom{n_T}{2}\Big) =: f(n_T),$$
where $f(1)=4$, $f(2)=7$, $f(3)=9$, $f(4)=10$, $f(5)=10$. Every partition of $5$ into $\ge 2$ parts has $\sum f(n_T) \ge 14 > 11 \ge |V_4|$. Therefore all $5$ vertices of $V_2$ share a single $2$-subset $T = \{1, 2\}$, and $|V_4(\bar T)| \ge 10$, leaving **at most $e_T = n_{444} - 10$** vertices of $V_4$ outside $V_4(\{3,4,5,6\})$. Note that in both cases $n_{344} + e_T = (13 - n_{444}) + (n_{444} - 10) = 3$.

- *Subcase (i): $T = \{1,2\} \subseteq S(x_5)$* (or $\subseteq S(x_5^*)$, symmetrically). Then $x_5$ has $f_{x_5}(1) + f_{x_5}(2) \ge 2$ neighbors in $N_3^{(1)} \cup N_3^{(2)}$, say $y_1, y_2$. Every $m = 4$ vertex in $A_1 \sqcup A_2$ contains branch $1$ or $2$, so it cannot lie in $V_4(\{3,4,5,6\})$ and must be either a `(3,4,4)` vertex or one of the $e_T$ remaining `(4,4,4)` vertices. Thus $3 = n_{344} + e_T \ge a_4(1) + a_4(2) \ge 2 + 2 = 4$, contradiction.
- *Subcase (ii): $|S(x_5) \cap T| = |S(x_5^*) \cap T| = 1$*, WLOG $1 \in S(x_5)$ and $2 \in S(x_5^*)$. If $f_{x_5}(1) \ge 2$, the same argument on two neighbors $y_1, y_2 \in N(x_5) \cap N_3^{(1)}$ gives $3 = n_{344} + e_T \ge 4$, contradiction. Hence $f_{x_5}(1) = 1$, and symmetrically $f_{x_5^*}(2) = 1$.

  Because $f_{x_5^*}(2) = 1$, we have $\delta_{x_5^*}(2) = 0$, so **$D_2(x_5) = 0$**! Let $y_1 \in N(x_5) \cap N_3^{(1)}$ and $y_2, y_3, y_4, y_5$ be the four neighbors of $x_5$ in branches $S(x_5) \setminus \{1\} \subseteq \{3,4,5,6\}$. For each $r \in \{2,3,4,5\}$, applying $(\star')$ to $(x_5, y_r, 2)$ with $D_2(x_5) = 0$ gives
  $$F_2(y_r) \;\ge\; 4 \qquad (r = 2, 3, 4, 5).$$
  Fix $r \in \{2,3,4,5\}$. In $A_r$, there are no `(2,2,2)` vertices (every vertex in $V_2$ has $S = \{1,2\}$, disjoint from $j_r \in \{3,4,5,6\}$) and no `(3,5,5)` vertices ($x_5^* \notin A$). Let $q_r := |A_r \cap V_4(\{3,4,5,6\})|$, $u_r := |A_r \cap (V_4 \setminus V_4(\{3,4,5,6\}))|$, and $w_r := |A_r \cap W|$ (where $W$ is the set of `(3,4,4)` vertices); the remaining $4 - q_r - u_r - w_r$ vertices of $A_r$ are `(3,3,3)`. Since $x_5$ and every vertex in $V_4(\{3,4,5,6\})$ contribute $0$ to $F_2(y_r)$, every `(3,3,3)` and every vertex in $V_4 \setminus V_4(\{3,4,5,6\})$ contributes at most $1$, and every `(3,4,4)` vertex contributes at most $2$:
  $$4 \;\le\; F_2(y_r) \;\le\; (4 - q_r - u_r - w_r) + u_r + 2 w_r = 4 - q_r + w_r \implies w_r \ge q_r.$$
  Combined with $q_r + u_r + w_r = a_4(r) \ge 2$, this gives $2 w_r + u_r \ge 2$; since $w_r, u_r \in \mathbb{Z}_{\ge 0}$, we obtain $w_r + u_r \ge 1$ for each $r \in \{2,3,4,5\}$. Meanwhile, at $y_1 \in N_3^{(1)}$, $q_1 = 0$, so $w_1 + u_1 = a_4(1) \ge 2$. Summing over the pairwise disjoint sets $A_1, \dots, A_5$:
  $$3 = n_{344} + e_T \;\ge\; \sum_{r=1}^5 (w_r + u_r) \;\ge\; 2 + 1 + 1 + 1 + 1 = 6,$$
  contradiction. $\square$

**Profiles killed by Theorem 2 (6 lines of `RESIDUAL_35.txt`):**
- **Lines 12, 13, 21, 22**: $n_5 = 1$ with `(3,5,5)` and $n_4 \in \{14, 15\} < 16$.
- **Lines 23, 24**: killed directly by Conclusion 2.

---

## Theorem 3 (Single-root elimination of all four $e = 1$ profiles, Lines 25–28)

### Lemma 3a (Branch-Coverage for $cp_{\ge 2} = 0$, $e = 1$)

**Hypotheses.** Let $v$ be a root with $cp_{\ge 2}(v) = 0$, $e(v) = 1$, and $N_5(v) = \emptyset$. Let $y^* y^{**}$ be the unique lateral edge in $N_3(v)$, with unique $N_2$-parents $z^* \in N_2^{(b^*)}$ and $z^{**} \in N_2^{(b^{**})}$. Then $b^* \ne b^{**}$ (by girth $6$: $b^* = b^{**}$ gives a $C_3$ if $z^* = z^{**}$ or a $C_5$ if $z^* \ne z^{**}$). For any $x \in N_4(v)$ and $i \in [6]$, define $\varepsilon_i(x) \in \{0, 1\}$ by $\varepsilon_i(x) = 1$ iff $(x \sim y^* \text{ and } i = b^{**})$ or $(x \sim y^{**} \text{ and } i = b^*)$, and $\varepsilon_i(x) = 0$ otherwise.

**Conclusion.** For every $x \in N_4(v)$, $y \in N(x) \cap N_3(v)$, and $i \in [6] \setminus S(x)$ such that $(y, i) \notin \{(y^*, b^{**}),\, (y^{**}, b^*)\}$:
$$F_i(y) + D_i(x) + \varepsilon_i(x) \;\ge\; m_v(x) - 1. \tag{$\star_{e=1}$}$$

*Proof.* Apply $L(G)^4$ to $u_i z$ vs $xy$ for each of the $5$ vertices $z \in N_2^{(i)}$: $\min(d(u_i, x), d(u_i, y), d(z, x), d(z, y)) \le 3$.
1. $d(u_i, x) \ge 4$ since $i \notin S(x)$.
2. $d(u_i, y) \ge 4$: $d(u_i, y) = 2$ would imply $i \in S(x)$, and $d(u_i, y) = 3$ via $u_i - a - b - y$ forces $a \in N_2^{(i)}$, $b \in N_3^{(a)}$, and $by \in E(N_3(v))$, hence $(y, i) \in \{(y^*, b^{**}), (y^{**}, b^*)\}$, excluded by hypothesis.
3. For $d(z, x) \le 3$: $d(z, x) = 2$ would give $d(u_i, x) \le 3$, so $d(z, x) = 3$ via $z - w_1 - w_2 - x$ with $w_1 \in N_3^{(z)}$. Since $cp_{\ge 2}(v) = 0$, $w_2 \in N_3(v) \cup N_4(v)$. Paths with $w_2 \in N_4(v)$ hit at most $(6 - m_v(x)) + D_i(x)$ vertices $z \in N_2^{(i)}$ (as in $(\star')$). A path with $w_2 \in N_3(v)$ requires $w_1 w_2 = y^* y^{**}$ and $w_2 \in N(x) \cap N_3(v)$, which occurs only for the single vertex $z = z^{**}$ (if $x \sim y^*, i = b^{**}$) or $z = z^*$ (if $x \sim y^{**}, i = b^*$), hitting at most $\varepsilon_i(x)$ vertices $z \in N_2^{(i)}$ (note $x$ cannot be adjacent to both $y^*$ and $y^{**}$ by $C_3$-freeness).
4. For $d(z, y) \le 3$: $d(z, y) = 1$ gives $i \in S(x)$; $d(z, y) = 2$ via $z - w - y$ gives $w \in N_3^{(z)}$ and $wy \in E(N_3(v))$, excluded by $(y, i) \notin \{(y^*, b^{**}), (y^{**}, b^*)\}$; thus $d(z, y) = 3$ via $z - w_1 - w_2 - y$ with $w_1 \in N_3^{(z)}$. Here $w_2 \notin N_3(v)$ (else $w_1 w_2$ and $w_2 y$ would be two distinct edges in $E(N_3(v))$, since $w_1 \in N_3^{(z)}$ and $y \notin N_3^{(z)}$, contradicting $e(v) = 1$), and $w_2 \notin N_2(v)$ (since $cp_{\ge 2}(v) = 0$). Hence $w_2 \in N(y) \cap N_4(v)$, hitting at most $F_i(y)$ vertices $z \in N_2^{(i)}$.

Summing over the $5$ vertices $z \in N_2^{(i)}$ gives $(6 - m_v(x)) + D_i(x) + \varepsilon_i(x) + F_i(y) \ge 5$, i.e. $(\star_{e=1})$. $\square$

### Theorem 3 (Killing `(2,4,4)` at $cp_{\ge 2} = 0$, $e = 1$, $n_4 = 14$)

**Hypotheses.** Let $v$ be a root with $cp_{\ge 2}(v) = 0$, $e(v) = 1$, $N_5(v) = \emptyset$, $m_v(x) \le 4$ for all $x \in N_4(v)$, $n_4 = 14$, and suppose $N_4(v)$ contains a vertex $x_0$ of type `(2,4,4)`.

**Conclusion.** $\sum_{x' \in N_4(v) \setminus \{x_0\}} (6 - m_v(x'))\Delta(x') \ge 11$.

### Proof of Theorem 3

WLOG $S(x_0) = \{1,2\}$ and $N(x_0) \cap N_3(v) = \{y_1, y_2, y_3, y_4\}$. Since $m_v(x) \le 4$ for all $x$, every $N_4$-neighbor of $x_0$ has $k = m = 4$ (by the clique rule), so $D_i(x_0) = 0$ for all $i \in \{3,4,5,6\}$. Let $A_r := (N(y_r) \cap N_4(v)) \setminus \{x_0\}$; by girth $6$, $A_1, A_2, A_3, A_4$ are pairwise disjoint ($C_4$-free), avoid $x_0$, and contain no $N_4$-neighbor of $x_0$ ($C_3$-free).

**Case 1: $x_0$ is adjacent to neither $y^*$ nor $y^{**}$.**
Then for all $r \in \{1,2,3,4\}$, $|A_r| = 4$, $y_r \notin \{y^*, y^{**}\}$, and $\varepsilon_i(x_0) = 0$ for all $i \in \{3,4,5,6\}$. By $(\star_{e=1})$, $F_i(y_r) \ge 3$ for all $i \in \{3,4,5,6\}$, forcing $a_4(r) = 4$ for all $r$ and hence $n_4 \ge 1 + 16 = 17 > 14$, contradiction.

**Case 2: $x_0$ is adjacent to one of $\{y^*, y^{**}\}$.**
By $C_3$-freeness, $x_0$ cannot be adjacent to both; WLOG $y_4 = y^*$ with $b^* = 1$ (so $|A_4| = 3$, since $y^*$ has $1$ edge to $z^*$, $1$ to $y^{**}$, $1$ to $x_0$, and $3$ to $A_4$; while $|A_1| = |A_2| = |A_3| = 4$ and $y_1, y_2, y_3 \notin \{y^*, y^{**}\}$).

- *Subcase $b^{**} = 2$:* At $y_4 = y^*$, for every $i \in \{3,4,5,6\}$ we have $i \ne b^{**}$, so $(y^*, i) \ne (y^*, b^{**})$ and $\varepsilon_i(x_0) = 0$. By $(\star_{e=1})$, $F_i(y^*) \ge 3$ for all $i \in \{3,4,5,6\}$, giving $\sum_{i \ne 1} F_i(y^*) \ge f_{x_0}(2) + 12$, whereas $x_0$ plus the $3$ vertices of $A_4$ contribute at most $f_{x_0}(2) + 3(3) = f_{x_0}(2) + 9$, contradiction.

- *Subcase $b^{**} \in \{3,4,5,6\}$ (WLOG $b^{**} = 3$):*
  - **At $y_4 = y^*$ ($|A_4| = 3$):** For $i \in \{4,5,6\}$, $(y^*, i) \ne (y^*, 3)$ and $\varepsilon_i(x_0) = 0$, so $(\star_{e=1})$ gives $F_4, F_5, F_6 \ge 3$. Since $\sum_{i \ne 1} F_i(y^*) \le f_{x_0}(2) + 3(3) = f_{x_0}(2) + 9$, equality holds everywhere: $a_4(4) = 3$, $F_2(y^*) = f_{x_0}(2)$ (all $3$ vertices in $A_4$ miss branch $2$), and $F_3(y^*) = 0$. For each $x \in A_4$: $x \sim y^*$ implies $x \not\sim y^{**}$ (no $C_3$), so $\varepsilon_2(x) = 0$ and $(y^*, 2) \ne (y^*, 3)$; applying $(\star_{e=1})$ to $(x, y^*, 2)$ gives $D_2(x) \ge 3 - f_{x_0}(2)$. Hence $\sum_{x \in A_4} D_2(x) \ge 3(3 - f_{x_0}(2))$.
  - **At $y_r$ for $r \in \{1,2,3\}$ ($|A_r| = 4$):** Here $\varepsilon_3(x_0) = 1$ and $\varepsilon_4(x_0) = \varepsilon_5(x_0) = \varepsilon_6(x_0) = 0$, so $(\star_{e=1})$ gives $F_3(y_r) \ge 2$ and $F_4, F_5, F_6 \ge 3$, forcing $a_4(r) \ge 3$. Since $n_4 = 14$ and $\{x_0\} \cup A_4$ already uses $4$ vertices of $m = 4$, we have $\sum_{r=1}^3 a_4(r) \le 10$, so **at least two** of $r \in \{1,2,3\}$ satisfy $a_4(r) = 3$ and at most one satisfies $a_4(r) = 4$.
  - **Defect $\varepsilon_i(x)$ on $A_r$ ($r \in \{1,2,3\}$):** No $x \in A_r$ is adjacent to $y^*$ (else $x_0 - y^* - x - y_r - x_0$ is a $C_4$), so **$\varepsilon_3(x) = 0$ for all $x \in A_r$**. At most one $x \in A_r$ is adjacent to $y^{**}$ (two would form a $C_4$ with $y_r$ and $y^{**}$), and such a vertex has $\varepsilon_1(x) = 1$ and $\varepsilon_2(x) = 0$. Thus $\sum_{x \in A_r} \varepsilon_2(x) = 0$ and $\sum_{x \in A_r} \varepsilon_1(x) \le 1$.

  Set $S_r := \sum_{x \in A_r} (D_{j_r'}(x) + D_3(x))$ for $r \in \{1,2,3\}$. Exactly as in Theorem 1 (Step 3), using $\varepsilon_3(x) = 0$ everywhere, $\varepsilon_2(x) = 0$ when $j_r' = 2$, and $\sum_{x \in A_r} \varepsilon_1(x) \le 1$ when $j_r' = 1$:
  - If $y_r \in N_3^{(1)}$ ($j_r' = 2$, $\varepsilon_2 = \varepsilon_3 = 0$):
    - $a_4(r) = 3$: $S_r \ge 4$ if $f_{x_0}(2) = 2$, and $S_r \ge 8$ if $f_{x_0}(2) = 1$.
    - $a_4(r) = 4$: $S_r \ge 2$ if $f_{x_0}(2) = 2$, and $S_r \ge 5$ if $f_{x_0}(2) = 1$.
  - If $y_r \in N_3^{(2)}$ ($j_r' = 1$, $\sum \varepsilon_1 \le 1$, $\varepsilon_3 = 0$):
    - $a_4(r) = 3$ (so $F_1 = f_{x_0}(1)$ and $F_3 = 2$): the three $m = 4$ vertices miss $1$ (giving $\sum D_1 \ge 3(3 - f_{x_0}(1)) - 1$) and at least one misses $3$ (giving $\sum D_3 \ge 1$), so $S_r \ge 3$ if $f_{x_0}(1) = 2$, and $S_r \ge 6$ if $f_{x_0}(1) = 1$.
    - $a_4(r) = 4$ (so $F_1 + F_3 \le f_{x_0}(1) + 3$):
      - if $f_{x_0}(1) = 2$: either $F_1 = 2$ ($\sum D_1 \ge 4 - 1 = 3$) or $F_1 = 3, F_3 = 2$ ($\sum D_3 \ge 4 - 2 = 2$), so $S_r \ge 2$;
      - if $f_{x_0}(1) = 1$: either $F_1 = 1$ ($\sum D_1 \ge 8 - 1 = 7$) or $F_1 = 2, F_3 = 2$ ($\sum D_1 \ge 3 - 1 = 2$ and $\sum D_3 \ge 2$), so $S_r \ge 4$.

  Summing $\sum_{x \in A} (D_1(x) + D_2(x) + D_3(x))$ over the three possible distributions of $(f_{x_0}(1), f_{x_0}(2))$ (using that at most one of $r \in \{1,2,3\}$ has $a_4(r) = 4$):
  - $(2, 2)$ ($y_4, y_1 \in N_3^{(1)}$; $y_2, y_3 \in N_3^{(2)}$): total $\ge \min(3+2+3+3,\, 3+4+2+3) = 11$.
  - $(3, 1)$ ($y_4, y_1, y_2 \in N_3^{(1)}$; $y_3 \in N_3^{(2)}$): on $A_4 \cup A_1 \cup A_2$, total $\ge 6 + 8 + 5 = 19 \ge 11$.
  - $(1, 3)$ ($y_4 \in N_3^{(1)}$; $y_1, y_2, y_3 \in N_3^{(2)}$): on $A_1 \cup A_2 \cup A_3$, total $\ge 6 + 6 + 4 = 16 \ge 11$.

  Since no $x \in A$ is adjacent to $x_0$, $\sum_{x' \in N_4(v) \setminus \{x_0\}} (6 - m_v(x'))\Delta(x') \ge 11$. $\square$

**Profiles killed by Theorem 3 (all four $e = 1$ lines of `RESIDUAL_35.txt`):**
- **Lines 25, 26, 27, 28** all have $n_4 = 14$ and $\sum_{x' \ne x_0} (6-m)\Delta$ equal to $6, 8, 8, 8$ respectively—all $< 11$.

---

## Parts (B) & (C): Killing `(3,1,3,2)` and Closing All Remaining 20 Profiles

### Proposition 4 (Single-root impossibility of `(3,1,3,2)` when $cp_3 = 0$)

**Hypotheses.** Let $v$ be a root of a $C_4$-free graph with $cp_3(v) = 0$ and no $p \ge 4$ vertices in $N_3(v)$ (equivalently, $|N_3(v)| = 150 - cp_2(v)$).

**Conclusion.** No vertex $x \in N_4(v)$ can have $m_v(x) = 1$ and $w_v(x) = 3$. In particular, **Lines 34, 36, 39** of `RESIDUAL_35.txt` are impossible at a single root.

*Proof.* In any $C_4$-free graph, $w_v(x) = \sum_{y \in N(x) \cap N_3(v)} p(y)$. If $m_v(x) = |N(x) \cap N_3(v)| = 1$, then $N(x) \cap N_3(v) = \{y\}$ for a single vertex $y \in N_3(v)$, so $w_v(x) = p(y) \le 2 < 3$, contradiction. $\square$

---

### Theorem 5 (Global Closure of the Remaining 20 Profiles — Parts (B) and (C))

**Hypotheses.** Assume every vertex $v \in V(G)$ has its root profile in `RESIDUAL_35.txt` (where $G$ is a $6$-regular girth-$6$ graph on $n = 433$ vertices with $L(G)^4$ complete and $N_5 = \emptyset$).

**Conclusion.** No such graph $G$ exists.

### Proof of Theorem 5

**Step 1: Every root in $G$ has $e(v) = 0$.**
By Theorems 1, 2, 3 and Proposition 4, Lines 10–18, 20–28, 34, 36, and 39 of `RESIDUAL_35.txt` cannot occur at any root. In particular, all four $e = 1$ profiles (Lines 25–28) are eliminated, and every remaining profile in `RESIDUAL_35.txt` has $e(v) = 0$.

**Step 2: Every root in $G$ has $R(v) = 0$ (kills Lines 1–9, 19, 29, 31, 32).**
By Theorem 3B (Conclusion 2), at every root $v$ with $e(v) = 0$ and $N_5(v) = \emptyset$,
$$R(v) = \sum_{x \in N_4(v)} (6 - m_v(x))(k_v(x) - 3) = \sum_{i=1}^6 e(u_i).$$
By Step 1, $e(u_i) = 0$ for every $u_i \in N_1(v)$, so **$R(v) = 0$ at every root $v \in V(G)$**. Evaluating $R(v)$ directly on the remaining non-zero-$R$ lines eliminates:
- **Lines 1–9**: $R = 3, 6, 2, 9, 7, 5, 5, 3, 6$ (all $> 0$);
- **Line 19**: $R = 5(-4) + 11(2) = 2 > 0$;
- **Lines 29, 31, 32**: $R = 2, 4, 5$ (all $> 0$).

*(Note for Request (C): this eliminates both `(3,4,4)×6` profiles—Line 9 with $R = 6$ and Line 19 with $R = 2$—without needing a $|W| = 6$ case split.)*

Thus every vertex of $G$ has its root profile in the $7$-element set
$$\mathcal{S} = \{\text{Line } 30,\; \text{Line } 33,\; \text{Line } 35,\; \text{Line } 37,\; \text{Line } 38,\; \text{Line } 40,\; \text{Line } 41\}.$$

**Step 3: Neighbor-$m$ bound kills Lines 33, 35, 37.**
For any root $u$, let $n_{m=2}(u) := |\{x \in N_4(u) : m_u(x) = 2\}|$ and $n_{m=4}(u) := |\{x \in N_4(u) : m_u(x) = 4\}|$. Every profile in $\mathcal{S}$ has $e = 0$ and $k_v(x) = 3$ for all $x \in N_4(v)$, with:
- Line 30: $cp_2 = 1$, $n_{m=4} = 3$, $n_{m=2} = 0$;
- Lines 33, 35, 37: $cp_2 = 2$, $n_{m=4} \in \{1, 2\}$, $n_{m=2} \in \{8, 7, 7\}$;
- Lines 38, 40, 41: $cp_2 = 2$, $n_{m=4} = 0$, $n_{m=2} = 6$.

By Theorem 3B (Conclusion 3), at every root $v \in V(G)$ and every $u_i \in N_1(v)$, each $x \in D_i = \{x \in N_4(v) : i \notin S(x)\}$ belongs to $N_4(u_i)$ and satisfies $m_{u_i}(x) = 6 - m_v(x)$. Since every $x \in N_4(v)$ with $m_v(x) = 2$ has $k_v(x) = 3$, it misses exactly $6 - 3 = 3$ branches $i \in [6]$, contributing $+1$ to $n_{m=4}(u_i)$ in each of those $3$ branches. Summing over $i = 1, \dots, 6$ gives
$$\sum_{i=1}^6 n_{m=4}(u_i) \;\ge\; \sum_{i=1}^6 |\{x \in D_i : m_v(x) = 2\}| \;=\; 3\, n_{m=2}(v). \tag{5}$$
Because $n_{m=4}(u) \le 3$ for every $u \in \mathcal{S}$, the LHS of (5) is at most $6 \cdot 3 = 18$, forcing $n_{m=2}(v) \le 6$ at every root $v$. This eliminates **Lines 33 ($n_{m=2} = 8$), 35 ($n_{m=2} = 7$), and 37 ($n_{m=2} = 7$)**.

**Step 4: Double-counting edges between $cp_2 = 1$ and $cp_2 = 2$ forces $3 \mid 433$, contradiction.**
Every vertex of $G$ now lies in $\mathcal{S}' = \{\text{Line } 30,\; \text{Line } 38,\; \text{Line } 40,\; \text{Line } 41\}$. Partition $V(G) = V_1 \sqcup V_2$, where $V_1$ is the set of Line-30 roots ($c_6 = 1$, $n_{m=4} = 3$) and $V_2$ is the set of Lines 38, 40, 41 roots ($c_6 = 2$, $n_{m=4} = 0$, $n_{m=2} = 6$).
1. *Neighbors of $v \in V_2$:* By (5),
   $$18 = 3\, n_{m=2}(v) \;\le\; \sum_{u \in N_1(v)} n_{m=4}(u) \;=\; 3\, |N_1(v) \cap V_1| + 0\, |N_1(v) \cap V_2|,$$
   so $|N_1(v) \cap V_1| = 6$: **every neighbor of every $v \in V_2$ lies in $V_1$**. Hence $e(V_1, V_2) = 6 |V_2|$.
2. *Neighbors of $v \in V_1$ (Line 30):* At a Line-30 root, $e(v) = 0$ (so $P_2^{\text{same}}(v) = 0$) and $cp_2(v) = 1, cp_3(v) = 0$ (so $Q_2(v) = 0$). The seven non-clean vertices (`(3,3,4,1)×4` and `(3,4,4)×3`) each have $k = 3$ and $w = 4$, which uniquely forces their branch-multiplicity vector to be a permutation of $(2, 1, 1, 0, 0, 0)$, giving $\sum_{i=1}^6 \binom{f_x(i)}{2} = 1$ for each of the $7$ vertices (and $0$ for all $240$ `(3,3,3)` vertices). By Theorem 3A (`6-loc`):
   $$\sum_{u \in N_1(v)} c_6(u) \;=\; 2 c_6(v) + \sum_{x \in N_4(v)} \sum_{i=1}^6 \binom{f_x(i)}{2} + 0 + 0 \;=\; 2(1) + 7(1) = 9.$$
   Since $c_6(u) = 1$ for $u \in V_1$ and $c_6(u) = 2$ for $u \in V_2$, we have
   $$9 = |N_1(v) \cap V_1| + 2 |N_1(v) \cap V_2| = 6 + |N_1(v) \cap V_2|,$$
   so $|N_1(v) \cap V_2| = 3$ for every $v \in V_1$. Hence $e(V_1, V_2) = 3 |V_1|$.

Equating the two counts of $e(V_1, V_2)$ gives $3 |V_1| = 6 |V_2|$, i.e., $|V_1| = 2 |V_2|$. Therefore
$$433 = |V(G)| = |V_1| + |V_2| = 3 |V_2|,$$
contradicting $433 \equiv 1 \pmod 3$. $\square$

---

## Complete 41-Line Accounting for `RESIDUAL_35.txt`

| Lines | Family | Eliminated by | Scope |
|---|---|---|---|
| **1–9** | `cp=e=0, n222=3` (incl. `(3,4,4)×6`) | Theorem 5, Step 2 ($R \in \{2,3,5,6,7,9\} > 0$) | Global (after Thm 3) |
| **10, 11, 16** | `cp=e=0, n222=4, (2,4,4)+(4,5,5)` | Theorem 1, Conclusion 2 ($\sum(6-m)\Delta \in \{9,7,6\} < 14$) | Single root |
| **12, 13** | `cp=e=0, n222=4, (3,5,5)` | Theorem 2, Conclusion 1 ($n_4 = 14 < 16$) | Single root |
| **14, 15, 17, 18** | `cp=e=0, n222=4, (2,4,4)+(3,5,5)/(5,5,5)` | Theorem 1, Conclusion 1 ($n_4 + 2n_5 = 16 < 17$) | Single root |
| **19** | `cp=e=0, n222=5, (3,4,4)×6, (4,4,4)×11` | Theorem 5, Step 2 ($R = 2 > 0$) | Global (after Thm 3) |
| **20** | `cp=e=0, n222=5, (2,4,4)×2+(5,5,5)` | Theorem 1, Conclusion 1 ($\sum_{x'\ne x_0}(6-m)\Delta = 4 < 12$) | Single root |
| **21, 22** | `cp=e=0, n222=5, (3,5,5)×1` | Theorem 2, Conclusion 1 ($n_4 = 15 < 16$) | Single root |
| **23, 24** | `cp=e=0, n222=5, (3,5,5)×2` | Theorem 2, Conclusion 2 ($3 \ge 6$ contradiction) | Single root |
| **25–28** | `cp=0, e=1, n222=4, (2,4,4)` | Theorem 3 ($\sum_{x'\ne x_0}(6-m)\Delta \in \{6,8,8,8\} < 11$) | Single root |
| **29, 31, 32** | `cp2=1, e=0` with $R > 0$ (incl. P4) | Theorem 5, Step 2 ($R \in \{2,4,5\} > 0$) | Global (after Thm 3) |
| **34, 36, 39** | `cp2=2, cp3=0, (3,1,3,2)` | Proposition 4 ($m=1, w=3$ impossible when $cp_3 = 0$) | Single root |
| **33, 35, 37** | `cp2=2, e=0, n_{m=2} ∈ {7,8}` | Theorem 5, Step 3 ($3 n_{m=2} \in \{21,24\} > 18$) | Global |
| **30, 38, 40, 41** | `cp2=1` & `cp2=2` with $n_{m=2} = 6$ | Theorem 5, Step 4 ($3|V_1| = 6|V_2| \Rightarrow 3 \mid 433$) | Global |
