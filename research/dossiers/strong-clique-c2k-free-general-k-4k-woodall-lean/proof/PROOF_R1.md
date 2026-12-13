# Complete Line-by-Line Proof of the Lowered General-$k$ Strong-Clique Theorem (Route R1: `STRC6/kglow/PROOF_R1.md`)

- **Date:** 2026-11-30 (PST)
- **Status:** Complete, unconditional, self-contained paper proof (zero gaps; includes full self-contained proof of Woodall 1972 Theorem 4, Wall 1 Clique-Padded Woodall, Wall 2 NO-3T + Staircase, Linear-Gap Stability & Extremal Uniqueness at $f(k) + 1$, and the Zero-Woodall $k = 4, \Delta \ge 14$ fallback).
- **Upstream Baselines (Read-Only):** PR #220 (`STRC6/kgen/src/KGen/*.lean`: CCKP Lemma 4.3 `matchingNumber_le_two_k_sub_one`, Tutte–Berge `tutte_berge_exists`, `HamAvg.weighted_cycle_ham_avg`, `CycleInterp_Main.even_weight_cycle_interpolation`, `Sanity_HairyK.hairyKDelta_sharp`), PR #185 (`STRC6/ffam/`: lower-bound family $F_k$ disproving $\Delta = 2k - 2$), and `STRC6/ld10, ld8, ld7` ($k = 3$ pushdowns).
- **Numerical & PySAT Verification (`/tmp/kglplan/`):** Every identity and case inequality verified symbolically via SymPy and numerically over $k = 3, \dots, 200$; exhaustive small cases audited at $k = 3, 4, 5$ near $f(k)$ plus all $33$ non-complete $5$-vertex graphs ($k = 3, \Delta = 10$) and all $1{,}043$ non-complete $7$-vertex graphs ($k = 4, \Delta = 14$); Woodall's bound checked via PySAT CEGAR for $n = 3, \dots, 10$ and constructive Lemmas W2 and W4 tested on $856$ graphs and $1{,}484$ paths with $0$ failures.

---

## 1. Main Theorems, Exact Final Threshold $f(k)$, and Audit Corrections to `KGLOW.md`

### 1.1 Exact Final Threshold $f(k)$

For every integer $k \ge 3$, define the transparent integer threshold
$$
f(k) := \begin{cases}
4k - 2 & \text{if } 3 \le k \le 9, \\
\left\lfloor \dfrac{22k}{5} \right\rfloor - 4 & \text{if } k \ge 10.
\end{cases}
$$

Concrete values for small $k$:

| $k$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ | $11$ | $12$ | $15$ | $20$ | $50$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $f(k)$ | $10$ | $14$ | $18$ | $22$ | $26$ | $30$ | $34$ | $40$ | $44$ | $48$ | $62$ | $84$ | $216$ |
| $4k - 2$ | $10$ | $14$ | $18$ | $22$ | $26$ | $30$ | $34$ | $38$ | $42$ | $46$ | $58$ | $78$ | $198$ |
| $\max(4k - 2,\; \lfloor 22k/5 \rfloor - 4)$ | $10$ | $14$ | $18$ | $22$ | $26$ | $31$ | $35$ | $40$ | $44$ | $48$ | $62$ | $84$ | $216$ |
| PR #220 (`KGen`, $5k - 2$) | $13$ | $18$ | $23$ | $28$ | $33$ | $38$ | $43$ | $48$ | $53$ | $58$ | $73$ | $98$ | $248$ |

**Two Audit Corrections to `STRC6/kglow/KGLOW.md`:**
1. **Off-by-one discrepancy at $k \in \{8, 9\}$:** `KGLOW.md` (lines 90, 106–107, 368–369) claimed that $f_{\mathrm{KGLOW}}(k) := \max(4k - 2, \lfloor 22k/5 \rfloor - 4)$ equals $4k - 2$ for all $3 \le k \le 9$. In fact, $\lfloor 22 \cdot 8 / 5 \rfloor - 4 = 35 - 4 = 31 > 30 = 4(8) - 2$, and $\lfloor 22 \cdot 9 / 5 \rfloor - 4 = 39 - 4 = 35 > 34 = 4(9) - 2$. However, exhaustive verification and our symbolic sum-of-squares proof in Section 7 confirm that Route R1 **does** hold at exact $\Delta = 4k - 2$ for both $k = 8$ ($\Delta = 30$) and $k = 9$ ($\Delta = 34$), with stability at $4k - 1 \in \{31, 35\}$. Defining $f(k)$ piecewise as above strictly dominates $\max(4k - 2, \lfloor 22k/5 \rfloor - 4)$ (improving by $-1$ at $k = 8, 9$, identical for all other $k \ge 3$) and makes $\Delta \ge 4k - 2$ for $3 \le k \le 9$ an immediate specialization. Note also that for all $k \ge 3$:
   $$4k - 2 \le f(k) \le \max\!\left(4k - 2,\; \left\lfloor \frac{22k}{5} \right\rfloor - 4\right),$$
   and for every $k \ge 10$, since $\lfloor 22k/5 \rfloor \ge (22k - 4)/5$, we have $5 f(k) \ge 22k - 24$.
2. **Elimination of the `10(b + d + j) ≤ 11k` case split:** `KGLOW.md` (lines 105, 198–200) split the $b \ge 1$ branch of Staircase refutation on $m \ge 3 \land 10(b + d + j) \le 11k$ versus $m \le 2 \lor 10(b + d + j) > 11k$. Because $\max_{x \in [0, 2]} \frac{x(2 - x)}{2x + 1} = \frac{3 - \sqrt{5}}{2} \approx 0.381966 < 0.4 = \frac{2}{5}$, we prove symbolically in Section 7 that for **every** $k \ge 3$ and **every** $\Delta \ge f(k)$, the Hamiltonian-averaging branch $L > (d + b)(m - 1)$ succeeds for **every** $m \ge 3$ unconditionally (even with the coarse bound $T \le d$), and the edge-overflow branch is needed **only** when $m \le 2$ (where $n^*(n^* - 1) \le 2$). Furthermore, stability slack $\delta = \Delta - f(k)$ shifts $L$ by $+2\delta(b + j + d - 1) \ge 0$ whenever $b \ge 1$ or $d \ge 1$, eliminating separate stability arithmetic completely.

---

### 1.2 Main Theorems Proved in This Document

Throughout, $G = (V, E)$ is a finite simple undirected graph (no loops, no multiple edges). A simple cycle of length $\ell \ge 3$ in $G$ is a sequence of $\ell$ pairwise distinct vertices $(v_0, v_1, \dots, v_{\ell - 1})$ such that $v_i v_{(i+1)\bmod \ell} \in E(G)$ for all $i \in \{0, \dots, \ell - 1\}$. We say $G$ is **$C_{2k}$-free** if $G$ contains no simple cycle of length $2k$. A subset $C \subseteq E(G)$ is a **strong clique** (an induced-matching-free clique in $L(G)^2$, equivalently pairwise distance $\le 2$ in the line graph $L(G)$) if for every $e_1, e_2 \in C$, either $e_1$ and $e_2$ share an endpoint or there exists an edge $e' \in E(G)$ joining an endpoint of $e_1$ to an endpoint of $e_2$. Write $\omega'_2(G) := \max \{|C| : C \subseteq E(G) \text{ is a strong clique in } G\}$.

**Theorem R1 (Lowered General-$k$ Strong-Clique Bound, Unconditional).**
*For every integer $k \ge 3$ and every integer $\Delta \ge f(k)$, if $G = (V, E)$ is a finite simple $C_{2k}$-free graph with maximum degree $\Delta(G) \le \Delta$, then every strong clique $C \subseteq E(G)$ satisfies*
$$
|C| \le (2k - 1)(\Delta - k + 1).
$$

**Corollary R1a (Exact $4k - 2$ Bound for $3 \le k \le 9$).**
*For every integer $k \in \{3, 4, 5, 6, 7, 8, 9\}$ and every $\Delta \ge 4k - 2$, every finite simple $C_{2k}$-free graph $G$ with $\Delta(G) \le \Delta$ satisfies $\omega'_2(G) \le (2k - 1)(\Delta - k + 1)$.*

**Corollary R1b (Sharpness & Non-Vacuity).**
*For every $k \ge 3$ and every $\Delta \ge 2k - 1$ (in particular $\Delta \ge f(k)$), the hairy clique $H_{k, \Delta}$ (a $K_{2k - 1}$ core with $\Delta + 2 - 2k$ pendant leaves attached to each core vertex, on $(2k - 1)(\Delta + 3 - 2k)$ vertices) is $C_{2k}$-free, has $\Delta(H_{k, \Delta}) = \Delta$, and its entire edge set is a strong clique of size $(2k - 1)(\Delta - k + 1)$.* (Already proved for all $k \ge 3, \Delta \ge 2k - 1$ in `KGen.Sanity_HairyK.hairyKDelta_sharp`.)

**Theorem R1-Stab (Linear-Gap Stability & Exact Extremal Uniqueness at $\Delta \ge f(k) + 1$).**
*Let $k \ge 3$ and $\Delta \ge f(k) + 1$. Let $G = (V, E)$ be a finite simple $C_{2k}$-free graph with $\Delta(G) \le \Delta$, and let $C \subseteq E(G)$ be a strong clique in $G$.*
1. *(Linear-Gap Stability): If*
   $$|C| \ge (2k - 1)(\Delta - k + 1) - (\Delta - f(k)) + 1 = (2k - 2)\Delta - (2k - 1)(k - 1) + f(k) + 1,$$
   *then there exists a vertex subset $U \subseteq V$ such that:*
   - *(a) $|U| = 2k - 1$,*
   - *(b) $U$ induces a complete graph $K_{2k - 1}$ in $G$,*
   - *(c) every edge $e \in C$ has at least one endpoint in $U$,*
   - *(d) every vertex $w \in V \setminus U$ satisfies $|N_G(w) \cap U| \le 1$, and*
   - *(e) every vertex $u \in U$ satisfies $|\{w \in V \setminus U : uw \in C\}| \le \Delta - (2k - 2)$.*
2. *(Exact Extremal Uniqueness): If $|C| = (2k - 1)(\Delta - k + 1)$, then the spanning subgraph $(V, C)$ induced on its non-isolated vertices $\{v \in V : \exists w \in V,\; vw \in C\}$ is graph-isomorphic to $H_{k, \Delta}$.*

**Theorem R1-K4 (Zero-Woodall Unconditional $k = 4, \Delta \ge 14$ Corollary — M1 Fallback).**
*For every $\Delta \ge 14$, every finite simple $C_8$-free graph $G$ with $\Delta(G) \le \Delta$ satisfies $\omega'_2(G) \le 7(\Delta - 3)$ (and stability/uniqueness hold for $\Delta \ge 15$). This admits a self-contained proof independent of Woodall's theorem via pure-$\mathbb{N}$ $K_{4, 4}$-free Kővári–Sós–Turán double counting and an elementary $12$-line $P_7$-free edge bound (Section 9).*

---

### 1.3 Baseline Reduction: CCKP Lemma 4.3 and the Tutte–Berge Decomposition

Let $G = (V, E)$ be a finite simple $C_{2k}$-free graph ($k \ge 3$) with $\Delta(G) \le \Delta$, let $C \subseteq E(G)$ be a strong clique in $G$, and let $H := (V, C)$ be the spanning subgraph of $G$ with edge set $C$.

1. **Step 1 (Matching Number Bound — PR #220 `KGen.Defs.matchingNumber_le_two_k_sub_one`):**
   Because $G$ is $C_{2k}$-free ($k \ge 3$) and $C$ is a strong clique in $G$, every matching $M \subseteq C$ is an induced matching of $G$ whose edges are pairwise at line-graph distance $\le 2$, so by CCKP Lemma 4.3 (`KGen.CCKP43M.cckp_lemma43_card_le`), the matching number of $H$ satisfies
   $$\mu(H) \le 2k - 1.$$
2. **Step 2 (Tutte–Berge Barrier — PR #220 `KGen.UnifiedAccounting.tutte_berge_exists_strongClique`):**
   By the Tutte–Berge formula (`KGen.TutteBerge.tutte_berge_exists`), there exists a subset $U \subseteq V$ such that
   $$|U| + T = \mu(H) \le 2k - 1, \qquad \text{where } T := \sum_{K \in \operatorname{comp}(H - U)} \left\lfloor \frac{|V(K)|}{2} \right\rfloor.$$
   Moreover, every edge $e \in C$ disjoint from $U$ lies inside a unique connected component $K$ of $H - U$, so
   $$|E(H - U)| = \sum_{K \in \operatorname{comp}(H - U)} |E(K)|.$$

Every subsequent section takes this fixed triple $(G, C, U)$ with $H = (V, C)$, $|U| + T \le 2k - 1$, and splits exhaustively into three mutually exclusive and exhaustive integer cases:
- **Wall 1 (Large $T$):** $k - 1 \le T \le 2k - 1$ (Section 4, via Woodall's theorem proved in Section 2 and Clique-Padded Woodall proved in Section 3).
- **Strict-Deficit Small $T$:** $0 \le T \le k - 2$ and $|U| \le k - 1$ (Section 7.1).
- **Wall 2 (Small $T$, Large $|U|$):** $0 \le T \le k - 2$ and $k \le |U| \le 2k - 1$, setting $d := 2k - 1 - |U| \in \{0, 1, \dots, k - 1\}$ so that $T \le \min(d, k - 2) \le d$ (Sections 5, 6, 7).

---

## 2. Woodall (1972) Theorem 4: Published Statement and Complete Self-Contained Proof (Milestone M2)

### 2.1 Published Statement and Attribution Note

In local repository sources (`STRC6/kgen/KGEN.md` lines 109, 324; `STRC6/kglow/KGLOW.md` lines 93, 166), Woodall's theorem is cited as:
> **D. R. Woodall (1972), *"Sufficient conditions for circuits in graphs"*, Proc. London Math. Soc. (3) 24 (1972), 739–755, Theorem 4** (also presented in B. Bollobás, *Extremal Graph Theory*, Academic Press, 1978, Chapter III, §5, Theorem 5.4, building on J. A. Bondy, *"Pancyclic graphs I"*, J. Combin. Theory Ser. B 11 (1971), 80–84).

*Attribution disclosure:* Neither Woodall (1972) nor Bollobás (1978) is stored as a PDF in `STRC6/sources/`. From mathematical knowledge (and consistent with `KGEN.md` line 109 and our PySAT verification in Section 10), **Woodall (1972) Theorem 4** states:
> **Theorem (Woodall 1972, Theorem 4).** *Let $F$ be a finite simple graph on $n \ge 3$ vertices with $|E(F)| > \lfloor n^2 / 4 \rfloor$ (equivalently $|E(F)| \ge \lfloor n^2 / 4 \rfloor + 1$). Then for every integer $\ell$ satisfying*
> $$3 \le \ell \le \left\lfloor \frac{n + 3}{2} \right\rfloor,$$
> *$F$ contains a simple cycle (circuit) of length $\ell$.*

In particular, setting $\ell = 2k$ ($k \ge 3$): whenever $n \ge 4k - 3$, we have $\lfloor (n + 3)/2 \rfloor \ge \lfloor 4k/2 \rfloor = 2k \ge 3$, yielding the exact special case used in Route R1:

> **Corollary W0 (`WoodallThm4Prop k`).** *For every integer $k \ge 3$ and every finite simple $C_{2k}$-free graph $F$ on $n \ge 4k - 3$ vertices,*
> $$|E(F)| \le \left\lfloor \frac{n^2}{4} \right\rfloor.$$

*(Sharpness check: At $n = 4k - 3$, two cliques $K_{2k - 1}$ sharing one cut-vertex form a $C_{2k}$-free graph on $4k - 3$ vertices with $2\binom{2k - 1}{2} = 4k^2 - 6k + 2 = \lfloor (4k - 3)^2 / 4 \rfloor$ edges.)*

We now give a **100% self-contained, elementary proof** of the **full** Theorem (Woodall 1972, Theorem 4) — and hence Corollary W0 — in seven short lemmas (Lemmas W1–W7), using zero external graph theory theorems (no Menger's theorem, no Hopping Lemma, no Kopylov saturation). Every single lemma is constructive in terms of vertex lists and `Finset` counting.

---

### 2.2 Lemma W1: Bondy's Hamiltonian Pancyclicity Lemma (1971)

**Lemma W1.** *Let $F = (V, E)$ be a finite simple graph on $n \ge 3$ vertices that contains a Hamiltonian cycle $C_n$ and satisfies $|E(F)| > \lfloor n^2 / 4 \rfloor$. Then for every integer $\ell$ with $3 \le \ell \le n$, $F$ contains a simple cycle of length $\ell$.*

**Proof (by strong induction on $n \ge 3$).**
- **Base case $n = 3$:** The only integer $\ell$ with $3 \le \ell \le 3$ is $\ell = 3$, witnessed by the Hamiltonian cycle $C_3$ itself.
- **Inductive step ($n \ge 4$):** Label the vertices of $F$ along the Hamiltonian cycle as $(v_0, v_1, \dots, v_{n-1})$ with indices taken modulo $n$ (so $v_j v_{j+1} \in E$ for all $j \in \mathbb{Z}/n\mathbb{Z}$).
  - **Step 1 (Existence of a cycle of length $n - 1$):** Suppose for contradiction that $F$ contains no simple cycle of length $n - 1$. Fix any $j \in \mathbb{Z}/n\mathbb{Z}$, and define the index sets
    $$A_j := \{i \in \mathbb{Z}/n\mathbb{Z} : v_j v_i \in E\}, \qquad B_j := \{i \in \mathbb{Z}/n\mathbb{Z} : v_{j+2} v_i \in E\},$$
    so $|A_j| = \deg_F(v_j)$ and $|B_j| = \deg_F(v_{j+2})$. Define the shifted set $A_j + 1 := \{(i + 1) \bmod n : i \in A_j\}$, which has $|A_j + 1| = |A_j|$. We claim $(A_j + 1) \cap B_j = \emptyset$. Suppose instead $i \in A_j$ and $(i + 1) \bmod n \in B_j$. Because $F$ is loopless, $i \neq j$. Examine the four exhaustive positions of $i \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{j\}$:
    1. $i = j + 1$: then $i + 1 = j + 2 \notin B_j$ because $F$ is loopless ($v_{j+2} v_{j+2} \notin E$).
    2. $i = j + 2$: then $v_j v_{j+2} \in E$, so $(v_j, v_{j+2}, v_{j+3}, \dots, v_{j-1})$ is a simple cycle of length $n - 1 \ge 3$ (omitting only $v_{j+1}$), contradiction.
    3. $i = j - 1$: then $i + 1 = j \in B_j$ gives $v_{j+2} v_j \in E$, the exact same $C_{n-1}$ omitting $v_{j+1}$, contradiction.
    4. $i \notin \{j, j + 1, j + 2, j - 1\}$: write the indices cyclically so without loss of generality $j = 0$ and $3 \le i \le n - 2$. Since $v_0 v_i \in E$ and $v_2 v_{i+1} \in E$, consider the vertex list
       $$(v_0, v_i, v_{i-1}, \dots, v_2, v_{i+1}, v_{i+2}, \dots, v_{n-1}).$$
       The segments $\{0\}$, $\{2, \dots, i\}$, and $\{i + 1, \dots, n - 1\}$ are pairwise disjoint and have total size $1 + (i - 1) + (n - 1 - i) = n - 1 \ge 3$. Consecutive vertices are adjacent ($v_0 v_i \in E$, reversed cycle arc $v_i \dots v_2$, $v_2 v_{i+1} \in E$, forward cycle arc $v_{i+1} \dots v_{n-1}$, and closing cycle edge $v_{n-1} v_0 \in E$). This is a simple cycle of length $n - 1$, contradiction.

    Hence $(A_j + 1) \cap B_j = \emptyset$ inside $\mathbb{Z}/n\mathbb{Z}$, giving
    $$\deg_F(v_j) + \deg_F(v_{j+2}) = |A_j + 1| + |B_j| \le n \qquad \text{for every } j \in \mathbb{Z}/n\mathbb{Z}.$$
    Summing over all $j \in \mathbb{Z}/n\mathbb{Z}$ yields
    $$4|E(F)| = 2 \sum_{j=0}^{n-1} \deg_F(v_j) = \sum_{j=0}^{n-1} \bigl(\deg_F(v_j) + \deg_F(v_{j+2})\bigr) \le n^2,$$
    so $|E(F)| \le \lfloor n^2 / 4 \rfloor$, contradicting $|E(F)| > \lfloor n^2 / 4 \rfloor$. Therefore $F$ contains a simple cycle $C'$ of length $n - 1$.

  - **Step 2 (Case split on the omitted vertex $w$):** Let $w \in V$ be the unique vertex not on $C'$, and set $m := n - 1 \ge 3$.
    - **Case 2a: $\deg_F(w) \le \lfloor n / 2 \rfloor$.**
      Verify the integer identity $\lfloor n^2 / 4 \rfloor - \lfloor n / 2 \rfloor = \lfloor (n - 1)^2 / 4 \rfloor$ for all $n \ge 1$:
      - if $n = 2q$, $\lfloor (2q)^2/4 \rfloor - q = q^2 - q = \lfloor (4q^2 - 4q + 1)/4 \rfloor = \lfloor (2q - 1)^2 / 4 \rfloor$;
      - if $n = 2q + 1$, $\lfloor (4q^2 + 4q + 1)/4 \rfloor - q = (q^2 + q) - q = q^2 = \lfloor (2q)^2 / 4 \rfloor$.
      Hence the induced subgraph $F' := F - w$ on $n - 1 \ge 3$ vertices is Hamiltonian (via $C'$) and has
      $$|E(F')| = |E(F)| - \deg_F(w) > \left\lfloor \frac{n^2}{4} \right\rfloor - \left\lfloor \frac{n}{2} \right\rfloor = \left\lfloor \frac{(n - 1)^2}{4} \right\rfloor.$$
      By the induction hypothesis on $F'$, $F'$ (hence $F$) contains a simple cycle of length $\ell$ for every $3 \le \ell \le n - 1$. Together with $C_n$, $F$ contains $C_\ell$ for every $3 \le \ell \le n$.
    - **Case 2b: $\deg_F(w) \ge \lfloor n / 2 \rfloor + 1$.**
      Label $C' = (u_0, u_1, \dots, u_{m-1})$ with indices modulo $m = n - 1 \ge 3$, and let $S := \{i \in \mathbb{Z}/m\mathbb{Z} : w u_i \in E\}$. Since $V(C') = V \setminus \{w\}$, $|S| = \deg_F(w) \ge \lfloor (m + 1)/2 \rfloor + 1$. Observe that $2|S| > m$: if $m = 2q$, $2|S| \ge 2(q + 1) = m + 2 > m$; if $m = 2q + 1$, $2|S| \ge 2(q + 2) = m + 3 > m$.
      Now take any $\ell \in \{3, 4, \dots, n - 1\}$ (for $\ell = n$, $C_n$ already exists) and set $r := \ell - 2 \in \{1, 2, \dots, m - 2\}$. Consider the shifted set $S + r := \{(i + r) \bmod m : i \in S\} \subseteq \mathbb{Z}/m\mathbb{Z}$. Because $|S| + |S + r| = 2|S| > m = |\mathbb{Z}/m\mathbb{Z}|$, the pigeonhole principle gives an element $j \in S \cap (S + r)$, meaning $i := (j - r) \bmod m \in S$ and $(i + r) \bmod m = j \in S$.
      Consider the vertex list
      $$(w, u_i, u_{(i+1)\bmod m}, u_{(i+2)\bmod m}, \dots, u_{(i+r)\bmod m}).$$
      Since $1 \le r \le m - 2$, the $r + 1 \le m - 1 < m$ indices $i, i + 1, \dots, i + r \pmod m$ are pairwise distinct, and $w \notin V(C')$. Consecutive vertices are adjacent ($w u_i \in E$, cycle arc $u_i \dots u_{i+r}$ on $C'$, and closing edge $u_{i+r} w \in E$). This is a simple cycle of length $r + 2 = \ell$ in $F$. $\blacksquare$

---

### 2.3 Lemma W2: Exterior Low-Degree Lemma for Longest Cycles

**Lemma W2.** *Let $F = (V, E)$ be a finite simple graph on $n \ge 3$ vertices, and let $C$ be a simple cycle of maximum length $c$ in $F$. If $c < n$, then there exists a vertex $x \in R := V \setminus V(C)$ with $\deg_F(x) \le \lfloor n / 2 \rfloor$.*

**Proof.** Suppose for contradiction that every vertex $x \in R$ satisfies
$$\deg_F(x) \ge \left\lfloor \frac{n}{2} \right\rfloor + 1.$$
Since $c < n$, $R$ is nonempty. Choose a longest simple path $P = (w_1, w_2, \dots, w_p)$ in the induced subgraph $F[R]$, where $1 \le p \le |R| = n - c$. Label $C = (v_0, v_1, \dots, v_{c-1})$ with indices modulo $c \ge 3$. For any $x \in R$, write $d_R(x) := |N_F(x) \cap R|$ and $d_C(x) := |N_F(x) \cap V(C)|$, so $\deg_F(x) = d_R(x) + d_C(x)$.

- **Step 1 (Maximality of $P$ in $F[R]$):** Every $R$-neighbor of $w_1$ must lie in $\{w_2, \dots, w_p\}$ (otherwise prepending it to $P$ yields a simple path of $p + 1$ vertices in $F[R]$). Likewise, every $R$-neighbor of $w_p$ must lie in $\{w_1, \dots, w_{p-1}\}$. Hence
  $$d_R(w_1) \le p - 1 \qquad \text{and} \qquad d_R(w_p) \le p - 1.$$

- **Step 2 (Case $p = 1$):** Then $d_R(w_1) = 0$, so $d_C(w_1) = \deg_F(w_1) \ge \lfloor n / 2 \rfloor + 1$. Set $A := \{i \in \mathbb{Z}/c\mathbb{Z} : w_1 v_i \in E\}$, so $|A| = d_C(w_1)$. Since $c \le n - 1$ and $2(\lfloor n / 2 \rfloor + 1) \ge n + 1 > c$, we have $|A| + |A + 1| = 2|A| > c$. By pigeonhole, there exists $i \in \mathbb{Z}/c\mathbb{Z}$ such that both $i \in A$ and $(i + 1) \bmod c \in A$. Inserting $w_1$ between $v_i$ and $v_{i+1}$ yields the simple cycle $(v_0, \dots, v_i, w_1, v_{i+1}, \dots, v_{c-1})$ of length $c + 1 > c$, contradicting maximality of $C$.

- **Step 3 (Case $p \ge 2$: Bounding $|A|$ and $|B|$ from below):** Assume $p \ge 2$ (hence $n = c + |R| \ge 3 + 2 = 5$). Let
  $$A := \{i \in \mathbb{Z}/c\mathbb{Z} : w_1 v_i \in E\}, \qquad B := \{i \in \mathbb{Z}/c\mathbb{Z} : w_p v_i \in E\}.$$
  First observe that $c \ge d_R(w_1) + 1$: if $d_R(w_1) \le 1$ this holds since $c \ge 3$; if $d_R(w_1) \ge 2$, let $k_1 := \max \{t \in \{2, \dots, p\} : w_1 w_t \in E\}$. Since $N_F(w_1) \cap R \subseteq \{w_2, \dots, w_{k_1}\}$, we have $k_1 - 1 \ge d_R(w_1) \ge 2$, so $(w_1, w_2, \dots, w_{k_1})$ is a simple cycle in $F[R] \subseteq F$ of length $k_1 \ge d_R(w_1) + 1$; by maximality of $C$, $c \ge k_1 \ge d_R(w_1) + 1$.
  Next we claim $|A| \ge 2$. Suppose $|A| \le 1$. Then $d_R(w_1) = \deg_F(w_1) - |A| \ge \lfloor n / 2 \rfloor$. On the other hand, $d_R(w_1) \le |R| - 1 = n - c - 1$ (since $F$ is loopless and $w_1 \in R$). Adding $d_R(w_1) \le c - 1$ and $d_R(w_1) \le n - c - 1$ yields
  $$2\left\lfloor \frac{n}{2} \right\rfloor \le 2 d_R(w_1) \le n - 2,$$
  impossible since $2\lfloor n/2 \rfloor \ge n - 1$ for every integer $n \ge 0$. Thus $|A| \ge 2$.
  By the exact same argument on $w_p$ (reversing $P$: let $k_p := \min \{t \in \{1, \dots, p - 1\} : w_p w_t \in E\}$ so $(w_{k_p}, w_{k_p + 1}, \dots, w_p)$ is a cycle of length $p - k_p + 1 \ge d_R(w_p) + 1$, forcing $c \ge d_R(w_p) + 1$ and hence $2 d_R(w_p) \le n - 2$), we also obtain $|B| \ge 2$.

- **Step 4 (Lower bound on $|A| + |B|$):** Using $\deg_F(w_1) + \deg_F(w_p) \ge 2(\lfloor n/2 \rfloor + 1) \ge n + 1$, Step 1 ($d_R(w_1) + d_R(w_p) \le 2p - 2$), and $n = c + |R| \ge c + p$:
  $$|A| + |B| = \deg_F(w_1) + \deg_F(w_p) - d_R(w_1) - d_R(w_p) \ge (n + 1) - (2p - 2) = n + 3 - 2p \ge c + 3 - p.$$

- **Step 5 (Cyclic gap upper bound on $|A| + |B|$):** Let $S := A \cup B \subseteq \mathbb{Z}/c\mathbb{Z}$, and set
  $$q := |A \cap B|, \qquad a := |A \setminus B|, \qquad b := |B \setminus A|, \qquad s := |S| = q + a + b.$$
  Since $|A| \ge 2$ and $|B| \ge 2$, we have $s \ge 2$ and $|A| + |B| = 2q + a + b$. List the elements of $S$ in strictly increasing order $0 \le i_0 < i_1 < \dots < i_{s-1} < c$, and define the cyclic gaps $g_t := i_{t+1} - i_t$ for $0 \le t \le s - 2$ and $g_{s-1} := c + i_0 - i_{s-1}$. Then every $g_t \ge 1$ and $\sum_{t=0}^{s-1} g_t = c$. For each $t \in \{0, \dots, s - 1\}$, write $x := i_t \in S$ and $y := i_{(t+1)\bmod s} \in S$ (note $x \neq y$ since $s \ge 2$, and $1 \le g_t \le c - 1$):
  1. **Every gap satisfies $g_t \ge 2$:** If $g_t = 1$:
     - if $x, y \in A$, inserting $w_1$ between $v_x$ and $v_y$ yields a cycle of length $c + 1 > c$;
     - if $x, y \in B$, inserting $w_p$ between $v_x$ and $v_y$ yields a cycle of length $c + 1 > c$;
     - if $x \in A, y \in B$ (or $x \in B, y \in A$), replacing the edge $v_x v_y$ by $v_x - w_1 - \dots - w_p - v_y$ (or reversed $v_x - w_p - \dots - w_1 - v_y$) yields a cycle of length $c + p > c$.
     All cases contradict maximality of $C$, so $g_t \ge 2$.
  2. **Every cross-gap satisfies $g_t \ge p + 1$:** Suppose ($x \in A$ and $y \in B$) or ($x \in B$ and $y \in A$). Replace the clockwise arc of $C$ from $v_x$ to $v_y$ (which has $g_t$ edges) by the path $v_x - w_1 - w_2 - \dots - w_p - v_y$ (when $x \in A, y \in B$) or $v_x - w_p - w_{p-1} - \dots - w_1 - v_y$ (when $x \in B, y \in A$), which has $p + 1$ edges and $p$ internal vertices in $R$ disjoint from $V(C)$. Together with the complementary clockwise arc of $C$ from $v_y$ to $v_x$ (which has $c - g_t \ge 1$ edges), this forms a simple cycle of length $(c - g_t) + (p + 1) \ge 1 + 3 = 4 \ge 3$. By maximality of $C$, $c - g_t + p + 1 \le c$, hence $g_t \ge p + 1$.

  Now split exhaustively on $q = |A \cap B| \in \mathbb{N}$:
  - **Subcase 5a ($q = 0$):** Then $A$ and $B$ are disjoint and both nonempty ($a \ge 2, b \ge 2$), so $s = a + b \ge 4$. Around the cyclic sequence $(i_0, \dots, i_{s-1})$, membership in $A$ must change from $A$ to $B$ at some index $t_1$ and from $B$ to $A$ at some index $t_2 \neq t_1$. Both $g_{t_1} \ge p + 1$ and $g_{t_2} \ge p + 1$, while the other $s - 2$ gaps are $\ge 2$:
    $$c = \sum_{t=0}^{s-1} g_t \ge 2(p + 1) + 2(s - 2) = 2s + 2p - 2.$$
    Combining with Step 4 ($s = |A| + |B| \ge c + 3 - p$) gives $s \ge (2s + 2p - 2) + 3 - p = 2s + p + 1$, so $0 \ge s + p + 1 \ge 7$, contradiction.
  - **Subcase 5b ($q = 1$):** Since $|A| \ge 2$ and $|B| \ge 2$, we have $a \ge 1$ and $b \ge 1$, hence $s = 1 + a + b \ge 3$. Let $t_0$ be the unique index with $i_{t_0} \in A \cap B$, and let $t_0' := (t_0 - 1) \bmod s \neq t_0$ (as $s \ge 3$). Both $g_{t_0}$ (leaving $i_{t_0} \in A \cap B$ to $i_{(t_0+1)\bmod s} \in A \cup B$) and $g_{t_0'}$ (entering $i_{t_0} \in A \cap B$ from $i_{t_0'} \in A \cup B$) are cross-gaps, so $g_{t_0} \ge p + 1$ and $g_{t_0'} \ge p + 1$, while the remaining $s - 2$ gaps are $\ge 2$:
    $$c = \sum_{t=0}^{s-1} g_t \ge 2(p + 1) + 2(s - 2) = 2(a + b) + 2p.$$
    Combining with Step 4 ($2 + a + b = |A| + |B| \ge c + 3 - p$) gives $2 + a + b \ge 2(a + b) + p + 3$, so $0 \ge a + b + p + 1 \ge 5$, contradiction.
  - **Subcase 5c ($q \ge 2$):** For every index $t$ with $i_t \in A \cap B$ ($q$ such indices), $i_{(t+1)\bmod s} \in A \cup B$ makes $g_t$ a cross-gap, so $g_t \ge p + 1$; the remaining $a + b$ gaps satisfy $g_t \ge 2$:
    $$c = \sum_{t=0}^{s-1} g_t \ge q(p + 1) + 2(a + b).$$
    Combining with Step 4 ($2q + a + b = |A| + |B| \ge c + 3 - p$) gives
    $$0 \ge q(p + 1) + 2(a + b) + 3 - p - (2q + a + b) = (q - 1)(p - 1) + (a + b) + 2 \ge 1 \cdot 1 + 0 + 2 = 3,$$
    contradiction.

In all cases we reach a contradiction. Hence some $x \in R$ has $\deg_F(x) \le \lfloor n / 2 \rfloor$. $\blacksquare$

---

### 2.4 Corollary W3: Weak Pancyclicity Below the Circumference

**Corollary W3.** *Let $F = (V, E)$ be a finite simple graph on $n \ge 3$ vertices with $|E(F)| > \lfloor n^2 / 4 \rfloor$. If $F$ contains a simple cycle of length $c$, then $F$ contains a simple cycle of length $\ell$ for every integer $\ell$ with $3 \le \ell \le c$.*

**Proof (by strong induction on $n \ge 3$).**
Replace the given cycle by a simple cycle $C^*$ of **maximum** length $c^*$ in $F$ (so $c^* \ge c \ge 3$ and $c^* \le n$; such $C^*$ exists because the set of cycle lengths is finite and nonempty).
- **Base case $n = 3$:** Then $c = c^* = 3$ and $C^*$ witnesses $\ell = 3$.
- **Inductive step ($n \ge 4$):**
  - If $c^* = n$, then $F$ is Hamiltonian with $|E(F)| > \lfloor n^2 / 4 \rfloor$; by Lemma W1, $F$ contains $C_\ell$ for all $3 \le \ell \le n = c^*$, hence for all $3 \le \ell \le c$.
  - If $c^* < n$, by Lemma W2 there exists $x \in V \setminus V(C^*)$ with $\deg_F(x) \le \lfloor n / 2 \rfloor$. Delete $x$ to form $F' := F - x$ on $n - 1 \ge 3$ vertices. As verified in Lemma W1 Case 2a,
    $$|E(F')| = |E(F)| - \deg_F(x) > \left\lfloor \frac{n^2}{4} \right\rfloor - \left\lfloor \frac{n}{2} \right\rfloor = \left\lfloor \frac{(n - 1)^2}{4} \right\rfloor.$$
    Since $x \notin V(C^*)$, $C^*$ remains a simple cycle of length $c^* \ge c$ in $F'$. By the induction hypothesis on $F'$, $F'$ (and hence $F$) contains a simple cycle of length $\ell$ for every $3 \le \ell \le c^*$, hence for every $3 \le \ell \le c$. $\blacksquare$

---

### 2.5 Lemma W4: 2-Connected Path-Endpoint Cycle Theorem (Fan-Path + Minimal Vine + Min-Gap 2-Opt)

We say a finite simple graph $F = (V, E)$ is **2-connected** if $|V| \ge 3$, $F$ is connected, and for every vertex $v \in V$ the vertex-deleted graph $F - v$ is connected.

First we prove the 4-line **Fan-Path Sublemma**:

**Sublemma W4.0 (Fan-Path Sublemma).** *Let $P = (v_0, v_1, \dots, v_r)$ ($r \ge 2$) be a simple path in $F$, and let $S \subseteq \{1, 2, \dots, r\}$ be a set of indices such that $v_0 v_i \in E(F)$ for all $i \in S$ and $r \in S$. Then for every integer $a$ with $0 \le a \le r - 1$, there exists a simple path $Q$ from $v_a$ to $v_r$ using only vertices of $\{v_0, v_1, \dots, v_r\}$ such that $|V(Q)| \ge |S| + 1$.*

**Proof.**
- If $a = 0$: take $Q := (v_0, v_1, \dots, v_r)$. Its endpoints are $v_0$ and $v_r$, and $\{v_0\} \cup \{v_i : i \in S\} \subseteq V(Q)$, so $|V(Q)| = r + 1 \ge |S| + 1$.
- If $1 \le a \le r - 1$: since $r \in S$ and $r > a$, the set $\{i \in S : i > a\}$ is nonempty; let $x := \min \{i \in S : i > a\}$ (so $a < x \le r$). Define
  $$Q := (v_a, v_{a-1}, \dots, v_1, v_0, v_x, v_{x+1}, \dots, v_r).$$
  Because $a < x$, the two index sets $\{0, 1, \dots, a\}$ and $\{x, x + 1, \dots, r\}$ are disjoint, so $Q$ has pairwise distinct vertices. Consecutive vertices are adjacent (reversed subpath $v_a \dots v_0$, edge $v_0 v_x$ since $x \in S$, forward subpath $v_x \dots v_r$). By minimality of $x$, no element of $S$ lies in $\{a + 1, \dots, x - 1\}$; hence every $i \in S$ satisfies $i \le a$ or $i \ge x$, so $\{v_0\} \cup \{v_i : i \in S\} \subseteq V(Q)$ and $|V(Q)| \ge |S| + 1$. $\blacksquare$

**Lemma W4 (2-Connected Path-Endpoint Cycle Theorem).** *Let $F = (V, E)$ be a 2-connected finite simple graph on $n \ge 3$ vertices. Let $P = (v_0, v_1, \dots, v_{p-1})$ be a simple path in $F$ with $p \ge 3$ vertices. Let $S_1 \subseteq \{1, \dots, p - 1\}$ satisfy $v_0 v_i \in E$ for all $i \in S_1$, and let $S_2 \subseteq \{0, \dots, p - 2\}$ satisfy $v_{p-1} v_j \in E$ for all $j \in S_2$. Then $F$ contains a simple cycle of length at least $\min(p,\; |S_1| + |S_2|)$.*

**Proof.** Replace $S_1$ by $S_1 \cup \{1\}$ and $S_2$ by $S_2 \cup \{p - 2\}$ (valid since $v_0 v_1, v_{p-2} v_{p-1} \in E(P) \subseteq E$); this cannot decrease $|S_1| + |S_2|$. Let $r := \max S_1 \in \{1, \dots, p - 1\}$ and $\ell := \min S_2 \in \{0, \dots, p - 2\}$.
- **Immediate boundary cases:**
  - If $r = p - 1$ or $\ell = 0$, then $v_0 v_{p-1} \in E$, so $(v_0, v_1, \dots, v_{p-1})$ is a simple cycle of length $p \ge \min(p, |S_1| + |S_2|)$.
  - If $|S_1| \le 1$, then $p - \ell \ge |S_2| + 1 \ge |S_1| + |S_2|$ (since $S_2 \subseteq \{\ell, \dots, p - 2\}$ has size $\le p - 1 - \ell$). If $|S_2| = 1$, then $|S_1| + |S_2| \le 2$, and because $F$ is 2-connected on $n \ge 3$ vertices, deleting the edge $v_0 v_1$ leaves a connected graph $F - v_0 v_1$ (if $F - v_0 v_1$ were disconnected, its two components $K_0 \ni v_0$ and $K_1 \ni v_1$ satisfy $|K_0| + |K_1| = n \ge 3$, so at least one component has size $\ge 2$, making its endpoint in $\{v_0, v_1\}$ a cut-vertex of $F$, contradiction); taking a simple $(v_0, v_1)$-path in $F - v_0 v_1$ together with $v_0 v_1$ gives a simple cycle of length $\ge 3 > |S_1| + |S_2|$. If $|S_2| \ge 2$, then $\ell \le p - 3$, so $(v_\ell, v_{\ell+1}, \dots, v_{p-1})$ is a simple cycle of length $p - \ell \ge |S_2| + 1 \ge |S_1| + |S_2|$.
  - If $|S_2| \le 1$, by the exact same argument, either $|S_1| = 1$ (any cycle of length $\ge 3$ suffices) or $|S_1| \ge 2$ and $(v_0, v_1, \dots, v_r)$ is a simple cycle of length $r + 1 \ge |S_1| + 1 \ge |S_1| + |S_2|$.

Thus assume henceforth that $|S_1| \ge 2$, $|S_2| \ge 2$, $2 \le r \le p - 2$, and $1 \le \ell \le p - 3$. In particular $S_1 \subseteq \{1, \dots, p - 2\}$ and $S_2 \subseteq \{1, \dots, p - 2\}$. Now split exhaustively on $\ell < r$ versus $r \le \ell$:

- **Case B ($\ell < r$: Overlapping Ends — 8-Line Min-Gap 2-Opt):**
  - *Subcase B1:* There exists $k \in S_2$ such that $k + 1 \in S_1$. Then $1 \le k \le p - 3$ and $v_0 v_{k+1}, v_{p-1} v_k \in E$, so
    $$(v_0, v_{k+1}, v_{k+2}, \dots, v_{p-1}, v_k, v_{k-1}, \dots, v_1)$$
    is a simple cycle on all $p$ vertices of $P$, of length $p \ge \min(p, |S_1| + |S_2|)$.
  - *Subcase B2:* No such $k$ exists. Define $B^+ := \{k + 1 : k \in S_2\} \subseteq \{2, \dots, p - 1\}$. Then $S_1 \cap B^+ = \emptyset$, and $S_1 \cup B^+ \subseteq \{1, \dots, p - 1\}$. Since $\ell \in S_2$, $r \in S_1$, and $\ell < r$, the finite set $\{(j, i) \in S_2 \times S_1 : j < i\}$ is nonempty; pick a pair $(j, i)$ in this set minimizing $i - j$. Because $S_1 \cap B^+ = \emptyset$, we cannot have $i = j + 1$, so $i - j \ge 2$.
    Consider the interval $I' := \{j + 2, \dots, i - 1\} \subseteq \{1, \dots, p - 1\}$ (empty if $i - j = 2$), of cardinality $|I'| = i - j - 2 \ge 0$.
    - No $x \in S_1$ lies in $I'$: otherwise $j < x < i$ gives $x - j < i - j$, contradicting minimality.
    - No $x \in B^+$ lies in $I'$: otherwise $x = k + 1$ with $k \in S_2$ and $j + 1 \le k \le i - 2$, so $j < k < i$ gives $i - k < i - j$, contradicting minimality.
    Hence $S_1 \cup B^+ \subseteq \{1, \dots, p - 1\} \setminus I'$, so
    $$|S_1| + |S_2| = |S_1| + |B^+| = |S_1 \cup B^+| \le (p - 1) - (i - j - 2) = p - i + j + 1.$$
    On the other hand, since $1 \le j < i \le p - 2$, $v_0 v_i \in E$, and $v_{p-1} v_j \in E$, the vertex list
    $$(v_0, v_1, \dots, v_j, v_{p-1}, v_{p-2}, \dots, v_i)$$
    visits the disjoint index sets $\{0, \dots, j\}$ and $\{i, \dots, p - 1\}$, forming a simple cycle of length $(j + 1) + (p - i) = p - i + j + 1 \ge |S_1| + |S_2| \ge 4$.

- **Case A ($r \le \ell$: Non-Overlapping Ends — Minimal Vine + Fan-Path):**
  Call a simple path $Q$ in $F$ a **$P$-path** if $Q$ has endpoints $v_a, v_b$ with $0 \le a < b \le p - 1$ (length $\ge 1$) and every internal vertex of $Q$ lies in $V \setminus V(P)$ (so a length-$1$ $P$-path is simply an edge $v_a v_b \in E$). Define a **vine** to be a nonempty finite sequence of $P$-paths $(Q_1, \dots, Q_t)$ with endpoints $(a_s, b_s)$ ($0 \le a_s < b_s \le p - 1$) such that
  $$a_1 < r, \qquad b_t > \ell, \qquad \text{and} \qquad a_{s+1} < b_s \quad \text{for all } 1 \le s \le t - 1.$$

  1. **Existence of a vine:** Let $\mathcal{B} \subseteq \{r, \dots, p - 1\}$ be the set of indices $b \ge r$ for which there exists a sequence of $P$-paths $(Q_1, \dots, Q_m)$ ($m \ge 0$) ending at $b$ — specifically, define $b = r \in \mathcal{B}$ (empty sequence) and $b \in \mathcal{B}$ if there is a sequence $(Q_1, \dots, Q_m)$ ($m \ge 1$) with $a_1 < r$, $a_{s+1} < b_s$ for all $1 \le s < m$, and $b_m = b$. Let $b^* := \max \mathcal{B} \ge r$.
     Suppose for contradiction that $b^* \le \ell$. Since $1 \le r \le b^* \le \ell \le p - 3$, both $\{v_0, \dots, v_{b^*-1}\}$ (containing $v_0$) and $\{v_{b^*+1}, \dots, v_{p-1}\}$ (containing $v_{p-1}$) are nonempty subsets of $V \setminus \{v_{b^*}\}$. Because $F$ is 2-connected, $F - v_{b^*}$ is connected, so there exists a simple path $W = (u_0, u_1, \dots, u_q)$ in $F - v_{b^*}$ from $u_0 = v_0$ to $u_q = v_{p-1}$.
     Set $m_2 := \min \{s \in \{0, \dots, q\} : u_s \in \{v_{b^*+1}, \dots, v_{p-1}\}\}$ (well-defined since $u_q = v_{p-1}$, and $m_2 \ge 1$ since $u_0 = v_0$). Then set $m_1 := \max \{s \in \{0, \dots, m_2 - 1\} : u_s \in \{v_0, \dots, v_{b^*-1}\}\}$ (well-defined since $u_0 = v_0$). The subpath $Q := (u_{m_1}, u_{m_1 + 1}, \dots, u_{m_2})$ starts at $u_{m_1} = v_a$ with $a < b^*$, ends at $u_{m_2} = v_b$ with $b > b^*$, and every internal vertex $u_s$ ($m_1 < s < m_2$) avoids $\{v_0, \dots, v_{b^*-1}\}$ (by maximality of $m_1$), avoids $v_{b^*}$ (since $W \subseteq F - v_{b^*}$), and avoids $\{v_{b^*+1}, \dots, v_{p-1}\}$ (by minimality of $m_2$), so $Q$ is a $P$-path with $a < b^* < b$. Appending $Q$ to the sequence witnessing $b^*$ places $b > b^*$ in $\mathcal{B}$, contradicting maximality of $b^*$.
     Hence $b^* > \ell$, so a vine exists!

  2. **Structure of a minimum-length vine:** Choose a vine $(Q_1, \dots, Q_t)$ with **minimum** $t \ge 1$. Then:
     - *(i) No skipping:* For all $1 \le s \le t - 2$, $b_s \le a_{s+2}$ (otherwise deleting $Q_{s+1}$ gives a valid vine of length $t - 1$).
     - *(ii) Boundary tightness:* If $t \ge 2$, then $r \le a_2$ (else $(Q_2, \dots, Q_t)$ is a shorter vine) and $b_{t-1} \le \ell$ (else $(Q_1, \dots, Q_{t-1})$ is a shorter vine). Note that when $t \ge 2$, we have $r \le a_2 < b_1 \le \ell$ (for $t = 2$, $b_1 = b_{t-1} \le \ell$; for $t \ge 3$, iterating (i) and $a_s < b_s$ gives $b_1 \le a_3 < b_3 \le \dots \le b_{t-1} \le \ell$ or $b_1 < b_2 < \dots < b_{t-1} \le \ell$ once (iii) is established—even directly, if $b_1 > \ell$ then $(Q_1)$ alone would be a vine of length $1 < t$, contradiction!), so **$r = \ell$ can occur ONLY when $t = 1$**!
     - *(iii) Strict monotonicity:* For all $1 \le s \le t - 1$, $a_s < a_{s+1}$ and $b_s < b_{s+1}$. Indeed:
       - If $s = 1$: $a_1 < r \le a_2$. If $s \ge 2$ and $a_{s+1} \le a_s$: then $a_{s+1} \le a_s < b_{s-1}$, so deleting $Q_s$ gives a valid vine of length $t - 1$, contradiction.
       - If $s = t - 1$ and $b_t \le b_{t-1}$: then $b_{t-1} \ge b_t > \ell$, contradicting (ii). If $s \le t - 2$ and $b_{s+1} \le b_s$: then $a_{s+2} < b_{s+1} \le b_s$, contradicting (i).
     - Putting (i)–(iii) together gives the exact interleaved chain:
       $$0 \le a_1 < r \le a_2 < b_1 \le a_3 < b_2 \le a_4 < \dots \le a_t < b_{t-1} \le \ell < b_t \le p - 1$$
       (and for $t = 1$: simply $0 \le a_1 < r \le \ell < b_1 \le p - 1$).
     - *(iv) Pairwise internal vertex-disjointness:* For any $1 \le s < s' \le t$, the internal vertex sets $V_{\mathrm{int}}(Q_s) := V(Q_s) \setminus \{v_{a_s}, v_{b_s}\}$ and $V_{\mathrm{int}}(Q_{s'})$ are disjoint. Suppose instead they share a vertex $w \notin V(P)$. Follow $Q_s$ from $v_{a_s}$ to $w$, then follow $Q_{s'}$ from $w$ to $v_{b_{s'}}$, and extract a simple $(v_{a_s}, v_{b_{s'}})$-subpath $Q'$ from this walk (e.g., via `Walk.toPath`). Since $a_s < a_{s'} < b_{s'}$, $Q'$ has length $\ge 1$, endpoints $(a_s, b_{s'})$, and every internal vertex of $Q'$ lies in $V_{\mathrm{int}}(Q_s) \cup V_{\mathrm{int}}(Q_{s'}) \subseteq V \setminus V(P)$, so $Q'$ is a $P$-path. Replacing $Q_s, \dots, Q_{s'}$ by the single $P$-path $Q'$ preserves $a_1 < r$ (if $s = 1$), $a_s < b_{s-1}$ (if $s > 1$), $b_{s'} > \ell$ (if $s' = t$), and $a_{s'+1} < b_{s'}$ (if $s' < t$), yielding a valid vine of length $t - (s' - s) < t$, contradiction!

  3. **Cycle assembly via Sublemma W4.0 (Fan-Path) + Alternating Vine Paths:**
     - Apply Sublemma W4.0 to the left segment $P_L := (v_0, v_1, \dots, v_r)$ with $S_1 \subseteq \{1, \dots, r\}$ ($r \in S_1$) and index $a_1 \in \{0, \dots, r - 1\}$: this gives a simple $(v_{a_1}, v_r)$-path $Q_L$ inside $\{v_0, \dots, v_r\}$ with $|V(Q_L)| \ge |S_1| + 1$.
     - Apply Sublemma W4.0 to the reversed right segment $P_R^{\mathrm{rev}} := (v_{p-1}, v_{p-2}, \dots, v_\ell)$ with $S_2^{\mathrm{rev}} := \{(p - 1) - j : j \in S_2\}$ (containing $(p - 1) - \ell$) and index $(p - 1) - b_t \in \{0, \dots, (p - 1) - \ell - 1\}$ (since $\ell < b_t \le p - 1$), then reverse the resulting path: this gives a simple $(v_\ell, v_{b_t})$-path $Q_R$ inside $\{v_\ell, \dots, v_{p-1}\}$ with $|V(Q_R)| \ge |S_2| + 1$.
     - Define two alternating paths through the vine and $P[r \dots \ell]$ (where $P[u \dots w]$ denotes the forward subpath $(v_u, v_{u+1}, \dots, v_w)$ of $P$ for $u \le w$, consisting of a single vertex $(v_u)$ when $u = w$):
       - **Path $\Pi_1$** (starts at $v_{a_1}$, traverses odd-indexed $Q_1, Q_3, \dots$):
         - If $t$ is odd:
           $$\Pi_1 := Q_1 \cdot P[b_1 \dots a_3] \cdot Q_3 \cdot P[b_3 \dots a_5] \cdots P[b_{t-2} \dots a_t] \cdot Q_t \qquad (\text{from } v_{a_1} \text{ to } v_{b_t}).$$
         - If $t$ is even:
           $$\Pi_1 := Q_1 \cdot P[b_1 \dots a_3] \cdot Q_3 \cdots Q_{t-1} \cdot P[b_{t-1} \dots \ell] \qquad (\text{from } v_{a_1} \text{ to } v_\ell).$$
       - **Path $\Pi_2$** (starts at $v_r$, traverses even-indexed $Q_2, Q_4, \dots$):
         - If $t = 1$: $\Pi_2 := P[r \dots \ell]$ (from $v_r$ to $v_\ell$; a single vertex $v_r$ when $r = \ell$).
         - If $t \ge 3$ is odd:
           $$\Pi_2 := P[r \dots a_2] \cdot Q_2 \cdot P[b_2 \dots a_4] \cdot Q_4 \cdots Q_{t-1} \cdot P[b_{t-1} \dots \ell] \qquad (\text{from } v_r \text{ to } v_\ell).$$
         - If $t \ge 2$ is even:
           $$\Pi_2 := P[r \dots a_2] \cdot Q_2 \cdot P[b_2 \dots a_4] \cdots P[b_{t-2} \dots a_t] \cdot Q_t \qquad (\text{from } v_r \text{ to } v_{b_t}).$$
     - **Vertex-disjointness check:** By the interleaved chain (i)–(iii), the closed $P$-index intervals used by $\Pi_1$ are $\{a_1\}, [b_1, a_3], [b_3, a_5], \dots$ (plus $[b_{t-1}, \ell]$ if $t$ even, or $\{b_t\}$ if $t$ odd), and those used by $\Pi_2$ are $[r, a_2], [b_2, a_4], \dots$ (plus $[b_{t-1}, \ell]$ if $t$ odd, or $\{b_t\}$ if $t$ even). Every inequality between consecutive intervals across $\Pi_1$ and $\Pi_2$ is **strict** ($a_1 < r$, $a_2 < b_1$, $a_3 < b_2$, $\dots$, $a_t < b_{t-1}$, $\ell < b_t$), and consecutive intervals within the same path are strictly separated by $a_s < b_s$. Furthermore, all internal vertices of $Q_1, \dots, Q_t$ are pairwise disjoint (by (iv)) and lie in $V \setminus V(P)$. Thus $\Pi_1$ and $\Pi_2$ are completely vertex-disjoint simple paths!
       Moreover, $V(\Pi_1) \cap \{v_0, \dots, v_r\} = \{v_{a_1}\}$, $V(\Pi_2) \cap \{v_0, \dots, v_r\} = \{v_r\}$, and $\{V(\Pi_1), V(\Pi_2)\}$ meet $\{v_\ell, \dots, v_{p-1}\}$ exclusively at $\{v_{b_t}\}$ and $\{v_\ell\}$ respectively (if $t$ odd) or $\{v_\ell\}$ and $\{v_{b_t}\}$ respectively (if $t$ even).
     - **Closing the cycle:**
       - If $t$ is odd: concatenate $Q_L$ ($v_{a_1} \to v_r$), $\Pi_2$ ($v_r \to v_\ell$), $Q_R$ ($v_\ell \to v_{b_t}$), and $\Pi_1^{\mathrm{rev}}$ ($v_{b_t} \to v_{a_1}$).
       - If $t$ is even: concatenate $Q_L$ ($v_{a_1} \to v_r$), $\Pi_2$ ($v_r \to v_{b_t}$), $Q_R^{\mathrm{rev}}$ ($v_{b_t} \to v_\ell$), and $\Pi_1^{\mathrm{rev}}$ ($v_\ell \to v_{a_1}$).
       In both parities this forms a simple cycle $C_{\mathrm{out}}$ containing all vertices of $V(Q_L) \cup V(Q_R)$.
       - If $r < \ell$, then $V(Q_L) \cap V(Q_R) = \emptyset$, so $|V(C_{\mathrm{out}})| \ge |V(Q_L)| + |V(Q_R)| \ge |S_1| + |S_2| + 2$.
       - If $r = \ell$ (hence $t = 1$), $V(Q_L) \cap V(Q_R) = \{v_r\}$, so $|V(C_{\mathrm{out}})| \ge |V(Q_L)| + |V(Q_R)| - 1 \ge |S_1| + |S_2| + 1$.
       In either case $|V(C_{\mathrm{out}})| > |S_1| + |S_2| \ge \min(p, |S_1| + |S_2|)$. $\blacksquare$

---

### 2.6 Corollaries W5–W7: Dirac (1952), Erdős–Gallai (1959), and Woodall (1972) Theorem 4

**Corollary W5 (Dirac's 2-Connected Cycle Theorem, 1952).** *Let $F = (V, E)$ be a 2-connected finite simple graph on $n \ge 3$ vertices with minimum degree $\delta(F) \ge s$ ($s \ge 2$). Then $F$ contains a simple cycle of length at least $\min(n, 2s)$.*

**Proof.** Let $P = (v_0, v_1, \dots, v_{p-1})$ be a longest simple path in $F$. Because $P$ is maximal, all neighbors of $v_0$ and all neighbors of $v_{p-1}$ lie in $V(P)$, so $S_1 := \{i \in \{1, \dots, p - 1\} : v_0 v_i \in E\}$ has $|S_1| = \deg_F(v_0) \ge s \ge 2$ (hence $p \ge s + 1 \ge 3$) and $S_2 := \{j \in \{0, \dots, p - 2\} : v_{p-1} v_j \in E\}$ has $|S_2| = \deg_F(v_{p-1}) \ge s$.
By Lemma W4, $F$ contains a simple cycle $C$ of length $c \ge \min(p, |S_1| + |S_2|) \ge \min(p, 2s)$.
If $c \ge 2s$, then $c \ge \min(n, 2s)$ and we are done. Otherwise $c \ge p$. Since any simple cycle of length $c$ contains a simple path of $c$ vertices and $P$ is a longest simple path, $c \le p$, forcing $c = p$. Suppose $p < n$. Because $F$ is connected and both $V(C)$ and $V \setminus V(C)$ are nonempty, there exists an edge $wx \in E$ with $w \notin V(C)$ and $x \in V(C)$. Walking from $w$ to $x$ and then around all $p$ vertices of $C$ yields a simple path of $p + 1$ vertices in $F$, contradicting maximality of $P$. Hence $p = n$, so $c = n \ge \min(n, 2s)$. $\blacksquare$

**Theorem W6 (Erdős–Gallai Cycle Theorem, 1959).** *Let $d \ge 3$ and let $F = (V, E)$ be a finite simple graph on $n \ge 1$ vertices containing no simple cycle of length $\ge d$. Then*
$$2|E(F)| \le (d - 1)(n - 1).$$

**Proof (by strong induction on $n \ge 1$).**
- **Base cases ($1 \le n \le d - 1$):** Every finite simple graph on $n$ vertices satisfies $2|E(F)| \le n(n - 1) \le (d - 1)(n - 1)$.
- **Inductive step ($n \ge d \ge 3$):**
  1. **Disconnected $F$:** Pick two vertices $u, v \in V$ in distinct connected components. Let $V_1 := \{x \in V : F.\mathrm{Reachable}\ u\ x\}$ and $V_2 := V \setminus V_1$. Then $n_1 := |V_1| \ge 1$, $n_2 := |V_2| \ge 1$, $n_1 + n_2 = n$, and no edge joins $V_1$ to $V_2$. Both $F[V_1]$ and $F[V_2]$ are $C_{\ge d}$-free on $< n$ vertices, so by the induction hypothesis:
     $$2|E(F)| = 2|E(F[V_1])| + 2|E(F[V_2])| \le (d - 1)(n_1 - 1) + (d - 1)(n_2 - 1) = (d - 1)(n - 2) < (d - 1)(n - 1).$$
  2. **$F$ has a cut-vertex $v \in V$:** Then $F - v$ is disconnected; partitioning $V \setminus \{v\} = V_1 \sqcup V_2$ with no edges between $V_1$ and $V_2$ and $|V_1| \ge 1, |V_2| \ge 1$, set $F_1 := F[V_1 \cup \{v\}]$ ($n_1 := |V_1| + 1 \in [2, n - 1]$) and $F_2 := F[V_2 \cup \{v\}]$ ($n_2 := |V_2| + 1 \in [2, n - 1]$). Every edge of $F$ lies in exactly one of $F_1, F_2$ (since $V_1 \cap V_2 = \emptyset$ and $F$ is loopless), and $n_1 + n_2 = n + 1$. By the induction hypothesis on $F_1$ and $F_2$:
     $$2|E(F)| = 2|E(F_1)| + 2|E(F_2)| \le (d - 1)(n_1 - 1) + (d - 1)(n_2 - 1) = (d - 1)(n - 1).$$
  3. **$F$ has a vertex $v$ with $2 \deg_F(v) \le d - 1$:** Deleting $v$ leaves $F - v$ on $n - 1 \ge 2$ vertices, which is $C_{\ge d}$-free. By the induction hypothesis:
     $$2|E(F)| = 2|E(F - v)| + 2\deg_F(v) \le (d - 1)(n - 2) + (d - 1) = (d - 1)(n - 1).$$
  4. **Otherwise:** $F$ is 2-connected ($n \ge d \ge 3$) and every vertex $v \in V$ satisfies $2 \deg_F(v) \ge d$, so $\delta(F) \ge s := \lceil d / 2 \rceil \ge 2$ (as $d \ge 3$). By Corollary W5 (Dirac 1952), $F$ contains a simple cycle of length at least $\min(n, 2s) \ge \min(d, d) = d$, contradicting $C_{\ge d}$-freeness! $\blacksquare$

**Theorem W7 (Woodall 1972, Theorem 4 — Complete Self-Contained Proof).** *Let $F = (V, E)$ be a finite simple graph on $n \ge 3$ vertices with $|E(F)| > \lfloor n^2 / 4 \rfloor$. Then for every integer $\ell$ with $3 \le \ell \le \lfloor (n + 3) / 2 \rfloor$, $F$ contains a simple cycle of length $\ell$.*

**Proof.** Set $d := \lfloor (n + 3) / 2 \rfloor \ge 3$ (for $n \ge 3$). We check $(d - 1)(n - 1) \le 2\lfloor n^2 / 4 \rfloor$:
- If $n = 2q + 1$ ($q \ge 1$): $d = q + 2$, so $(d - 1)(n - 1) = (q + 1)(2q) = 2(q^2 + q) = 2\lfloor (2q + 1)^2 / 4 \rfloor$.
- If $n = 2q$ ($q \ge 2$): $d = q + 1$, so $(d - 1)(n - 1) = q(2q - 1) = 2q^2 - q < 2q^2 = 2\lfloor (2q)^2 / 4 \rfloor$.

Since $|E(F)| \ge \lfloor n^2 / 4 \rfloor + 1$, we have
$$2|E(F)| \ge 2\left\lfloor \frac{n^2}{4} \right\rfloor + 2 > (d - 1)(n - 1).$$
By the contrapositive of Theorem W6 (Erdős–Gallai), $F$ contains a simple cycle $C$ of length $c \ge d = \lfloor (n + 3) / 2 \rfloor$. By Corollary W3, $F$ contains a simple cycle of length $\ell$ for every $3 \le \ell \le c$, and hence for every $3 \le \ell \le \lfloor (n + 3) / 2 \rfloor$. $\blacksquare$

**Proof of Corollary W0 (`WoodallThm4Prop k`).** For $k \ge 3$ and $n \ge 4k - 3$, we have $n \ge 9 \ge 3$ and $3 \le 2k \le \lfloor (4k - 3 + 3)/2 \rfloor \le \lfloor (n + 3)/2 \rfloor$. By the contrapositive of Theorem W7, any $C_{2k}$-free graph on $n$ vertices satisfies $|E(F)| \le \lfloor n^2 / 4 \rfloor$. $\blacksquare$

---

## 3. Wall 1 (Part A): Clique-Padded Woodall (CPW), Gluing, and Exact Superadditivity

Fix an integer $k \ge 3$. Define the Clique-Padded Woodall function $h_{\mathrm{cpw}}(k, t)$ for integers $0 \le t \le 2k - 1$ by
$$
h_{\mathrm{cpw}}(k, t) := \begin{cases}
t(2t + 1) & \text{if } 0 \le t \le k - 1, \\[4pt]
(4k^2 - 6k + 2) - \dbinom{4k - 3 - 2t}{2} & \text{if } k \le t \le 2k - 2, \\[8pt]
4k^2 - 2k & \text{if } t = 2k - 1.
\end{cases}
$$

Note the equivalent re-parametrization in the middle range $k \le t \le 2k - 2$: setting $s := 2k - 2 - t \in \{0, 1, \dots, k - 2\}$, we have $4k - 3 - 2t = 2s + 1$, so
$$\binom{4k - 3 - 2t}{2} = \binom{2s + 1}{2} = \frac{(2s + 1)(2s)}{2} = s(2s + 1),$$
and therefore
$$h_{\mathrm{cpw}}(k, 2k - 2 - s) = (4k^2 - 6k + 2) - s(2s + 1) \qquad (0 \le s \le k - 2).$$
Moreover, evaluating this formula at $s = k - 1$ (i.e., $t = k - 1$) gives
$$(4k^2 - 6k + 2) - (k - 1)(2k - 1) = (4k^2 - 6k + 2) - (2k^2 - 3k + 1) = 2k^2 - 3k + 1 = (k - 1)(2(k - 1) + 1) = h_{\mathrm{cpw}}(k, k - 1),$$
so the formula $h_{\mathrm{cpw}}(k, 2k - 2 - s) = (4k^2 - 6k + 2) - s(2s + 1)$ holds uniformly for all $0 \le s \le k - 1$, i.e., for all $k - 1 \le t \le 2k - 2$.

### 3.1 Lemma 3.1 (Single-Component CPW Bound via 1-Vertex Clique Gluing)

**Lemma 3.1.** *Assume `WoodallThm4Prop k` (Corollary W0, proved unconditionally in Section 2). Let $K = (V_K, E_K)$ be a finite simple $C_{2k}$-free graph ($k \ge 3$) on $n_K := |V_K|$ vertices, and let $t := \lfloor n_K / 2 \rfloor$. If $0 \le t \le 2k - 1$, then*
$$|E(K)| \le h_{\mathrm{cpw}}(k, t).$$

**Proof.** Split into the three exact integer ranges of $t$:
- **Range 1 ($0 \le t \le k - 1$):** Since $t = \lfloor n_K / 2 \rfloor$, we have $n_K \le 2t + 1$ and $n_K - 1 \le 2t$, so
  $$2|E(K)| \le n_K(n_K - 1) \le (2t + 1)(2t) = 2 \cdot t(2t + 1) \implies |E(K)| \le t(2t + 1) = h_{\mathrm{cpw}}(k, t).$$
- **Range 2 ($k \le t \le 2k - 2$):** Since $t = \lfloor n_K / 2 \rfloor$, we have $2k \le 2t \le n_K \le 2t + 1 \le 4k - 3$. In particular $n_K \ge 2k \ge 6 \ge 1$, so $V_K$ is nonempty; fix a vertex $v_0 \in V_K$. Set
  $$q := 4k - 2 - n_K.$$
  Check exact bounds on $q$:
  - Since $n_K \le 4k - 3$, we have $q \ge 1$, so $q - 1 = 4k - 3 - n_K \ge 0$.
  - Since $n_K \ge 2k$, we have $q \le 2k - 2 < 2k$.
  - Since $n_K \le 2t + 1$, we have $q = 4k - 2 - n_K \ge 4k - 3 - 2t \ge 1$.

  Construct the padded simple graph $K^+$ on the disjoint union vertex set $V^+ := V_K \sqcup W$, where $W$ is a set of $q - 1$ fresh vertices disjoint from $V_K$ (so $|V^+| = n_K + (q - 1) = 4k - 3$), with edge set
  $$E(K^+) := E(K) \;\sqcup\; \bigl\{\{x, y\} \subseteq \{v_0\} \cup W : x \neq y\bigr\}.$$
  The two edge sets are disjoint: every edge in the second set has at least one endpoint in $W$ (because the only vertex of $\{v_0\} \cup W$ lying in $V_K$ is $v_0$, and edges are irreflexive, so an edge $\{x, y\} \subseteq \{v_0\} \cup W$ cannot have both endpoints in $V_K$), whereas $E(K)$ consists exclusively of pairs inside $V_K$. Hence
  $$|E(K^+)| = |E(K)| + \binom{|\{v_0\} \cup W|}{2} = |E(K)| + \binom{q}{2}.$$
  **Claim: $K^+$ is $C_{2k}$-free.**
  Suppose for contradiction that $C = (z_0, z_1, \dots, z_{2k - 1})$ is a simple cycle of length $2k$ in $K^+$.
  1. If $V(C) \subseteq V_K$: every edge of $K^+$ with both endpoints in $V_K$ belongs to $E(K)$, so $C$ is a simple $2k$-cycle in $K$, contradicting $C_{2k}$-freeness of $K$.
  2. If $V(C) \subseteq \{v_0\} \cup W$: impossible, because $|V(C)| = 2k > 2k - 2 \ge q = |\{v_0\} \cup W|$ while the vertices of $C$ are pairwise distinct.
  3. Otherwise: $V(C)$ contains at least one vertex $z_a \in V_K \setminus \{v_0\}$ and at least one vertex $z_b \in W$ ($a \neq b \in \mathbb{Z}/2k\mathbb{Z}$). Splitting the cycle $C$ at $z_a$ and $z_b$ yields two paths from $z_a$ to $z_b$:
     - the forward arc $P_1 := (z_a, z_{a+1}, \dots, z_b)$, and
     - the backward arc $P_2 := (z_a, z_{a-1}, \dots, z_b)$.
     Because $C$ is a simple cycle, the internal vertex sets $V_{\mathrm{int}}(P_1)$ and $V_{\mathrm{int}}(P_2)$ are disjoint (and neither contains $z_a$ or $z_b$). On the other hand, in $K^+$ there is **no** edge directly joining any vertex of $V_K \setminus \{v_0\}$ to any vertex of $W$. Therefore, along $P_1$ (starting in $V_K \setminus \{v_0\}$ and ending in $W$), consider the last index along $P_1$ whose vertex lies in $V_K$: its successor lies in $W$, so this vertex must have a neighbor in $W$, which forces it to be $v_0$! Since $z_a \neq v_0$ and $z_b \neq v_0$, we obtain $v_0 \in V_{\mathrm{int}}(P_1)$. Applying the exact same argument to $P_2$ gives $v_0 \in V_{\mathrm{int}}(P_2)$, contradicting $V_{\mathrm{int}}(P_1) \cap V_{\mathrm{int}}(P_2) = \emptyset$.

  Thus $K^+$ is a $C_{2k}$-free simple graph on $|V^+| = 4k - 3$ vertices. Applying `WoodallThm4Prop k` (Corollary W0) to $K^+$ yields
  $$|E(K)| + \binom{q}{2} = |E(K^+)| \le \left\lfloor \frac{(4k - 3)^2}{4} \right\rfloor = \left\lfloor \frac{16k^2 - 24k + 9}{4} \right\rfloor = 4k^2 - 6k + 2.$$
  Since $q \ge 4k - 3 - 2t \ge 1$ and $x \mapsto \binom{x}{2}$ is non-decreasing on $\mathbb{N}$, $\binom{q}{2} \ge \binom{4k - 3 - 2t}{2}$, giving
  $$|E(K)| \le (4k^2 - 6k + 2) - \binom{4k - 3 - 2t}{2} = h_{\mathrm{cpw}}(k, t).$$
- **Range 3 ($t = 2k - 1$):** Then $4k - 2 \le 2t \le n_K \le 2t + 1 = 4k - 1$. In particular $n_K \ge 4k - 2 > 4k - 3$. Applying `WoodallThm4Prop k` directly to $K$ (no padding needed) yields
  $$|E(K)| \le \left\lfloor \frac{n_K^2}{4} \right\rfloor \le \left\lfloor \frac{(4k - 1)^2}{4} \right\rfloor = \left\lfloor \frac{16k^2 - 8k + 1}{4} \right\rfloor = 4k^2 - 2k = h_{\mathrm{cpw}}(k, 2k - 1). \quad \blacksquare$$

---

### 3.2 Lemma 3.2 (Exact Superadditivity of $h_{\mathrm{cpw}}$ and Exterior Edge Bound)

**Lemma 3.2 (Superadditivity).** *For every integer $k \ge 3$ and all integers $a, b \ge 0$ with $a + b \le 2k - 1$,*
$$h_{\mathrm{cpw}}(k, a) + h_{\mathrm{cpw}}(k, b) \le h_{\mathrm{cpw}}(k, a + b).$$

**Proof.** Because $a + b \le 2k - 1$, at least one of $a, b$ is $\le k - 1$. By commutativity of addition, assume without loss of generality that $0 \le b \le k - 1$, so $h_{\mathrm{cpw}}(k, b) = b(2b + 1)$. Split exhaustively on the ranges of $a$ and $a + b$:
1. **Case 1 ($a + b \le k - 1$):** Then $a \le k - 1$, so
   $$h_{\mathrm{cpw}}(k, a + b) - h_{\mathrm{cpw}}(k, a) - h_{\mathrm{cpw}}(k, b) = (a + b)(2a + 2b + 1) - a(2a + 1) - b(2b + 1) = 4ab \ge 0.$$
2. **Case 2 ($a \le k - 1$ and $k \le a + b \le 2k - 2$):** Set $x := k - 1 - a \ge 0$ and $y := k - 1 - b \ge 0$, so $a + b = (2k - 2) - (x + y)$ and $0 \le x + y \le k - 2$ (since $a + b \ge k$). Using $h_{\mathrm{cpw}}(k, 2k - 2 - s) = (4k^2 - 6k + 2) - s(2s + 1)$ for $s = x + y \in [0, k - 2]$ and expanding $a(2a + 1) = (k - 1 - x)(2k - 1 - 2x) = (2k^2 - 3k + 1) - x(4k - 3) + 2x^2$ (and the identical expansion for $b = k - 1 - y$):
   $$\begin{aligned}
   h_{\mathrm{cpw}}(k, a + b) - a(2a + 1) - b(2b + 1)
   &= (4k^2 - 6k + 2) - (x + y)(2x + 2y + 1) \\
   &\quad - \bigl[(4k^2 - 6k + 2) - (x + y)(4k - 3) + 2x^2 + 2y^2\bigr] \\
   &= (x + y)(4k - 4 - 2x - 2y) - 2x^2 - 2y^2 \\
   &= 4(x + y)(k - 1 - x - y) + 4xy.
   \end{aligned}$$
   Since $x \ge 0$, $y \ge 0$, and $k - 1 - x - y \ge 1 > 0$, this quantity is $\ge 0$.
3. **Case 3 ($k \le a \le 2k - 2$ and $a + b \le 2k - 2$):** Set $s_a := 2k - 2 - a \in [0, k - 2]$, so $2k - 2 - (a + b) = s_a - b \ge 0$. Then:
   $$\begin{aligned}
   h_{\mathrm{cpw}}(k, a + b) - h_{\mathrm{cpw}}(k, a) - b(2b + 1)
   &= s_a(2s_a + 1) - (s_a - b)(2s_a - 2b + 1) - b(2b + 1) \\
   &= (2s_a^2 + s_a) - (2s_a^2 - 4b s_a + 2b^2 + s_a - b) - (2b^2 + b) \\
   &= 4b(s_a - b) = 4b(2k - 2 - a - b) \ge 0.
   \end{aligned}$$
4. **Case 4 ($a + b = 2k - 1$):**
   - If $b = 0$: $h_{\mathrm{cpw}}(k, 2k - 1) - h_{\mathrm{cpw}}(k, 2k - 1) - 0 = 0$.
   - If $1 \le b \le k - 1$: then $a = 2k - 1 - b \in [k, 2k - 2]$, with $s_a := 2k - 2 - a = b - 1 \in [0, k - 2]$, so $h_{\mathrm{cpw}}(k, a) = (4k^2 - 6k + 2) - (b - 1)(2b - 1)$. Hence:
     $$\begin{aligned}
     h_{\mathrm{cpw}}(k, 2k - 1) - h_{\mathrm{cpw}}(k, a) - b(2b + 1)
     &= (4k^2 - 2k) - \bigl[(4k^2 - 6k + 2) - (2b^2 - 3b + 1)\bigr] - (2b^2 + b) \\
     &= (4k - 2) + (2b^2 - 3b + 1) - (2b^2 + b) \\
     &= 4k - 1 - 4b = 4(k - 1 - b) + 3 \ge 3 > 0. \quad \blacksquare
     \end{aligned}$$

**Corollary 3.3 (Exterior Edge Bound on $H - U$).** *Assume `WoodallThm4Prop k`. If $G$ is $C_{2k}$-free ($k \ge 3$), $H = (V, C) \subseteq G$, and $T := \sum_{K \in \operatorname{comp}(H - U)} \lfloor |V(K)| / 2 \rfloor \le 2k - 1$, then*
$$|E(H - U)| \le h_{\mathrm{cpw}}(k, T).$$

**Proof.** Every connected component $K$ of $H - U$ is a subgraph of $G$ and hence $C_{2k}$-free, with $t_K := \lfloor |V(K)| / 2 \rfloor \le T \le 2k - 1$. By Lemma 3.1, $|E(K)| \le h_{\mathrm{cpw}}(k, t_K)$. Because $h_{\mathrm{cpw}}(k, 0) = 0$ and Lemma 3.2 gives superadditivity on partial sums $\le T \le 2k - 1$, induction on any finite subset $S \subseteq \operatorname{comp}(H - U)$ gives $\sum_{K \in S} h_{\mathrm{cpw}}(k, t_K) \le h_{\mathrm{cpw}}\bigl(k, \sum_{K \in S} t_K\bigr)$. Taking $S = \operatorname{comp}(H - U)$ yields $|E(H - U)| = \sum_K |E(K)| \le \sum_K h_{\mathrm{cpw}}(k, t_K) \le h_{\mathrm{cpw}}(k, T)$. $\blacksquare$

---

## 4. Wall 1 (Part B): Large-$T$ Refutation ($k - 1 \le T \le 2k - 1$) at $\Delta \ge 4k - 2$

**Proposition 4.1 (Large-$T$ Bound with Exact Stability Slack).** *Assume `WoodallThm4Prop k`. Let $k \ge 3$, $\Delta \ge 4k - 2$, $G$ be $C_{2k}$-free with $\Delta(G) \le \Delta$, $C \subseteq E(G)$, $H = (V, C)$, and $U \subseteq V$ satisfy $|U| + T \le 2k - 1$ and $k - 1 \le T \le 2k - 1$. Then:*
$$|C| + |E(G[U])| + (2k - 1 - T - |U|)\Delta + T\bigl(\Delta - (4k - 2)\bigr) \le (2k - 1)(\Delta - k + 1).$$
*In particular:*
1. *(Theorem R1, Wall 1):* $|C| \le (2k - 1)(\Delta - k + 1)$ for all $\Delta \ge 4k - 2$.
2. *(Theorem R1-Stab, Wall 1):* For $\Delta \ge f(k) + 1$ (since $f(k) \ge 4k - 2$ and $T \ge k - 1 \ge 2$),
   $$|C| + (\Delta - f(k)) < |C| + T\bigl(\Delta - (4k - 2)\bigr) \le (2k - 1)(\Delta - k + 1),$$
   so any strong clique satisfying the stability hypothesis $|C| \ge (2k - 1)(\Delta - k + 1) - (\Delta - f(k)) + 1$ MUST have $T \le k - 2$.

**Proof.** By double counting edges of $C$ meeting $U$ (`KGen.UnifiedAccounting.card_filter_U'_add_inducedEdges_le` with $U' = U$) together with Corollary 3.3 for edges disjoint from $U$:
$$|C| + |E(G[U])| \le |U|\Delta + |E(H - U)| \le |U|\Delta + h_{\mathrm{cpw}}(k, T).$$
Since $|U| \le 2k - 1 - T$, adding $(2k - 1 - T - |U|)\Delta$ to both sides gives
$$|C| + |E(G[U])| + (2k - 1 - T - |U|)\Delta \le (2k - 1 - T)\Delta + h_{\mathrm{cpw}}(k, T).$$
It therefore suffices to verify that for all $k - 1 \le T \le 2k - 1$,
$$R(k, T) := (2k - 1)(\Delta - k + 1) - (2k - 1 - T)\Delta - h_{\mathrm{cpw}}(k, T) - T(\Delta - (4k - 2)) \ge 0.$$
Simplifying the $\Delta$-terms: $(2k - 1)\Delta - (2k - 1 - T)\Delta - T\Delta = 0$, so $R(k, T)$ is independent of $\Delta$:
$$R(k, T) = T(4k - 2) - h_{\mathrm{cpw}}(k, T) - (2k - 1)(k - 1).$$
Evaluate $R(k, T)$ in the two exact ranges of $T$:
- **Range A ($k - 1 \le T \le 2k - 2$):** Using the uniform identity $h_{\mathrm{cpw}}(k, T) = (4k^2 - 6k + 2) - (2k - 2 - T)(4k - 3 - 2T)$ (valid for all $k - 1 \le T \le 2k - 2$):
  $$\begin{aligned}
  h_{\mathrm{cpw}}(k, T) &= (4k^2 - 6k + 2) - \bigl(8k^2 - 14k + 6 - 8kT + 7T + 2T^2\bigr) \\
  &= -4k^2 + 8k - 4 + 8kT - 7T - 2T^2.
  \end{aligned}$$
  Substituting into $R(k, T)$ (with $(2k - 1)(k - 1) = 2k^2 - 3k + 1$):
  $$\begin{aligned}
  R(k, T) &= (4kT - 2T) - (-4k^2 + 8k - 4 + 8kT - 7T - 2T^2) - (2k^2 - 3k + 1) \\
  &= 2T^2 - 4kT + 5T + 2k^2 - 5k + 3 \\
  &= \bigl(2T - (2k - 3)\bigr)\bigl(T - (k - 1)\bigr).
  \end{aligned}$$
  Check the factorization: $(2T - 2k + 3)(T - k + 1) = 2T^2 - 2kT + 2T - 2kT + 2k^2 - 2k + 3T - 3k + 3 = 2T^2 - 4kT + 5T + 2k^2 - 5k + 3$. Exact!
  Since $T \ge k - 1$, both factors satisfy $T - (k - 1) \ge 0$ and $2T - (2k - 3) \ge 2(k - 1) - (2k - 3) = 1 > 0$, hence $R(k, T) \ge 0$.
- **Range B ($T = 2k - 1$):** Here $h_{\mathrm{cpw}}(k, 2k - 1) = 4k^2 - 2k = (2k - 1)(2k)$. Thus:
  $$R(k, 2k - 1) = (2k - 1)(4k - 2) - (2k - 1)(2k) - (2k - 1)(k - 1) = (2k - 1)(k - 1) > 0.$$

Both ranges give $R(k, T) \ge 0$, completing the proof. For (2), since $\Delta \ge f(k) + 1$ and $f(k) \ge 4k - 2$, we have $\Delta - (4k - 2) \ge \Delta - f(k) \ge 1$, and $T \ge k - 1 \ge 2$, so $T(\Delta - (4k - 2)) \ge 2(\Delta - f(k)) > \Delta - f(k)$. $\blacksquare$

---

## 5. Wall 2 (Part A): Sharp Step-5 Bipartite Cut and `NO-3T` Exact Accounting

### 5.1 Lemma 5.1 (Sharp Step-5 Bipartite Cut: Private Cut $\le k - 2$)

For a subset $U \subseteq V$ and $x \in U$, define the external clique neighborhood and external $G$-neighborhood:
$$N_x^{\mathrm{ext}} := \{w \in V \setminus U : xw \in C\}, \qquad S_x^{\mathrm{ext}} := \{w \in V \setminus U : xw \in E(G)\}.$$
Since $C \subseteq E(G)$, we always have $N_x^{\mathrm{ext}} \subseteq S_x^{\mathrm{ext}}$.

**Lemma 5.1 (`Step5Bipartite_Sharp`).** *Let $k \ge 3$, $G$ be $C_{2k}$-free, $C \subseteq E(G)$ be a strong clique in $G$, $U \subseteq V$, and $u, v \in U$ be distinct vertices with $uv \notin E(G)$. Then*
$$|S_u^{\mathrm{ext}} \cap S_v^{\mathrm{ext}}| \ge \min\!\bigl(|N_u^{\mathrm{ext}}|,\; |N_v^{\mathrm{ext}}|\bigr) - (k - 2).$$

**Proof.** Define the two private sets
$$A := N_u^{\mathrm{ext}} \setminus S_v^{\mathrm{ext}}, \qquad B := N_v^{\mathrm{ext}} \setminus S_u^{\mathrm{ext}}.$$
1. **Disjointness from each other and from $\{u, v\}$:** Because $A, B \subseteq V \setminus U$ and $u, v \in U$, neither $u$ nor $v$ lies in $A \cup B$. If $w \in A \cap B$, then $w \in B \subseteq N_v^{\mathrm{ext}} \subseteq S_v^{\mathrm{ext}}$, contradicting $w \in A = N_u^{\mathrm{ext}} \setminus S_v^{\mathrm{ext}}$. Thus $\{u, v\}$, $A$, and $B$ are pairwise disjoint.
2. **Complete bipartite adjacency between $A$ and $B$ in $G$:** Take any $a \in A$ and $b \in B$. Then $ua \in C$ and $vb \in C$. Because $C$ is a strong clique in $G$, there exist $x \in \{u, a\}$ and $y \in \{v, b\}$ such that $x = y$ or $xy \in E(G)$:
   - $(x, y) = (u, v)$: impossible since $u \neq v$ and $uv \notin E(G)$.
   - $(x, y) = (u, b)$: impossible since $b \notin U \ni u$ (so $u \neq b$) and $b \notin S_u^{\mathrm{ext}}$ (so $ub \notin E(G)$).
   - $(x, y) = (a, v)$: impossible since $a \notin U \ni v$ (so $a \neq v$) and $a \notin S_v^{\mathrm{ext}}$ (so $va \notin E(G)$).
   - $(x, y) = (a, b)$: since $A \cap B = \emptyset$, $a \neq b$, forcing $ab \in E(G)$.
3. **Cut bound $\min(|A|, |B|) \le k - 2$:** Suppose for contradiction that $|A| \ge k - 1$ and $|B| \ge k - 1$. Since $k \ge 3$, $k - 1 \ge 2$. Pick pairwise distinct vertices $a_1, \dots, a_{k-1} \in A$ and pairwise distinct vertices $b_1, \dots, b_{k-1} \in B$. Consider the vertex sequence of length $2 + 2(k - 1) = 2k \ge 6$:
   $$(u,\; a_1,\; b_1,\; v,\; b_2,\; a_2,\; b_3,\; a_3,\; \dots,\; b_{k-1},\; a_{k-1}).$$
   - Pairwise distinctness holds because $\{u, v\}, A, B$ are pairwise disjoint and $a_1, \dots, a_{k-1}$ (resp. $b_1, \dots, b_{k-1}$) are distinct.
   - Consecutive adjacencies in $G$:
     - $u a_1 \in E(G)$ (since $a_1 \in N_u^{\mathrm{ext}}$),
     - $a_1 b_1 \in E(G)$ ($A$–$B$ complete),
     - $b_1 v \in E(G)$ (since $b_1 \in N_v^{\mathrm{ext}}$),
     - $v b_2 \in E(G)$ (since $b_2 \in N_v^{\mathrm{ext}}$, which exists as $k - 1 \ge 2$),
     - $b_r a_r \in E(G)$ for each $2 \le r \le k - 1$ ($A$–$B$ complete),
     - $a_r b_{r+1} \in E(G)$ for each $2 \le r \le k - 2$ ($A$–$B$ complete),
     - closing edge $a_{k-1} u \in E(G)$ (since $a_{k-1} \in N_u^{\mathrm{ext}}$).
   This produces a simple cycle of length $2k$ in $G$, contradicting $C_{2k}$-freeness.
4. **Conclusion:** Thus $|A| \le k - 2$ or $|B| \le k - 2$.
   - If $|A| \le k - 2$: since $N_u^{\mathrm{ext}} \setminus A = N_u^{\mathrm{ext}} \cap S_v^{\mathrm{ext}} \subseteq S_u^{\mathrm{ext}} \cap S_v^{\mathrm{ext}}$, we have $|S_u^{\mathrm{ext}} \cap S_v^{\mathrm{ext}}| \ge |N_u^{\mathrm{ext}}| - |A| \ge \min(|N_u^{\mathrm{ext}}|, |N_v^{\mathrm{ext}}|) - (k - 2)$.
   - If $|B| \le k - 2$: since $N_v^{\mathrm{ext}} \setminus B = N_v^{\mathrm{ext}} \cap S_u^{\mathrm{ext}} \subseteq S_u^{\mathrm{ext}} \cap S_v^{\mathrm{ext}}$, we have $|S_u^{\mathrm{ext}} \cap S_v^{\mathrm{ext}}| \ge |N_v^{\mathrm{ext}}| - |B| \ge \min(|N_u^{\mathrm{ext}}|, |N_v^{\mathrm{ext}}|) - (k - 2)$. $\blacksquare$

---

### 5.2 Lemma 5.2 (`NO-3T` Exact Accounting and Subset-Complement Identity)

Suppose $k \ge 3$, $0 \le d \le k - 1$, $|U| = N := 2k - 1 - d$ (so $k \le N \le 2k - 1$), and $T := \mathrm{compHalfSum}(H, U) \le d$. Define the complement graph on $U$:
$$F := \overline{G[U]} \qquad \bigl(V(F) = U,\quad xy \in E(F) \iff x \neq y \land xy \notin E(G)\bigr).$$
For every vertex $x \in U$, define the non-negative integers:
- $d_x := |\{y \in U : xy \in E(G)\}| = \deg_{G[U]}(x)$,
- $\bar{d}_x := |\{y \in U : y \neq x \land xy \notin E(G)\}| = \deg_F(x) = (N - 1) - d_x$,
- $e_x := (\Delta - \deg_G(x)) + |S_x^{\mathrm{ext}} \setminus N_x^{\mathrm{ext}}| \ge 0$ (well-defined in $\mathbb{N}$ since $\deg_G(x) \le \Delta$),
- $f(x) := d_x + e_x \in \mathbb{N}$.

**Lemma 5.2 (`No3T_Accounting`).** *With the above notation, suppose $\deg_G(x) \le \Delta$ for all $x \in U$ and $|C| + \delta \ge (2k - 1)(\Delta - k + 1) + 1$ for some integer $\delta \ge 0$. Then:*
1. *(Exact External-Degree Identity):* For every $x \in U$,
   $$|N_x^{\mathrm{ext}}| + f(x) = \Delta \qquad (\text{so } f(x) \le \Delta \text{ and } |N_x^{\mathrm{ext}}| = \Delta - f(x)).$$
2. *(Master `NO-3T` Inequality):*
   $$2\Bigl(|E(F)| - \sum_{x \in U} e_x\Bigr) \ge 2d\Delta - d(4k - 3 - d) - 2T(2T + 1) + 2 - 2\delta \ge 2d\Delta - d(4k - 3 - d) - 2d(2d + 1) + 2 - 2\delta.$$
3. *(Subset-Complement Lower Bound):* For any partition $U = S^* \sqcup B^*$ and any integer $M^*$ such that $f(x) \ge M^*$ for all $x \in B^*$, setting $\beta^* := M^* - (N - 1) \in \mathbb{Z}$, we have
   $$2|E(F[S^*])| \ge 2\beta^* |B^*| + 2d\Delta - d(4k - 3 - d) - 2d(2d + 1) + 2 - 2\delta + 2|E(F[B^*])| + 2\sum_{x \in S^*} e_x.$$

**Proof.**
1. For any $x \in U$, its $G$-neighbors partition disjointly into $N_G(x) \cap U$ (size $d_x$) and $S_x^{\mathrm{ext}} = N_G(x) \setminus U$, so $\deg_G(x) = d_x + |S_x^{\mathrm{ext}}|$. Since $N_x^{\mathrm{ext}} \subseteq S_x^{\mathrm{ext}}$, we have $|S_x^{\mathrm{ext}}| = |N_x^{\mathrm{ext}}| + |S_x^{\mathrm{ext}} \setminus N_x^{\mathrm{ext}}|$. Therefore:
   $$|N_x^{\mathrm{ext}}| + f(x) = |N_x^{\mathrm{ext}}| + d_x + (\Delta - \deg_G(x)) + |S_x^{\mathrm{ext}} \setminus N_x^{\mathrm{ext}}| = \bigl(d_x + |S_x^{\mathrm{ext}}|\bigr) + \Delta - \deg_G(x) = \Delta.$$
2. Partition $C = C_{\mathrm{in}} \sqcup C_{\mathrm{cross}} \sqcup C_{\mathrm{out}}$ according to how many endpoints lie in $U$ ($2$, $1$, or $0$ respectively):
   - Every edge in $C_{\mathrm{in}}$ belongs to $E(G[U])$, so $|C_{\mathrm{in}}| \le |E(G[U])|$, and by handshaking $2|E(G[U])| = \sum_{x \in U} d_x$.
   - Every edge in $C_{\mathrm{cross}}$ has a unique endpoint $x \in U$ and a unique endpoint $w \in N_x^{\mathrm{ext}}$, so using (1):
     $$|C_{\mathrm{cross}}| = \sum_{x \in U} |N_x^{\mathrm{ext}}| = \sum_{x \in U} (\Delta - d_x - e_x) = N\Delta - 2|E(G[U])| - \sum_{x \in U} e_x.$$
   - By `KGen.UnifiedAccounting.card_filter_avoid_U_le`, $|C_{\mathrm{out}}| \le T(2T + 1) \le d(2d + 1)$ (since $0 \le T \le d$).
   Summing the three pieces gives
   $$|C| = |C_{\mathrm{in}}| + |C_{\mathrm{cross}}| + |C_{\mathrm{out}}| \le N\Delta - |E(G[U])| - \sum_{x \in U} e_x + T(2T + 1).$$
   Since $2|E(G[U])| + 2|E(F)| = N(N - 1)$, multiplying by $2$ and rearranging yields
   $$2|C| \le 2N\Delta - N(N - 1) + 2|E(F)| - 2\sum_{x \in U} e_x + 2T(2T + 1).$$
   Using $N = 2k - 1 - d$, compute the exact polynomial identity:
   $$\begin{aligned}
   2(2k - 1)(\Delta - k + 1) - 2N\Delta + N(N - 1)
   &= 2\bigl((2k - 1) - (2k - 1 - d)\bigr)\Delta - (2k - 1)(2k - 2) + (2k - 1 - d)(2k - 2 - d) \\
   &= 2d\Delta - d(4k - 3) + d^2 = 2d\Delta - d(4k - 3 - d).
   \end{aligned}$$
   Combining with $2|C| \ge 2(2k - 1)(\Delta - k + 1) + 2 - 2\delta$ yields
   $$2\Bigl(|E(F)| - \sum_{x \in U} e_x\Bigr) \ge 2d\Delta - d(4k - 3 - d) - 2T(2T + 1) + 2 - 2\delta \ge 2d\Delta - d(4k - 3 - d) - 2d(2d + 1) + 2 - 2\delta.$$
3. Let $U = S^* \sqcup B^*$. Partitioning $E(F) = E(F[S^*]) \sqcup E_F(S^*, B^*) \sqcup E(F[B^*])$ and summing $\bar{d}_x$ over $x \in B^*$ gives $\sum_{x \in B^*} \bar{d}_x = |E_F(S^*, B^*)| + 2|E(F[B^*])|$, hence
   $$2|E(F)| - 2\sum_{x \in B^*} \bar{d}_x = 2|E(F[S^*])| - 2|E(F[B^*])|.$$
   For every $x \in B^*$, since $d_x + \bar{d}_x = N - 1$, we have $e_x - \bar{d}_x = (d_x + e_x) - (N - 1) = f(x) - (N - 1) \ge M^* - (N - 1) = \beta^*$. Therefore:
   $$\begin{aligned}
   2\Bigl(|E(F)| - \sum_{x \in U} e_x\Bigr)
   &= \Bigl(2|E(F)| - 2\sum_{x \in B^*} \bar{d}_x\Bigr) - 2\sum_{x \in B^*} (e_x - \bar{d}_x) - 2\sum_{x \in S^*} e_x \\
   &= 2|E(F[S^*])| - 2|E(F[B^*])| - 2\sum_{x \in B^*} \bigl(f(x) - (N - 1)\bigr) - 2\sum_{x \in S^*} e_x \\
   &\le 2|E(F[S^*])| - 2|E(F[B^*])| - 2\beta^*|B^*| - 2\sum_{x \in S^*} e_x.
   \end{aligned}$$
   Rearranging and substituting part (2) gives part (3). $\blacksquare$

---

## 6. Wall 2 (Part B): Staircase Validity, Greedy Hall Realization, and Strict-Average `HamAvg`

### 6.1 Definition of Staircase Validity and Greedy Realization (`Staircase_Realize`)

Let $m \ge 1$ and let $u : \{0, 1, \dots, m - 1\} \hookrightarrow U$ be an injective enumeration of a subset $S = \{u_0, u_1, \dots, u_{m-1}\} \subseteq U$. We call the ordered list $(u_0, \dots, u_{m-1})$ **staircase-valid** (with respect to $k, \Delta, f$) if for every index $a \in \{0, 1, \dots, m - 1\}$ (setting $j := m - 1 - a \in \{0, \dots, m - 1\}$):
$$f(u_a) \le \max\bigl(\Delta - 2k + 2,\; \Delta - k - 2(m - 1 - a)\bigr).$$
*(Note on $\mathbb{N}$-arithmetic for Lean: when $\Delta \ge 4k - 2$ and $k \ge 3$, $\Delta - 2k + 2 \ge 2k \ge 6 > 0$. If $2(m - 1 - a) \ge k - 2$, then in both $\mathbb{Z}$ and truncated $\mathbb{N}$-subtraction, $\Delta - k - 2(m - 1 - a) \le \Delta - 2k + 2$, so the $\max$ equals $\Delta - 2k + 2$ with zero $\mathbb{N}$-subtraction discrepancy!)*

Assign $\{1, 2\}$-edge weights $w : \{0, \dots, m - 1\}^2 \to \{1, 2\}$ by $w(a, b) := 1$ if $u_a u_b \in E(G)$ and $w(a, b) := 2$ otherwise.

**Lemma 6.1 (`Staircase_Realize`).** *Let $k \ge 3$, $\Delta \ge 4k - 2$, $G$ be $C_{2k}$-free with $\Delta(G) \le \Delta$, $C \subseteq E(G)$ be a strong clique in $G$, and $U \subseteq V$. Suppose $m \ge 3$ and $(u_0, \dots, u_{m-1})$ is a staircase-valid injective enumeration of $S \subseteq U$. If the weighted complete graph $(\{0, \dots, m - 1\}, w)$ contains a simple cycle $C_{\mathrm{cyc}} = (c_0, c_1, \dots, c_{L - 1})$ ($3 \le L \le m$) of exact weight*
$$\sum_{i=0}^{L-1} w(c_i, c_{(i+1)\bmod L}) = 2k,$$
*then $G$ contains a simple cycle of length $2k$ (contradiction!).*

**Proof.** Let $I_{\mathrm{bad}} := \{i \in \{0, \dots, L - 1\} : u_{c_i} u_{c_{(i+1)\bmod L}} \notin E(G)\}$ be the set of weight-$2$ ("Blue") steps of $C_{\mathrm{cyc}}$, and set $r := |I_{\mathrm{bad}}|$. Because every step in $I_{\mathrm{bad}}$ contributes $2$ to the cycle weight $2k$, we have $2r \le 2k$, hence $r \le k$.

For each $i \in I_{\mathrm{bad}}$, define its key
$$\kappa(i) := \max\bigl(c_i,\; c_{(i+1)\bmod L}\bigr) \in \{0, 1, \dots, m - 1\}.$$
Sort the $r$ elements of $I_{\mathrm{bad}}$ in **non-increasing** order of $\kappa$ as $e_0, e_1, \dots, e_{r-1}$ (so $\kappa(e_0) \ge \kappa(e_1) \ge \dots \ge \kappa(e_{r-1})$).

- **Claim 1 (Degree-$\le 2$ Staircase Bound):** For every $t \in \{0, 1, \dots, r - 1\}$, letting $q := \lfloor t / 2 \rfloor$, we have
  $$\kappa(e_t) \le m - 1 - q.$$
  *Proof:* Suppose for contradiction that $\kappa(e_t) \ge m - q$. Note $q = \lfloor t / 2 \rfloor \ge 0$, and since $\kappa(e_t) \le m - 1$, this forces $q \ge 1$. Because $\kappa$ is non-increasing, every $s \in \{0, 1, \dots, t\}$ satisfies $\kappa(e_s) \ge \kappa(e_t) \ge m - q$, which means for each of these $t + 1$ distinct steps $e_s \in I_{\mathrm{bad}}$, at least one of its two endpoints $c_{e_s}, c_{(e_s + 1)\bmod L}$ lies in the top-$q$ index set $T_q := \{m - q, m - q + 1, \dots, m - 1\}$ (of cardinality $|T_q| = q$).
  For each $x \in T_q$, because $c_0, \dots, c_{L-1}$ are pairwise distinct, there is at most one index $i \in \{0, \dots, L - 1\}$ with $c_i = x$, and at most one index $i' \in \{0, \dots, L - 1\}$ with $c_{(i'+1)\bmod L} = x$. Hence at most $2$ steps of $\{e_0, \dots, e_t\}$ can have an endpoint in $\{x\}$. Summing over $x \in T_q$:
  $$t + 1 \le \sum_{x \in T_q} |\{s \in \{0, \dots, t\} : c_{e_s} = x \lor c_{(e_s+1)\bmod L} = x\}| \le 2|T_q| = 2q = 2\left\lfloor \frac{t}{2} \right\rfloor \le t,$$
  contradiction! Thus $\kappa(e_t) \le m - 1 - q$.

- **Claim 2 (Common-Neighbor Capacity $\ge t + 1$):** For every $t \in \{0, \dots, r - 1\}$, write $a := c_{e_t}$ and $b := c_{(e_t + 1)\bmod L}$. Then $a \neq b$ (since $L \ge 3$ and $c$ is injective), $u_a \neq u_b$ ($u$ injective), and $u_a u_b \notin E(G)$ ($e_t \in I_{\mathrm{bad}}$). By Claim 1, both $a \le m - 1 - q$ and $b \le m - 1 - q$, where $q = \lfloor t / 2 \rfloor$. Hence $m - 1 - a \ge q$, so $\Delta - k - 2(m - 1 - a) \le \Delta - k - 2q$. By staircase-validity at $a$,
  $$f(u_a) \le \max\bigl(\Delta - 2k + 2,\; \Delta - k - 2(m - 1 - a)\bigr) \le \max\bigl(\Delta - 2k + 2,\; \Delta - k - 2q\bigr).$$
  By Lemma 5.2(1) ($|N_{u_a}^{\mathrm{ext}}| = \Delta - f(u_a)$):
  $$|N_{u_a}^{\mathrm{ext}}| = \Delta - f(u_a) \ge \Delta - \max\bigl(\Delta - 2k + 2,\; \Delta - k - 2q\bigr) = \min(2k - 2,\; k + 2q).$$
  The exact same bound holds for $|N_{u_b}^{\mathrm{ext}}|$. Applying Lemma 5.1 (`Step5Bipartite_Sharp`) to $u_a, u_b \in U$ yields:
  $$|S_{u_a}^{\mathrm{ext}} \cap S_{u_b}^{\mathrm{ext}}| \ge \min(|N_{u_a}^{\mathrm{ext}}|, |N_{u_b}^{\mathrm{ext}}|) - (k - 2) \ge \min(2k - 2,\; k + 2q) - (k - 2) = \min(k,\; 2q + 2).$$
  Now check both arguments of $\min$:
  - Since $t \le r - 1 \le k - 1$, we have $k \ge t + 1$.
  - Since $q = \lfloor t / 2 \rfloor$, we have $2q \ge t - 1$, so $2q + 2 \ge t + 1$.
  Therefore, setting $J(e_t) := S_{u_{c_{e_t}}}^{\mathrm{ext}} \cap S_{u_{c_{(e_t+1)\bmod L}}}^{\mathrm{ext}} \subseteq V \setminus U$, we have
  $$|J(e_t)| \ge t + 1 \qquad \text{for every } t \in \{0, 1, \dots, r - 1\}.$$

- **Claim 3 (Greedy Distinct Subdivision):** By induction on $t = 0, 1, \dots, r - 1$, choose vertices $w_0, w_1, \dots, w_{r-1} \in V \setminus U$ such that $w_t \in J(e_t) \setminus \{w_0, \dots, w_{t-1}\}$: this set is nonempty at every step $t$ because $|J(e_t)| \ge t + 1 > t = |\{w_0, \dots, w_{t-1}\}|$.
  Thus the assignment $\varphi(e_t) := w_t$ maps $I_{\mathrm{bad}}$ injectively into $V \setminus U$ with $\varphi(i) \in S_{u_{c_i}}^{\mathrm{ext}} \cap S_{u_{c_{(i+1)\bmod L}}}^{\mathrm{ext}}$ for every $i \in I_{\mathrm{bad}}$.

- **Claim 4 (Simple $C_{2k}$ Construction):** Form the expanded vertex list $P$ by concatenating, for $i = 0, 1, \dots, L - 1$, the segment $[u_{c_i}]$ if $i \notin I_{\mathrm{bad}}$ and $[u_{c_i}, \varphi(i)]$ if $i \in I_{\mathrm{bad}}$:
  1. **Length:** $|P| = \sum_{i=0}^{L-1} w(c_i, c_{(i+1)\bmod L}) = 2k \ge 6 \ge 3$.
  2. **Pairwise distinctness:** The core vertices $u_{c_0}, \dots, u_{c_{L-1}} \in U$ are pairwise distinct ($u$ and $c$ are injective); the subdivision vertices $\varphi(i) \in V \setminus U$ ($i \in I_{\mathrm{bad}}$) are pairwise distinct ($\varphi$ injective on $I_{\mathrm{bad}}$); and $U \cap (V \setminus U) = \emptyset$.
  3. **Adjacencies:** If $i \notin I_{\mathrm{bad}}$, then $u_{c_i} u_{c_{(i+1)\bmod L}} \in E(G)$ directly. If $i \in I_{\mathrm{bad}}$, then $\varphi(i) \in S_{u_{c_i}}^{\mathrm{ext}} \cap S_{u_{c_{(i+1)\bmod L}}}^{\mathrm{ext}}$, so both $u_{c_i} \varphi(i) \in E(G)$ and $\varphi(i) u_{c_{(i+1)\bmod L}} \in E(G)$.
  Thus $P$ defines a simple cycle of length $2k$ in $G$, contradicting $C_{2k}$-freeness! $\blacksquare$

---

### 6.2 Lemma 6.2 (Strict-Average Hamiltonian Cycle Corollary of `KGen.HamAvg`)

**Lemma 6.2 (Strict-Average `HamAvg` + `CycleInterp`).** *Let $k \ge 3$, $3 \le m \le 2k - 1$, and $S \subseteq U$ with $|S| = m$. Suppose the complement graph $F[S] = \overline{G[S]}$ satisfies*
$$2|E(F[S])| > (2k - 1 - m)(m - 1).$$
*Then the $\{1, 2\}$-weighted complete graph $(K_S, w)$ (weight $1$ on $G$-edges, $2$ on $F$-edges) contains a simple cycle of length $L \in [3, m]$ and exact weight $2k$.*

**Proof.** Identify $S$ with $\mathrm{Fin}\ m$ via any bijection $u : \mathrm{Fin}\ m \simeq S$, and define $w(a, b) := 1$ if $u_a u_b \in E(G)$ else $2$. By `KGen.HamAvg.weighted_cycle_ham_avg` (for $m \ge 3 \ge 2$):
$$(m - 1) \sum_{\pi \in S_m} \operatorname{hamWt}(w, \pi) = m! \sum_{a \in \mathrm{Fin}\ m} \sum_{b \neq a} w(a, b).$$
By `KGen.HamAvg.sum_erase_weight_adj2` applied to $F[S]$ (since $w(a, b) = 2$ on $E(F[S])$ and $1$ on distinct non-edges of $F[S]$):
$$\sum_{a \in \mathrm{Fin}\ m} \sum_{b \neq a} w(a, b) = m(m - 1) + 2|E(F[S])|.$$
By hypothesis $2|E(F[S])| > (2k - 1 - m)(m - 1)$, so
$$m(m - 1) + 2|E(F[S])| > (2k - 1)(m - 1).$$
Multiplying by $m! > 0$ gives
$$(m - 1) \sum_{\pi \in S_m} \operatorname{hamWt}(w, \pi) > (m - 1) \cdot m! \cdot (2k - 1),$$
and canceling $m - 1 > 0$ yields $\sum_{\pi \in S_m} \operatorname{hamWt}(w, \pi) > m! \cdot (2k - 1)$. By pigeonhole over the $m! > 0$ permutations $\pi \in S_m$, there exists $\pi_0 \in S_m$ with $\operatorname{hamWt}(w, \pi_0) > 2k - 1$, i.e., $\operatorname{hamWt}(w, \pi_0) \ge 2k$.
Finally, applying `KGen.CycleInterp_Main.even_weight_cycle_interpolation` ($m \ge 3$, $k \ge 3$, symmetric weights in $\{1, 2\}$) produces a simple cycle $c$ of length $3 \le L \le m$ and exact weight $2k$. $\blacksquare$

---

## 7. Wall 2 (Part C): Complete Maximal-Prefix Arithmetic and Assembly of Theorem R1

We now close the remaining two branches ($0 \le T \le k - 2$ with $|U| \le k - 1$, and $0 \le T \le k - 2$ with $k \le |U| \le 2k - 1$). Every quadratic inequality below is proved by an **explicit polynomial identity** in $\mathbb{Z}$ decomposing into squares and products of non-negative integer factors, valid for all $k \ge 3$.

Recall our threshold:
$$f(k) := \begin{cases} 4k - 2 & \text{if } 3 \le k \le 9, \\ \lfloor 22k / 5 \rfloor - 4 & \text{if } k \ge 10. \end{cases}$$
Observe that for all $k \ge 3$, $f(k) \ge 4k - 2$, and for all $k \ge 10$, $5 f(k) \ge 22k - 24$ (since $5 \lfloor 22k/5 \rfloor \ge 22k - 4$).

### 7.1 Lemma 7.1 (Strict-Deficit Branch: $0 \le T \le k - 2$ and $|U| \le k - 1$)

**Lemma 7.1.** *Let $k \ge 3$, $\Delta \ge f(k)$, $0 \le T \le k - 2$, and $0 \le |U| \le k - 1$. Then*
$$|U|\Delta + T(2T + 1) + \bigl(\Delta - f(k)\bigr) + (8k - 7) \le (2k - 1)(\Delta - k + 1).$$
*In particular, since $|C| \le |U|\Delta + T(2T + 1)$ (`KGen.UnifiedAccounting.card_edgeFinset_le_of_decomp`) and $8k - 7 \ge 17 > 0$, this contradicts both $|C| \ge (2k - 1)(\Delta - k + 1) + 1$ (Theorem R1) and $|C| + (\Delta - f(k)) \ge (2k - 1)(\Delta - k + 1) + 1$ (Theorem R1-Stab).*

**Proof.** Since $|U| \le k - 1$ and $T \le k - 2$, we have $|U|\Delta \le (k - 1)\Delta$ and $T(2T + 1) \le (k - 2)(2k - 3)$. Write $s := \Delta - (4k - 2) \ge \Delta - f(k) \ge 0$ (since $f(k) \ge 4k - 2$). Compute the exact identity:
$$\begin{aligned}
&(2k - 1)(\Delta - k + 1) - (k - 1)\Delta - (k - 2)(2k - 3) \\
&\qquad = k \Delta - (2k - 1)(k - 1) - (2k^2 - 7k + 6) \\
&\qquad = k(4k - 2 + s) - (2k^2 - 3k + 1) - (2k^2 - 7k + 6) \\
&\qquad = ks + (8k - 7).
\end{aligned}$$
Since $k \ge 3 \ge 1$ and $s \ge \Delta - f(k) \ge 0$, we have $ks \ge \Delta - f(k)$, giving
$$|U|\Delta + T(2T + 1) + (\Delta - f(k)) + (8k - 7) \le (k - 1)\Delta + (k - 2)(2k - 3) + ks + (8k - 7) = (2k - 1)(\Delta - k + 1). \quad \blacksquare$$

---

### 7.2 Lemma 7.2 (Maximal Staircase-Valid Prefix and Unified A1 / Stability Reduction)

Now assume $0 \le T \le k - 2$ and $k \le |U| \le 2k - 1$. Set $d := 2k - 1 - |U| \in \{0, 1, \dots, k - 1\}$ and $N := |U| = 2k - 1 - d \in [k, 2k - 1]$. From $|U| + T \le 2k - 1$ we have $T \le d$.

Suppose $|C| + \delta \ge (2k - 1)(\Delta - k + 1) + 1$, where either:
- **Mode A1:** $\Delta \ge f(k)$ and $\delta = 0$, or
- **Mode Stab:** $\Delta \ge f(k) + 1$ and $\delta = \Delta - f(k) \ge 1$.

Sort the $N$ vertices of $U$ in non-decreasing order of $f(x) = d_x + e_x$:
$$U = \{u_0, u_1, \dots, u_{N - 1}\}, \qquad f(u_0) \le f(u_1) \le \dots \le f(u_{N - 1}).$$
For each $m \in \{0, 1, \dots, N\}$, the prefix $S_m := (u_0, \dots, u_{m-1})$ is staircase-valid iff
$$\forall a \in \{0, \dots, m - 1\},\qquad f(u_a) \le \max\bigl(\Delta - 2k + 2,\; \Delta - k - 2(m - 1 - a)\bigr).$$
Because $S_0$ (empty prefix) is vacuously staircase-valid, the set of staircase-valid lengths $m \in \{0, \dots, N\}$ is nonempty; let $m \in \{0, \dots, N\}$ be the **maximum** staircase-valid prefix length, write $S := S_m$, and set $b := N - m \in \{0, \dots, N\}$.

Define the base lower bound (with coarse $T \le d$):
$$\mathrm{base}(\Delta, \delta) := 2d\Delta - d(4k - 3 - d) - 2d(2d + 1) + 2 - 2\delta.$$

**Case 1 ($b = 0$, i.e. $m = N$):** Every vertex of $U$ lies in the staircase-valid set $S = U$ (of size $N = 2k - 1 - d \ge k \ge 3$).
- **Subcase 1a ($b = 0, d = 0$):** Here $|U| = 2k - 1$ and $T \le d = 0$, so $T = 0$.
  - In **Mode A1 ($\delta = 0$):** By Lemma 5.2(2), $2(|E(F)| - \sum_{x \in U} e_x) \ge 2$, hence $2|E(F)| \ge 2 > 0 = (2k - 1 - N)(N - 1)$. By Lemma 6.2 (`HamAvg` + `CycleInterp`), $(K_U, w)$ contains a simple cycle of exact weight $2k$; by Lemma 6.1 (`Staircase_Realize`), $G$ contains a $C_{2k}$, contradiction!
  - In **Mode Stab ($\delta = \Delta - f(k) \ge 1$):** If $|E(F)| \ge 1$, then $2|E(F)| \ge 2 > 0 = (2k - 1 - N)(N - 1)$ holds *independently of $\delta$*, so Lemmas 6.2 and 6.1 again produce a $C_{2k}$ in $G$, contradiction! Therefore in Mode Stab, Subcase 1a forces **$d = 0$, $T = 0$, and $|E(F)| = 0$ (i.e., $G[U] = K_{2k - 1}$)**!
- **Subcase 1b ($b = 0, 1 \le d \le k - 1$):** By Lemma 5.2(2) (since $\sum_{x \in U} e_x \ge 0$), $2|E(F)| \ge \mathrm{base}(\Delta, \delta)$. Notice that $2k - 1 - N = d$. Writing $\Delta = \Delta_0 + s$ with $\Delta_0 := f(k) \ge 4k - 2$ and $s := \Delta - f(k) \ge 0$:
  - In Mode A1 ($\delta = 0$): $\mathrm{base}(\Delta, 0) \ge \mathrm{base}(\Delta_0, 0)$ (since $2d s \ge 0$).
  - In Mode Stab ($\delta = s$): $\mathrm{base}(\Delta_0 + s, s) - \mathrm{base}(\Delta_0, 0) = 2s(d - 1) \ge 0$ (since $d \ge 1$!).
  In both modes, using $\Delta_0 \ge 4k - 2$:
  $$\begin{aligned}
  2|E(F)| - d(N - 1) &\ge \mathrm{base}(4k - 2, 0) - d(2k - 2 - d) \\
  &= 2d(4k - 2) - d(4k - 3 - d) - 2d(2d + 1) + 2 - d(2k - 2 - d) \\
  &= 2dk - 2d^2 - d + 2 \\
  &= d\bigl(2(k - d) - 1\bigr) + 2.
  \end{aligned}$$
  Since $1 \le d \le k - 1$, we have $k - d \ge 1$, so $2(k - d) - 1 \ge 1$ and $2|E(F)| - d(N - 1) \ge d + 2 \ge 3 > 0$. By Lemmas 6.2 and 6.1, $G$ contains a $C_{2k}$, contradiction!

**Case 2 ($b \ge 1$, i.e. $0 \le m \le N - 1$):**
Because $m < N$ is maximal, the prefix $S_{m+1} = (u_0, \dots, u_m)$ is **not** staircase-valid. Hence there exists an index $a_0 \in \{0, \dots, m\}$ such that, setting $j := m - a_0 \in \{0, \dots, m\}$:
$$f(u_{m - j}) > \max\bigl(\Delta - 2k + 2,\; \Delta - k - 2j\bigr).$$
Because $f(u_{m - j})$ and both arguments of $\max$ are integers (note $\Delta \ge 4k - 2 \implies \Delta - 2k + 2 \ge 2k$), this strict inequality is equivalent in $\mathbb{Z}$ to
$$f(u_{m - j}) \ge M^*(\Delta, j) := \max\bigl(\Delta - 2k + 3,\; \Delta - k + 1 - 2j\bigr).$$
Define the partition $U = S^* \sqcup B^*$ by
$$S^* := \{u_0, \dots, u_{m - j - 1}\} \subseteq S, \qquad B^* := \{u_{m - j}, \dots, u_{N - 1}\}.$$
Check exact cardinalities:
- $|S^*| = n^* := m - j \ge 0$ (since $0 \le j \le m$),
- $|B^*| = N - (m - j) = b + j \ge 1$ (since $b \ge 1$ and $j \ge 0$).
Because $f(u_0) \le \dots \le f(u_{N - 1})$ is non-decreasing, **every** vertex $x \in B^*$ satisfies $f(x) \ge f(u_{m - j}) \ge M^*(\Delta, j)$.
Set $\beta^*(\Delta, j) := M^*(\Delta, j) - (N - 1) = \max(\Delta - 4k + 5 + d,\; \Delta - 3k + 3 + d - 2j)$. (Note $\beta^*(\Delta, j) \ge \Delta - 4k + 5 + d \ge 3 > 0$.)
By Lemma 5.2(3) (dropping $2|E(F[B^*])| \ge 0$ and $2\sum_{x \in S^*} e_x \ge 0$) and $S^* \subseteq S$:
$$2|E(F[S])| \ge 2|E(F[S^*])| \ge L(\Delta, \delta) := 2\beta^*(\Delta, j)(b + j) + \mathrm{base}(\Delta, \delta).$$

**Unified Stability Reduction (1-Line Exact Identity):**
Write $\Delta = \Delta_0 + s$ with $\Delta_0 := f(k)$ and $s := \Delta - f(k) \ge 0$. Because both branches of $M^*(\Delta_0 + s, j)$ increase by $+s$, we have $\beta^*(\Delta_0 + s, j) = \beta^*(\Delta_0, j) + s$.
- In Mode A1 ($\delta = 0$): $L(\Delta_0 + s, 0) - L(\Delta_0, 0) = 2s(b + j + d) \ge 0$.
- In Mode Stab ($\delta = s$):
  $$L(\Delta_0 + s, s) - L(\Delta_0, 0) = 2s(b + j) + 2ds - 2s = 2s(b + j + d - 1) \ge 0,$$
  because $b \ge 1, j \ge 0, d \ge 0 \implies b + j + d - 1 \ge 0$!
Therefore, in **both** Mode A1 and Mode Stab, we have
$$2|E(F[S])| \ge 2|E(F[S^*])| \ge L(\Delta_0, 0) \qquad \text{with } \Delta_0 = f(k).$$

We now refute Case 2 ($b \ge 1$) by proving that at $\Delta_0 = f(k)$:
- **Subcase 2a ($m \le 2$):** $L(\Delta_0, 0) > 2 \ge n^*(n^* - 1)$, contradicting $2|E(F[S^*])| \le n^*(n^* - 1)$!
- **Subcase 2b ($m \ge 3$):** $L(\Delta_0, 0) > (d + b)(m - 1) = (2k - 1 - m)(m - 1)$, so Lemma 6.2 (`HamAvg` + `CycleInterp`) yields a weight-$2k$ cycle on $S$, and Lemma 6.1 (`Staircase_Realize`) produces a $C_{2k}$ in $G$, contradiction!

---

### 7.3 Lemma 7.3 (Exact Sum-of-Squares Refutation of Subcase 2a: $m \le 2$)

**Lemma 7.3.** *For all integers $k \ge 3$, $\Delta_0 \ge 4k - 2$, $0 \le d \le k - 1$, $1 \le b \le N = 2k - 1 - d$ with $m := N - b \le 2$, and $0 \le j \le m$, we have*
$$L(\Delta_0, 0) > 2 \ge n^*(n^* - 1).$$

**Proof.** Since $0 \le n^* = m - j \le m \le 2$, we have $n^*(n^* - 1) \in \{0, 2\}$, so $n^*(n^* - 1) \le 2$.
Define the non-negative integers $s_D := \Delta_0 - (4k - 2) \ge 0$ and $s_m := 2 - m \ge 0$, so $b = N - m = 2k - 3 - d + s_m$. By definition of $\max$, $\beta^*(\Delta_0, j) \ge \beta_{II} := \Delta_0 - 4k + 5 + d = 3 + d + s_D$. Setting $L_{II} := 2\beta_{II}(b + j) + \mathrm{base}(\Delta_0, 0)$, we have $L(\Delta_0, 0) \ge L_{II}$, and direct polynomial expansion yields the exact identity in $\mathbb{Z}$:
$$\begin{aligned}
L_{II} - 2 &= 2(3 + d + s_D)(2k - 3 - d + s_m + j) + 2d(4k - 2 + s_D) - d(4k - 3 - d) - 2d(2d + 1) \\
&= -5d^2 + 2dj + 8dk + 2d s_m - 15d + 2j s_D + 6j + 4k s_D + 12k + 2 s_D s_m - 6 s_D + 6 s_m - 18 \\
&= 2 s_D(2k - 3 + s_m + j) + 2(j + s_m)(d + 3) + 5d(k - 1 - d) + 3d(k - 3) \\
&\quad + (k - 1 - d) + 11(k - 3) + 16.
\end{aligned}$$
Verify term-by-term:
- $s_D$-terms: $2 s_D(2k - 3 + s_m + j) = 4k s_D - 6 s_D + 2 s_D s_m + 2 j s_D$.
- $(j + s_m)$-terms: $2(j + s_m)(d + 3) = 2dj + 6j + 2d s_m + 6 s_m$.
- remaining $(k, d)$-terms: $5dk - 5d - 5d^2 + 3dk - 9d + k - 1 - d + 11k - 33 + 16 = -5d^2 + 8dk - 15d + 12k - 18$. Exact!

Since $k \ge 3$, $0 \le d \le k - 1$, $s_D \ge 0$, $s_m \ge 0$, and $j \ge 0$, every product term is $\ge 0$ (in particular $2k - 3 \ge 3 > 0$), so $L(\Delta_0, 0) - 2 \ge L_{II} - 2 \ge 16 > 0$. $\blacksquare$

---

### 7.4 Lemma 7.4 (Exact Sum-of-Squares Refutation of Subcase 2b: $m \ge 3$)

Write the two branches of $\beta^*(\Delta_0, j) = \max(\beta_I, \beta_{II})$ as
$$\beta_I := \Delta_0 - 3k + 3 + d - 2j, \qquad \beta_{II} := \Delta_0 - 4k + 5 + d,$$
and set $L_I := 2\beta_I(b + j) + \mathrm{base}(\Delta_0, 0)$, $L_{II} := 2\beta_{II}(b + j) + \mathrm{base}(\Delta_0, 0)$, and
$$Q_{1A}(\Delta_0, k, d, b, j) := L_I - (d + b)(m - 1), \qquad Q_{1B}(\Delta_0, k, d, b, j) := L_{II} - (d + b)(m - 1),$$
where $m = 2k - 1 - d - b$. Notice:
- When $2j \ge k - 2$, $\beta^* = \beta_{II}$ and $L(\Delta_0, 0) - (d + b)(m - 1) = Q_{1B}$.
- When $0 \le 2j \le k - 2$, $\beta^* = \beta_I$ and $L(\Delta_0, 0) - (d + b)(m - 1) = Q_{1A}$.
- At the rational boundary $j = \frac{k - 2}{2}$, $\beta_I = \beta_{II}$, so $2 Q_{1A}|_{j=(k-2)/2} = 2 Q_{1B}|_{j=(k-2)/2}$.

**Sublemma 7.4.0 (Exact Concavity Identity for $Q_{1A}$).** *For all integers $k, \Delta_0, d, b, j \in \mathbb{Z}$, writing $Q_{1A}(j) := Q_{1A}(\Delta_0, k, d, b, j)$ and $Q_{1B}^{\mathrm{end}} := 2 Q_{1B}(\Delta_0, k, d, b, \frac{k-2}{2}) \in \mathbb{Z}$ (which is an exact integer polynomial because the coefficient of $j$ in $2 Q_{1B}$ is $4\beta_{II}$, an integer multiple of $2$!):*
$$2(k - 2) Q_{1A}(j) = 2(k - 2 - 2j) Q_{1A}(0) + (2j) Q_{1B}^{\mathrm{end}} + 4(k - 2) j (k - 2 - 2j).$$

**Proof.** Viewing $Q_{1A}(j)$ as a polynomial in $j$, write $Q_{1A}(j) = c_0 + c_1 j - 4j^2$ (indeed the $j^2$-term of $L_I = 2(\Delta_0 - 3k + 3 + d - 2j)(b + j) + \mathrm{base}$ is $-4j^2$, and $(d + b)(m - 1)$ is independent of $j$). Then $Q_{1A}(0) = c_0$ and $Q_{1B}^{\mathrm{end}} = 2 Q_{1A}(\frac{k-2}{2}) = 2 c_0 + c_1(k - 2) - 2(k - 2)^2$. Substituting into the right-hand side:
$$\begin{aligned}
&2(k - 2 - 2j) c_0 + 2j\bigl(2c_0 + c_1(k - 2) - 2(k - 2)^2\bigr) + 4(k - 2) j(k - 2 - 2j) \\
&\qquad = 2(k - 2) c_0 + 2(k - 2) c_1 j - 4(k - 2)^2 j + 4(k - 2)^2 j - 8(k - 2) j^2 \\
&\qquad = 2(k - 2)(c_0 + c_1 j - 4j^2) = 2(k - 2) Q_{1A}(j). \quad \blacksquare
\end{aligned}$$

**Lemma 7.4.** *For all integers $k \ge 3$, $\Delta_0 \ge f(k)$, $0 \le d \le k - 1$, $1 \le b \le 2k - 1 - d$, and $0 \le j \le 2k - 1 - d - b$, we have*
$$L(\Delta_0, 0) > (d + b)(m - 1).$$

**Proof.** Split exhaustively into the three ranges of $k \ge 3$:

#### Regime I: $3 \le k \le 8$ (where $f(k) = 4k - 2$, so $s_D := \Delta_0 - (4k - 2) \ge 0$)
1. **Branch $2j \ge k - 2$ ($Q_{1B} > 0$):** Set $s_J := 2j - (k - 2) \ge 0$. Substituting $\Delta_0 = 4k - 2 + s_D$ and $2j = k - 2 + s_J$ into $2 Q_{1B}$ gives the exact polynomial identity:
   $$\begin{aligned}
   2 Q_{1B} &= s_D(4b + 4d + 2k + 2s_J - 4) + s_J(2d + 2s_D + 6) \\
   &\quad + 2\bigl(b - (k - 4)\bigr)^2 + 8bd + 4d(k - 1 - d) + 2d(k - 1) \\
   &\quad + 2(k - 3)(8 - k) + 8.
   \end{aligned}$$
   *(Verification: expanding the $s_D = s_J = 0$ part gives $2b^2 - 4(k - 4)b + 2(k - 4)^2 + 8bd + 4dk - 4d - 4d^2 + 2dk - 2d + (-2k^2 + 22k - 48) + 8 = 2b^2 + 8bd - 4bk + 16b - 4d^2 + 6dk - 6d + 6k - 8$, which equals $2 Q_{1B}|_{s_D = s_J = 0}$ identically; $s_D$-terms are $4\beta_{II}\text{-shift} \cdot (b + j) + 4d s_D = s_D(4b + 4d + 2(k - 2 + s_J))$; $s_J$-terms are $2\beta_{II} s_J = s_J(2d + 2s_D + 6)$.)*
   Since $3 \le k \le 8$, $0 \le d \le k - 1$, $b \ge 1$, $s_D \ge 0$, and $s_J \ge 0$, every term is $\ge 0$ (and $2k - 4 \ge 2 > 0$), so $2 Q_{1B} \ge 8 > 0$, hence $Q_{1B} > 0$.
   In particular, setting $s_J = 0$ shows $Q_{1B}^{\mathrm{end}} \ge 8 > 0$!
2. **Branch $0 \le 2j \le k - 2$ ($Q_{1A} > 0$):** First evaluate $Q_{1A}$ at $j = 0$:
   $$Q_{1A}(0) = 2 s_D(b + d) + b^2 + 4bd + 4b + 2d(k - 1 - d) + d + 2 \ge 2 > 0.$$
   Now apply Sublemma 7.4.0:
   $$2(k - 2) Q_{1A}(j) = 2(k - 2 - 2j) Q_{1A}(0) + (2j) Q_{1B}^{\mathrm{end}} + 4(k - 2) j(k - 2 - 2j).$$
   Since $k - 2 \ge 1$, $k - 2 - 2j \ge 0$, $2j \ge 0$, $Q_{1A}(0) \ge 2$, and $Q_{1B}^{\mathrm{end}} \ge 8$, the right-hand side is $\ge 2(k - 2 - 2j) \cdot 2 + (2j) \cdot 8 = 4(k - 2) + 8j > 0$. Dividing by $2(k - 2) > 0$ yields $Q_{1A}(j) > 0$.

#### Regime II: $k = 9$ (where $f(9) = 34$, so $s_D := \Delta_0 - 34 \ge 0$)
Here $k - 2 = 7$ is odd, so for integer $j$: either $j \ge 4$ (i.e., $2j \ge 8$, giving $s_J = 2j - 7 \ge 1$) or $0 \le j \le 3$!
1. **Branch $2j \ge 7$ (so integer $j \ge 4$, $s_J = 2j - 7 \ge 1$):** Evaluating the exact Regime I identity at $k = 9$ (where $2(k - 3)(8 - k) + 8 = 2(6)(-1) + 8 = -4$):
   $$2 Q_{1B} = s_D(4b + 4d + 14 + 2s_J) + 2 s_J(d + s_D) + 2(b - 5)^2 + 8bd + 4d(8 - d) + 16d + (6 s_J - 4).$$
   Since $s_J \ge 1$, $6 s_J - 4 \ge 2 > 0$, and every other term is $\ge 0$ (for $0 \le d \le 8$), so $2 Q_{1B} \ge 2 > 0$, hence $Q_{1B} > 0$.
2. **Branch $2j \le 7$ (so integer $0 \le j \le 3$):**
   - At $j = 0$: from the exact formula above at $k = 9$, $Q_{1A}(0) = 2 s_D(b + d) + b^2 + 4bd + 4b + 2d(8 - d) + d + 2 \ge 2 > 0$.
   - At $j = 3$: direct expansion at $k = 9, \Delta_0 = 34 + s_D, j = 3$ gives
     $$\begin{aligned}
     Q_{1A}(3) &= b^2 + 4bd + 2b s_D - 8b - 2d^2 + 2d s_D + 23d + 6 s_D + 26 \\
     &= 2 s_D(b + d + 3) + (b - 4)^2 + 4bd + 2d(8 - d) + 7d + 10 \ge 10 > 0.
     \end{aligned}$$
   - Concavity on $0 \le j \le 3$: since $Q_{1A}(j) = c_0 + c_1 j - 4j^2$, we have the exact identity
     $$3 Q_{1A}(j) = (3 - j) Q_{1A}(0) + j Q_{1A}(3) + 12 j(3 - j).$$
     *(Check: $(3 - j)c_0 + j(c_0 + 3c_1 - 36) + 36j - 12j^2 = 3c_0 + 3c_1 j - 12j^2 = 3 Q_{1A}(j)$.)*
     For $0 \le j \le 3$, $(3 - j) \ge 0$, $j \ge 0$, $12 j(3 - j) \ge 0$, $Q_{1A}(0) \ge 2$, and $Q_{1A}(3) \ge 10$, so $3 Q_{1A}(j) \ge 2(3 - j) + 10j = 6 + 8j \ge 6 > 0$, hence $Q_{1A}(j) > 0$.

#### Regime III: $k \ge 10$ (where $f(k) = \lfloor 22k/5 \rfloor - 4$, so $s_D := 5\Delta_0 - (22k - 24) \ge 0$)
1. **Branch $2j \ge k - 2$ ($Q_{1B} > 0$):** Set $s_J := 2j - (k - 2) \ge 0$. Multiplying $Q_{1B}$ by $100$ and substituting $5\Delta_0 = 22k - 24 + s_D$ and $2j = k - 2 + s_J$ yields the exact polynomial identity in $\mathbb{Z}$:
   $$\begin{aligned}
   100 Q_{1B} &= 20 s_D(2b + 2d + k - 2 + s_J) + 10 s_J(10d + 4k + 2) \\
   &\quad + (10b - 6k + 12)^2 + 4k^2 + 84k + 16 + 400bd + 20d(19k - 10d - 43).
   \end{aligned}$$
   *(Exactness verified symbolically in `/tmp/kglplan/verify_final_sos.py` with residual `0`.)*
   Since $k \ge 10$ and $0 \le d \le k - 1$:
   - $19k - 10d - 43 \ge 19k - 10(k - 1) - 43 = 9k - 33 \ge 57 > 0$,
   - $2b + 2d + k - 2 + s_J > 0$, $10d + 4k + 2 > 0$, $(10b - 6k + 12)^2 \ge 0$, $400bd \ge 0$,
   - $4k^2 + 84k + 16 \ge 1256 > 0$.
   Therefore $100 Q_{1B} \ge 1256 > 0$, so $Q_{1B} > 0$. Setting $s_J = 0$ also gives $50 Q_{1B}^{\mathrm{end}} = 100 Q_{1B}|_{s_J = 0} \ge 1256 > 0$, hence $Q_{1B}^{\mathrm{end}} > 0$.
2. **Branch $0 \le 2j \le k - 2$ ($Q_{1A} > 0$):** First evaluate $5 Q_{1A}(0)$ with $5\Delta_0 = 22k - 24 + s_D$:
   $$5 Q_{1A}(0) = 2 s_D(b + d) + 5b^2 + 20bd + 4b(k - 2) + d(14k - 10d - 33) + 10.$$
   *(Exactness verified symbolically in `/tmp/kglplan/verify_final_sos.py` with residual `0`.)*
   Since $k \ge 10$ and $0 \le d \le k - 1$, $14k - 10d - 33 \ge 4k - 23 \ge 17 > 0$ and $k - 2 \ge 8 > 0$, so $5 Q_{1A}(0) \ge 10 > 0$, hence $Q_{1A}(0) \ge 2 > 0$.
   Applying Sublemma 7.4.0:
   $$2(k - 2) Q_{1A}(j) = 2(k - 2 - 2j) Q_{1A}(0) + (2j) Q_{1B}^{\mathrm{end}} + 4(k - 2) j(k - 2 - 2j) > 0,$$
   since $k - 2 \ge 8 > 0$, $Q_{1A}(0) > 0$, $Q_{1B}^{\mathrm{end}} > 0$, and $2(k - 2 - 2j) + 2j = 2(k - 2) > 0$. Thus $Q_{1A}(j) > 0$.

All three regimes cover all $k \ge 3$, completing the proof of Lemma 7.4! $\blacksquare$

---

### 7.5 Complete Assembly of Theorem R1 and Corollary R1a

**Proof of Theorem R1.** Let $k \ge 3$, $\Delta \ge f(k)$, $G$ be $C_{2k}$-free with $\Delta(G) \le \Delta$, and $C \subseteq E(G)$ be a strong clique. Suppose for contradiction that $|C| \ge (2k - 1)(\Delta - k + 1) + 1$.
1. By Steps 1–2 (Section 1.3), there exists $U \subseteq V$ with $|U| + T \le 2k - 1$ where $T = \mathrm{compHalfSum}((V, C), U)$.
2. If $k - 1 \le T \le 2k - 1$: since $\Delta \ge f(k) \ge 4k - 2$ and Corollary W0 (`WoodallThm4Prop k`) holds unconditionally (Section 2), Proposition 4.1(1) gives $|C| \le (2k - 1)(\Delta - k + 1)$, contradiction.
3. Thus $0 \le T \le k - 2$.
4. If $|U| \le k - 1$: Lemma 7.1 gives $|C| \le |U|\Delta + T(2T + 1) < (2k - 1)(\Delta - k + 1)$, contradiction.
5. Thus $k \le |U| \le 2k - 1$ (so $d := 2k - 1 - |U| \in \{0, \dots, k - 1\}$ and $T \le d$). Applying Section 7.2 (Mode A1, $\delta = 0$):
   - If $b = 0$: Subcase 1a ($d = 0$) or Subcase 1b ($1 \le d \le k - 1$) yields a $C_{2k}$ in $G$ via Lemmas 6.2 and 6.1, contradiction.
   - If $b \ge 1$ and $m \le 2$: Lemma 7.3 gives $2|E(F[S^*])| \ge L(f(k), 0) > 2 \ge n^*(n^* - 1) \ge 2|E(F[S^*])|$, contradiction.
   - If $b \ge 1$ and $m \ge 3$: Lemma 7.4 gives $2|E(F[S])| \ge L(f(k), 0) > (d + b)(m - 1) = (2k - 1 - m)(m - 1)$, so Lemmas 6.2 and 6.1 yield a $C_{2k}$ in $G$, contradiction.

Hence $|C| \le (2k - 1)(\Delta - k + 1)$. $\blacksquare$

**Proof of Corollary R1a.** For $3 \le k \le 9$, $f(k) = 4k - 2$ by definition, so Theorem R1 applies verbatim whenever $\Delta \ge 4k - 2$. $\blacksquare$

---

## 8. Complete Proof of Theorem R1-Stab (Linear-Gap Stability & Extremal Uniqueness at $\Delta \ge f(k) + 1$)

**Proof of Theorem R1-Stab(1) (Linear-Gap Stability).**
Let $k \ge 3$, $\Delta \ge f(k) + 1$, and set $\delta := \Delta - f(k) \ge 1$.
Check first that there is no $\mathbb{N}$-subtraction underflow in the hypothesis: since $k \ge 3$ and $\Delta \ge f(k) + 1 \ge 4k - 1$,
$$(2k - 1)(k - 1) \le 2(2k - 2)(k - 1) = (2k - 2)(2k - 2) < (2k - 2)\Delta,$$
so $(2k - 2)\Delta - (2k - 1)(k - 1) + f(k) + 1 \le |C|$ is algebraically equivalent to
$$|C| + \delta \ge (2k - 1)(\Delta - k + 1) + 1.$$
By Steps 1–2 (Section 1.3), obtain $U \subseteq V$ with $|U| + T \le 2k - 1$.
1. **Wall 1 ($k - 1 \le T \le 2k - 1$):** Impossible by Proposition 4.1(2) (which gives $|C| + \delta < (2k - 1)(\Delta - k + 1)$).
2. **Strict-Deficit ($0 \le T \le k - 2$ and $|U| \le k - 1$):** Impossible by Lemma 7.1 (which gives $|C| + \delta + (8k - 7) \le (2k - 1)(\Delta - k + 1)$).
3. **Wall 2 ($0 \le T \le k - 2$ and $k \le |U| \le 2k - 1$):** Applying Section 7.2 in **Mode Stab ($\delta = \Delta - f(k) \ge 1$)**:
   - $b \ge 1$ is impossible by the Unified Stability Reduction ($L(\Delta, \delta) \ge L(f(k), 0)$) combined with Lemma 7.3 ($m \le 2$) and Lemma 7.4 ($m \ge 3$).
   - $b = 0, 1 \le d \le k - 1$ is impossible by Subcase 1b.
   - The **only** surviving case is **$b = 0, d = 0$**, where Subcase 1a forces:
     - **(a)** $|U| = 2k - 1$,
     - **(b)** $|E(F)| = 0$, i.e., $U$ is a clique $K_{2k - 1}$ in $G$, and
     - $T = 0$.
4. **Property (c) (every edge $e \in C$ meets $U$):** Because $T = \mathrm{compHalfSum}(H, U) = 0$, `KGen.UnifiedAccounting.card_filter_avoid_U_le` gives $|\{e \in C : \forall v \in e, v \notin U\}| \le 0 \cdot 1 = 0$. Hence every $e \in C$ has at least one endpoint in $U$.
5. **Property (d) ($|N_G(w) \cap U| \le 1$ for every $w \notin U$):** Suppose for contradiction some $w \notin U$ has two distinct neighbors $x, y \in U$. List the remaining $2k - 3$ vertices of $U \setminus \{x, y\}$ in arbitrary order as $z_1, \dots, z_{2k - 3}$. Because $U$ is a clique in $G$, the list $(w, x, z_1, \dots, z_{2k - 3}, y)$ has length $2k$, pairwise distinct vertices ($w \notin U$), and all consecutive edges plus closing edge $yw$ in $E(G)$, forming a $C_{2k}$ in $G$, contradiction!
6. **Property (e) ($|\{w \notin U : uw \in C\}| \le \Delta - (2k - 2)$ for every $u \in U$):** For each $u \in U$, its $G$-neighbors contain the disjoint sets $U \setminus \{u\}$ (size $2k - 2$, since $U$ is a clique) and $\{w \notin U : uw \in C\}$. Hence $(2k - 2) + |\{w \notin U : uw \in C\}| \le \deg_G(u) \le \Delta$. $\blacksquare$

**Proof of Theorem R1-Stab(2) (Exact Extremal Uniqueness at Equality).**
Assume $|C| = (2k - 1)(\Delta - k + 1)$ with $k \ge 3$ and $\Delta \ge f(k) + 1$. Since $\Delta - f(k) \ge 1$, the hypothesis of Theorem R1-Stab(1) holds with slack $\ge 0$:
$$(2k - 2)\Delta - (2k - 1)(k - 1) + f(k) + 1 = (2k - 1)(\Delta - k + 1) - (\Delta - f(k) - 1) \le |C|.$$
Obtain $U \subseteq V$ satisfying properties (a)–(e). Partition $C = C_{\mathrm{in}} \sqcup C_{\mathrm{out}}$ into edges with both endpoints in $U$ ($C_{\mathrm{in}}$) and edges with one endpoint in $U$ and one in $V \setminus U$ ($C_{\mathrm{out}}$, using (c)). For each $u \in U$, let $B(u) := \{w \notin U : uw \in C\}$. Then:
- $|C_{\mathrm{in}}| \le \binom{|U|}{2} = (2k - 1)(k - 1)$,
- $|C_{\mathrm{out}}| \le \sum_{u \in U} |B(u)| \le (2k - 1)\bigl(\Delta - (2k - 2)\bigr)$ (by (e)).
Because $(2k - 1)(k - 1) + (2k - 1)(\Delta - (2k - 2)) = (2k - 1)(\Delta - k + 1) = |C| = |C_{\mathrm{in}}| + |C_{\mathrm{out}}|$, every inequality must be an **equality**:
1. $C_{\mathrm{in}} = E(K_U)$ (every pair of distinct vertices in $U$ is an edge in $C$);
2. $|B(u)| = \Delta + 2 - 2k \ge 2k + 1 > 0$ for every $u \in U$;
3. By (d), for every $w \notin U$, $w$ is adjacent in $C \subseteq E(G)$ to **at most one** $u \in U$, so the leaf sets $\{B(u) : u \in U\}$ are pairwise disjoint, and every $w \in B(u)$ has degree $1$ in $(V, C)$ (its unique edge in $C$ is $uw$, because by (c) no edge of $C$ lies inside $V \setminus U$).

Therefore the non-isolated vertex set $V_0 := \{v \in V : \exists w \in V, vw \in C\}$ equals $U \sqcup \bigsqcup_{u \in U} B(u)$, of cardinality $(2k - 1)(1 + (\Delta + 2 - 2k)) = (2k - 1)(\Delta + 3 - 2k)$. Fixing any bijection $e_U : \{0, \dots, 2k - 2\} \simeq U$ and, for each $u \in U$, a bijection $e_{B(u)} : \{0, \dots, \Delta + 1 - 2k\} \simeq B(u)$, the map $\varphi : \{0, \dots, (2k - 1)(\Delta + 3 - 2k) - 1\} \to V_0$ sending $i < 2k - 1$ to $e_U(i)$ and $i \ge 2k - 1$ to $e_{B(e_U(i \bmod (2k - 1)))}(\lfloor i / (2k - 1) \rfloor - 1)$ is a graph isomorphism $H_{k, \Delta} \simeq_g (V, C)[V_0]$ (identical to `KGen.StabilityUnique.iso_hairyKDelta_of_structure`, which only needs $2k - 1 \le \Delta$). $\blacksquare$

---

## 9. Complete Zero-Woodall Proof of Theorem R1-K4 ($k = 4, \Delta \ge 14$ — Milestone M1 Fallback)

To provide an **unconditional** pure-Mathlib $k = 4, \Delta \ge 14$ theorem inside Milestone M1 (completely independent of Section 2 / Woodall's theorem!), we discharge Wall 1 ($T \in \{4, 5, 6, 7\}$) for $k = 4$ directly via two elementary tools: (i) linear-tangent $K_{4, 4}$-free Kővári–Sós–Turán double counting for $T \in \{4, 5, 6\}$, and (ii) a $12$-line elementary $P_\ell$-free edge bound for $T = 7$ ($n \le 15$). Wall 2 ($T \in \{0, 1, 2, 3\}$) and strict-deficit ($|U| \le 3$) already use zero Woodall (Sections 5–7)!

### 9.1 Lemma 9.1 (Pure-$\mathbb{N}$ $K_{4, 4}$-Free KST via Discrete Tangent Lines)

**Lemma 9.1.** *Let $K = (V_K, E_K)$ be a finite simple $C_8$-free graph on $n_K$ vertices with $t := \lfloor n_K / 2 \rfloor$. Then:*
- *if $t \le 3$ ($n_K \le 7$): $|E(K)| \le t(2t + 1) \in \{0, 3, 10, 21\}$;*
- *if $t = 4$ ($n_K \le 9$): $|E(K)| \le 32$;*
- *if $t = 5$ ($n_K \le 11$): $|E(K)| \le 45$;*
- *if $t = 6$ ($n_K \le 13$): $|E(K)| \le 61$.*

**Proof.** For $t \le 3$, $|E(K)| \le \binom{2t + 1}{2} = t(2t + 1)$ trivially. Now suppose $t \in \{4, 5, 6\}$ (so $n_K \le 2t + 1 \in \{9, 11, 13\}$).
Because $K$ is $C_8$-free, $K$ contains no $K_{4, 4}$ (`KGen.Step5Bipartite.complete_bipartite_isCycle_two_mul` at $k = 4$). Hence for every $4$-element subset $S \subseteq V_K$, the common neighborhood $N_K(S) := \{v \in V_K : \forall s \in S, vs \in E(K)\}$ (automatically disjoint from $S$ because $K$ is loopless!) satisfies $|N_K(S)| \le 3$. Double-counting pairs $(v, S)$ with $v \in V_K$, $S \subseteq N_K(v)$, and $|S| = 4$ gives:
$$\sum_{v \in V_K} \binom{\deg_K(v)}{4} = \sum_{S \in \binom{V_K}{4}} |N_K(S)| \le 3\binom{n_K}{4}.$$
Next observe the discrete-convexity tangent inequality for any $d_0 \in \mathbb{N}$ and all $d \in \mathbb{N}$:
$$\binom{d}{4} + \left(d_0 \binom{d_0}{3} - \binom{d_0}{4}\right) \ge \binom{d_0}{3} d,$$
which holds for all $d \in \mathbb{N}$ because the first differences $\Delta_d \binom{d}{4} = \binom{d}{3}$ are non-decreasing in $d$ (strictly $\le \binom{d_0}{3}$ for $d < d_0$, equal at $d = d_0$, and $\ge \binom{d_0}{3}$ for $d \ge d_0$). Explicitly for our three tangent points $d_0 \in \{7, 8, 9\}$:
- **$t = 4$ ($n_K \le 9$, $d_0 = 7$):** $\binom{7}{3} = 35$, $7 \cdot 35 - \binom{7}{4} = 245 - 35 = 210$, so $\binom{d}{4} + 210 \ge 35 d$ for all $d \in \mathbb{N}$ (check $d = 0..6$: $210 \ge 35 d$; $d = 7$: $245 = 245$; $d = 8$: $280 = 280$; for $d \ge 8$, $\binom{d+1}{4} - \binom{d}{4} = \binom{d}{3} \ge 56 > 35$). Summing over $v \in V_K$:
  $$70|E(K)| = 35 \sum_{v \in V_K} \deg_K(v) \le \sum_{v \in V_K} \binom{\deg_K(v)}{4} + 210 n_K \le 3\binom{n_K}{4} + 210 n_K \le 3\binom{9}{4} + 210(9) = 378 + 1890 = 2268,$$
  so $|E(K)| \le \lfloor 2268 / 70 \rfloor = 32$.
- **$t = 5$ ($n_K \le 11$, $d_0 = 8$):** $\binom{8}{3} = 56$, $8 \cdot 56 - \binom{8}{4} = 448 - 70 = 378$, so $\binom{d}{4} + 378 \ge 56 d$ for all $d \in \mathbb{N}$ (check $d = 0..6$: $378 \ge 56 d$; $d = 7$: $35 + 378 = 413 \ge 392$; $d = 8$: $448 = 448$; $d = 9$: $504 = 504$; for $d \ge 9$, $\binom{d}{3} \ge 84 > 56$). Summing over $v \in V_K$:
  $$112|E(K)| \le 3\binom{11}{4} + 378(11) = 990 + 4158 = 5148 \implies |E(K)| \le \left\lfloor \frac{5148}{112} \right\rfloor = 45.$$
- **$t = 6$ ($n_K \le 13$, $d_0 = 9$):** $\binom{9}{3} = 84$, $9 \cdot 84 - \binom{9}{4} = 756 - 126 = 630$, so $\binom{d}{4} + 630 \ge 84 d$ for all $d \in \mathbb{N}$ (check $d = 0..7$: $630 \ge 84 d$; $d = 8$: $70 + 630 = 700 \ge 672$; $d = 9$: $756 = 756$; $d = 10$: $840 = 840$; for $d \ge 10$, $\binom{d}{3} \ge 120 > 84$). Summing over $v \in V_K$:
  $$168|E(K)| \le 3\binom{13}{4} + 630(13) = 2145 + 8190 = 10335 \implies |E(K)| \le \left\lfloor \frac{10335}{168} \right\rfloor = 61. \quad \blacksquare$$

---

### 9.2 Lemma 9.2 (12-Line Elementary $P_\ell$-Free Edge Bound and $n \le 15$ $C_8$-Free Bound)

**Lemma 9.2 (Elementary $P_\ell$-Free Edge Bound).** *Let $\ell \ge 2$ and let $J = (V_J, E_J)$ be a finite simple graph on $n$ vertices containing no simple path on $\ell$ vertices. Then*
$$2|E(J)| \le (\ell - 2) n.$$

**Proof (by strong induction on $n \ge 0$).**
- **Base case $n = 0$:** $0 \le 0$.
- **Base case $\ell = 2$:** $J$ has no $2$-vertex path (no edge), so $2|E(J)| = 0 \le 0$.
- **Inductive step ($n \ge 1, \ell \ge 3$):** Let $P = (u_1, u_2, \dots, u_p)$ be a **longest** simple path in $J$. Since $J$ is $P_\ell$-free, $1 \le p \le \ell - 1$. By maximality of $P$, $N_J(u_1) \subseteq \{u_2, \dots, u_p\}$ and $N_J(u_p) \subseteq \{u_1, \dots, u_{p-1}\}$.
  - **Case 1 ($p = 1$):** Then $\deg_J(u_1) = 0$. Deleting $u_1$ gives $2|E(J)| = 2|E(J - u_1)| \le (\ell - 2)(n - 1) \le (\ell - 2)n$.
  - **Case 2 ($p = 2$):** Neither $u_1$ nor $u_2$ has any neighbor outside $\{u_1, u_2\}$, so $V(P) = \{u_1, u_2\}$ is an isolated component with $2|E(J[V(P)])| = 2 \le 2(\ell - 2)$ (since $\ell \ge 3$). By IH on $J - V(P)$ ($n - 2$ vertices):
    $$2|E(J)| = 2 + 2|E(J - V(P))| \le 2(\ell - 2) + (\ell - 2)(n - 2) = (\ell - 2)n.$$
  - **Case 3 ($p \ge 3$ and $2\deg_J(u_1) \le p - 1$):** Since $p - 1 \le \ell - 2$, deleting $u_1$ and applying IH to $J - u_1$ gives
    $$2|E(J)| = 2|E(J - u_1)| + 2\deg_J(u_1) \le (\ell - 2)(n - 1) + (\ell - 2) = (\ell - 2)n.$$
  - **Case 4 ($p \ge 3$ and $2\deg_J(u_p) \le p - 1$):** Deleting $u_p$ gives $2|E(J)| = 2|E(J - u_p)| + 2\deg_J(u_p) \le (\ell - 2)(n - 1) + (\ell - 2) = (\ell - 2)n$.
  - **Case 5 ($p \ge 3$, $2\deg_J(u_1) \ge p$, and $2\deg_J(u_p) \ge p$):** Then $\deg_J(u_1) + \deg_J(u_p) \ge p$. Let $A := \{i \in \{2, \dots, p\} : u_1 u_i \in E_J\}$ ($|A| = \deg_J(u_1)$) and $B^+ := \{j + 1 : j \in \{1, \dots, p - 1\},\; u_p u_j \in E_J\} \subseteq \{2, \dots, p\}$ ($|B^+| = \deg_J(u_p)$). Since $|A| + |B^+| \ge p > p - 1 = |\{2, \dots, p\}|$, there exists $i \in A \cap B^+$, so $u_1 u_i \in E_J$ and $u_p u_{i-1} \in E_J$.
    - If $i = p$: $(u_1, u_2, \dots, u_p)$ is a simple cycle $C$ on all $p$ vertices $V(P)$.
    - If $2 \le i \le p - 1$: $(u_1, u_i, u_{i+1}, \dots, u_p, u_{i-1}, u_{i-2}, \dots, u_2)$ is a simple cycle $C$ on all $p$ vertices $V(P)$.
    No vertex $w \in V_J \setminus V(P)$ can be adjacent to any vertex $x \in V(P)$ (otherwise $w \to x$ followed around $C$ gives a simple path on $p + 1$ vertices, contradicting maximality of $P$). Thus every edge of $J$ lies either inside $V(P)$ (at most $p(p - 1)/2$ edges) or inside $V_J \setminus V(P)$. Applying IH to $J - V(P)$ ($n - p$ vertices) and using $p - 1 \le \ell - 2$:
    $$2|E(J)| = 2|E(J[V(P)])| + 2|E(J - V(P))| \le p(p - 1) + (\ell - 2)(n - p) \le (\ell - 2)p + (\ell - 2)(n - p) = (\ell - 2)n. \quad \blacksquare$$

**Corollary 9.3 ($n \le 15$ $C_8$-Free Bound and Zero-Woodall Theorem R1-K4).**
1. *Every $C_8$-free finite simple graph $K$ on $n_K \le 15$ vertices satisfies $|E(K)| \le 75$.*
2. *Define $h_{K4}(0..7) := [0, 3, 10, 21, 32, 45, 61, 75]$. Then $h_{K4}$ is superadditive on $a + b \le 7$, every $C_8$-free graph $K$ with $t = \lfloor |V_K|/2 \rfloor \le 7$ has $|E(K)| \le h_{K4}(t)$, and for all $\Delta \ge 14$ and $T \in \{4, 5, 6, 7\}$ with $|U| + T \le 7$:*
   $$|U|\Delta + h_{K4}(T) + T(\Delta - 14) \le 7(\Delta - 3) - 2 < 7(\Delta - 3).$$
   *Combined with Wall 2 (Sections 5–7 at $k = 4$, which uses zero Woodall!), this proves Theorem R1-K4 ($\omega'_2(G) \le 7(\Delta - 3)$ for all $\Delta \ge 14$, plus stability/uniqueness for $\Delta \ge 15$) unconditionally without Woodall's theorem!*

**Proof.**
1. If $\deg_K(v) \le 10$ for every $v \in V_K$: $2|E(K)| = \sum_{v} \deg_K(v) \le 15 \cdot 10 = 150 \implies |E(K)| \le 75$.
   Otherwise pick $v \in V_K$ with $d := \deg_K(v) \ge 11$ (so $11 \le d \le n_K - 1 \le 14$). Let $N := N_K(v)$ ($|N| = d$) and $R := V_K \setminus (\{v\} \cup N)$ ($r := |R| = n_K - 1 - d \le 14 - d \in \{0, 1, 2, 3\}$). Because $K$ is $C_8$-free, the induced subgraph $K[N]$ contains no $7$-vertex simple path $P_7$ (joining both endpoints of a $P_7$ in $N$ to $v$ forms a $C_8$ in $K$). By Lemma 9.2 at $\ell = 7$, $|E(K[N])| \le \lfloor 5d / 2 \rfloor$. Summing edges incident to $v$ ($d$), inside $N$ ($\le \lfloor 5d/2 \rfloor$), between $N$ and $R$ ($\le dr$), and inside $R$ ($\le \binom{r}{2}$):
   $$|E(K)| \le d + \left\lfloor \frac{5d}{2} \right\rfloor + d(14 - d) + \binom{14 - d}{2}.$$
   Checking all four integers $d \in \{11, 12, 13, 14\}$:
   - $d = 11$ ($r \le 3$): $11 + 27 + 33 + 3 = 74 \le 75$;
   - $d = 12$ ($r \le 2$): $12 + 30 + 24 + 1 = 67 \le 75$;
   - $d = 13$ ($r \le 1$): $13 + 32 + 13 + 0 = 58 \le 75$;
   - $d = 14$ ($r = 0$): $14 + 35 + 0 + 0 = 49 \le 75$.
   Hence $|E(K)| \le 75$ in all cases!
2. Superadditivity $h_{K4}(a) + h_{K4}(b) \le h_{K4}(a + b)$ for $0 \le a \le b$ and $a + b \le 7$:
   - $a = 0$: equality.
   - $a + b \le 3$: $a(2a + 1) + b(2b + 1) + 4ab = (a + b)(2(a + b) + 1)$.
   - $a + b = 4$: $3 + 21 = 24 \le 32$; $10 + 10 = 20 \le 32$.
   - $a + b = 5$: $3 + 32 = 35 \le 45$; $10 + 21 = 31 \le 45$.
   - $a + b = 6$: $3 + 45 = 48 \le 61$; $10 + 32 = 42 \le 61$; $21 + 21 = 42 \le 61$.
   - $a + b = 7$: $3 + 61 = 64 \le 75$; $10 + 45 = 55 \le 75$; $21 + 32 = 53 \le 75$.
   Finally, for $T \in \{4, 5, 6, 7\}$ and $|U| \le 7 - T$:
   - $T = 4$: $3\Delta + 32 + 4(\Delta - 14) = 7\Delta - 24 = 7(\Delta - 3) - 3$;
   - $T = 5$: $2\Delta + 45 + 5(\Delta - 14) = 7\Delta - 25 = 7(\Delta - 3) - 4$;
   - $T = 6$: $1\Delta + 61 + 6(\Delta - 14) = 7\Delta - 23 = 7(\Delta - 3) - 2$;
   - $T = 7$: $0\Delta + 75 + 7(\Delta - 14) = 7\Delta - 23 = 7(\Delta - 3) - 2$.
   Every branch leaves slack $\ge 2 + T(\Delta - 14)$! $\blacksquare$

---

## 10. Summary of Independent Numerical, Symbolic, Exhaustive, and PySAT Verification (`/tmp/kglplan/`)

All scripts ran under `nice -n 19`, `timeout 600`, `ulimit -v 1500000` (Python 3 / SymPy / NetworkX / PySAT CaDiCaL 1.9.5):

| Script (`/tmp/kglplan/...`) | Scope Checked | Result |
|---|---|---|
| `verify_r1_arith.py` | Wall 1 CPW superadditivity + exact factorization; Strict-deficit; Wall 2 $b = 0$ and $b \ge 1$ (A1 and Stability $s \in \{1, 10\}$) over **all $k = 3, \dots, 200$**; $k = 4$ KST + $n = 15$ $P_7$-free | **0 failures** across all $k = 3..200$; $\min \beta^* = 3$ |
| `check_exact_fk.py` & `check_k3_24.py` | Exact minimum $\Delta$ for Route R1 (A1 and Stability) over $k = 3, \dots, 34$ and $f_5$ over $k = 3, \dots, 200$ | Caught `KGLOW.md` off-by-one at $k \in \{8, 9\}$ (`31, 35` vs exact `30, 34 = 4k - 2`); confirmed $f(k) = \text{if } k \le 9 \text{ then } 4k - 2 \text{ else } \lfloor 22k/5 \rfloor - 4$ is exact `4k - 2` for $3 \le k \le 9$ and `0` failures for $k = 3..200$ |
| `test_no_split_k10.py` | Verified elimination of `10(b + d + j) ≤ 11k` split across **all $k = 3, \dots, 200$** (coarse $T \le d$ and exact $T \le \min(d, k - 2)$) | **0 failures** for $m \ge 3$ (`min margin = 11` for $k = 10..200$) and $m \le 2$ (`min margin = 344`); **0 failures** at $k = 3..9, \Delta = 4k - 2$ |
| `verify_final_sos.py` & `verify_uniform_k39.py` | SymPy exact symbolic residual check of every sum-of-squares and concavity identity in Lemmas 7.1, 7.3, 7.4 (Regimes I, II, III) | **Exact residual `0`** on every identity |
| `exhaustive_small_k345.py` | Exhaustive integer audit at $k \in \{3, 4, 5\}$ for $\Delta \in \{f(k) - 2, f(k) - 1, f(k), f(k) + 1\}$; full Staircase pipeline on **all $33$ non-complete $5$-vertex graphs** ($k = 3, \Delta = 10$) and **all $1{,}043$ non-complete $7$-vertex graphs** ($k = 4, \Delta = 14$) $\times 3$ adversarial $e$-vectors | **3,228 / 3,228 PASS**; confirmed Wall 1 slack $= 0$ sharply at $\Delta = 4k - 2$ and $< 0$ at $\Delta = 4k - 3$ |
| `verify_woodall_small.py` | PySAT CEGAR exhaustive verification of Woodall's theorem (`|E| > ⌊n²/4⌋ ⇒ C_ℓ`) for $n = 3, \dots, 10$ and all $3 \le \ell \le \lfloor (n + 3)/2 \rfloor$ (incl. $n = 9, \ell = 6$ in `1,339` iters and $n = 10, \ell = 6$ in `2,614` iters) | **100% UNSAT** inside Woodall range; sharp counterexamples confirmed at $\ell = \lfloor (n+3)/2 \rfloor + 1$ for odd $n \in \{5, 7, 9\}$ |
| `verify_woodall_proof_steps.py` | Direct constructive execution & cycle verification of Lemma W2 (all `856` atlas + random graphs) and Lemma W4 Vine + Fan-Path + Min-Gap 2-Opt (`1,484` paths across 2-connected atlas + random + ladder graphs, incl. `150` Case A vines and `540` Case B overlaps) | **0 failures** (`856 / 856` W2, `1,484 / 1,484` W4 constructive cycles verified simple and $\ge \min(p, |S_1| + |S_2|)$) |
