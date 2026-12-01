Write-up for Lean 4 formalization; NOT Lean-verified yet; no claim beyond cited verified inputs.

# Complete Proof of Target Theorem 1C: Strong Clique Number of $C_6$-Free Graphs for $\Delta \ge 8$ (Merged Tier 2+3)

- **Date:** 2026-11-29 (PST)
- **Target Result (Theorem 1C, Merged Tier 2+3 Pushdown):** Every finite simple $C_6$-free graph $G = (V, E)$ with maximum degree $\Delta(G) \le \Delta$ and $\Delta \ge 8$ satisfies
  $$\omega'_2(G) \le 5(\Delta - 2) = 5\Delta - 10 = (2k - 1)(\Delta - k + 1)\Big|_{k=3}.$$
- **Verified Lean-Checked Baselines Built Upon (Strict Read-Only):**
  - `CCKP43` (PR #188, verified `8/8 OK`): Corrected CCKP Lemma 4.3 (`k = 3`, $\mu(H) \le 5$);
  - `LD3` ([ld3/PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md), `STRC6/ld3/src/LD3/*.lean`, PR #204, verified `10/10 OK`): Theorem 1A ($\Delta \ge 11$);
  - `LD10` ([ld10/PROOF_1B_D10.md](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md), `STRC6/ld10/src/LD10/*.lean`, verified `PASS` in [ld10/VERIFY_1B.md](file:///workspace/research/STRC6/ld10/VERIFY_1B.md)): Theorem 1B ($\Delta \ge 10$, including permanent `LD10.case_U_eq_4_k3_killer` valid for all $\Delta \ge 7$ and `LD10.u5_compl_nbr_sum_bound_strong`).
- **Design & Adversarial Review Inputs Applied:**
  - [d6/PUSHDOWN_DESIGN.md](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md) (Tiers `P9-*` / `P8-*`);
  - [d6/PDREV.md](file:///workspace/research/STRC6/d6/PDREV.md) (independent adversarial review — both fixes applied: corrected `P8-A` Tool (2) bipartite cap `2 if d - s ≥ 2 else 1` and corrected `P9-C` center rule `c ∈ B` minimizing `e_c`, breaking ties by maximizing `d_c + c_c`, plus strictly symbolic non-`decide` algebraic proofs eliminating graph enumeration for both `P8-C` and `P8-D`);
  - [d6/FEASIBILITY_CRITIQUE.md](file:///workspace/research/STRC6/d6/FEASIBILITY_CRITIQUE.md).
- **Companion Lean 4 Plan:** [PLAN_1C.md](file:///workspace/research/STRC6/ld8/PLAN_1C.md) (new package `LD8` importing unchanged verified `LD3`/`LD10` modules; zero edits to `cckp43`, `ld3`, `ld10`).
- **Granularity & Integer Discipline:** Every new lemma is proved in full, subtraction-free in $\mathbb{N}$ where needed for Lean 4, explicitly accounting for all non-$H$ $G$-edges, ambient complement sets (Finding F7), and simple 6-cycle vertex distinctness, with **zero** large-type kernel `decide`, **zero** SAT solvers in the proof, and **zero** 7-graph or 34-graph case enumeration.

---

## 1. Exact Statement, Sharpness at $\Delta \ge 8$, and Exhaustive Audit of Every $\Delta \ge 9$ / $\Delta \ge 10$ Barrier in `PROOF_1A` / `PROOF_1B_D10`

### 1.1 Definitions and Exact Statement of Theorem 1C

All graph-theoretic definitions ($G = (V, E)$, $\Delta(G)$, subgraph $C_6$-freeness with chords allowed, strong clique $S \subseteq E(G)$ via $\operatorname{dist}_{L(G)}(e_1, e_2) \le 2$, ambient spanning subgraph $H := (V, S)$ on $V$ per Finding F7, $\mu(H)$, $H - U$, $\mathrm{comp}(H - U)$, $t_C := \lfloor |V(C)| / 2 \rfloor$, complement $\overline{G[U]}$, $\bar{d}_x$) are reused verbatim from [ld3/PROOF_1A.md §1.1](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L22-L52) and [ld10/PROOF_1B_D10.md §1.1](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md#L21-L29).

> **Theorem 1C ($C_6$-Free Strong Clique Bound for $\Delta \ge 8$).**  
> Let $\Delta \ge 8$ be an integer, let $G = (V, E)$ be a finite simple $C_6$-free graph with maximum degree $\Delta(G) \le \Delta$, and let $S \subseteq E(G)$ be any strong clique of $G$. Then
> $$|S| \le 5(\Delta - 2) = 5\Delta - 10.$$
> In particular, for every finite simple $C_6$-free graph $G$ with $\Delta(G) \ge 8$, $\omega'_2(G) \le 5\Delta(G) - 10$.

**Hypotheses NOT assumed:** Connectivity of $G$ or $H$, exact equality $\Delta(G) = \Delta$, maximality of $S$, vertex-inducedness of $H$ in $G$, or $V \neq \emptyset$. For $\Delta \ge 8$, $5\Delta \ge 40 \ge 10$, so $5\Delta - 10 = 5(\Delta - 2)$ has zero $\mathbb{N}$-subtraction truncation.

### 1.2 Sharpness Witness for Every $\Delta \ge 8$ (Including $\Delta = 8$ and $\Delta = 9$)

The **hairy $K_5$** family $H_{3, \Delta}$ ([ld3/PROOF_1A.md §1.3](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L63-L73), verified for $\Delta \ge 5$ core degree in `LD10/Sanity.lean:58`) has $|V(H_{3, \Delta})| = 5(\Delta - 3)$ vertices ($5$ core clique vertices + $p = \Delta - 4$ pendant leaves per core vertex), exact $\Delta(H_{3, \Delta}) = \Delta$, is $C_6$-free (every cycle vertex has degree $\ge 2$ and hence lies in the $5$-vertex core), and has strong clique $S = E(H_{3, \Delta})$ of size $\binom{5}{2} + 5(\Delta - 4) = 5\Delta - 10$:
- **Concrete boundary instance $\Delta = 8$:** $H_{3, 8}$ has $|V| = 5(8 - 3) = 25$ vertices ($5$ core + $20$ leaves, $4$ per core vertex), $\Delta(H_{3, 8}) = 8$, and $|S| = 10 + 20 = 30 = 5(8) - 10$.
- **Concrete boundary instance $\Delta = 9$:** $H_{3, 9}$ has $|V| = 5(9 - 3) = 30$ vertices ($5$ core + $25$ leaves, $5$ per core vertex), $\Delta(H_{3, 9}) = 9$, and $|S| = 10 + 25 = 35 = 5(9) - 10$.

### 1.3 Complete Audit: Every Place Where `PROOF_1A.md` / `PROOF_1B_D10.md` (and `LD3` / `LD10`) Use $\Delta \ge 9$ or $\Delta \ge 10$

Auditing every section and inequality across [ld3/PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md) (L1–535), [ld10/PROOF_1B_D10.md](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md) (L1–430), `LD3/*.lean`, and `LD10/*.lean`, the following table is **exhaustive**: every item NOT marked as a barrier already holds verbatim for $\Delta \ge 8$ (and is reused directly from read-only `LD3`/`LD10`).

| Citation (`PROOF_1A` / `PROOF_1B_D10`) | Verified Lean Counterpart (`file:line`) | Exact $\Delta$-Inequality Used | Sharpest $\Delta$ Valid Verbatim | Status at $\Delta = 9$ / $\Delta = 8$ | Barrier ID |
|---|---|---|---|---|---|
| `1A` §1.2–1.3 (`L56–73`); `1B` §1.2–1.3 (`L33–48`) | `LD10/Main.lean:22,54,71,83`; `LD10/Sanity.lean:58,137` | $5\Delta \ge 10$ ($\Delta \ge 2$); sharpness $H_{3,\Delta}$ needs $\Delta \ge 5$ (`hairyK5Delta_degree_core` already takes `5 ≤ Δ`) | **$\Delta \ge 5$** | **Reused** (re-wrap `Main`/`Sanity` at `8 ≤ Δ`) | — |
| `1A` §2 Lemma 2.1 (`L79–82`); `1B` §2 (`L59`) | `LD3.matchingNumber_le_five` (`LD3/Defs.lean:146`) | None ($\mu(H) \le 5$ via `CCKP43`) | **All $\Delta \ge 1$** | **Reused verbatim** | — |
| `1A` §3 Prop. 3.1 – Cor. 3.4 (`L96–162`); `1B` §2 (`L60`) | `LD3.tutte_berge_exists` (`LD3/TutteBerge.lean:265`) | None ($|U| + \sum t_C = \mu(H) \le 5$) | **All $\Delta \ge 1$** | **Reused verbatim** | — |
| `1A` §4 Lemmas 4.1–4.3, Prop. 4.4 (`L172–221`); `1B` §2 (`L61–64`) | `LD3/CommonC6.lean:17, 46, 124, 248` (`K33`, `P3_weak`, `step5`, `card_inter_tri_bound`) | None ($\Delta$-independent) | **All $\Delta \ge 1$** | **Reused verbatim** | — |
| **`1A` §5 Thm. 5.5 (`L300`)**; `1B` §2 (`L65`), §5 (`L413`) | `LD3.case_U_le_3` (`LD3/KST.lean:242, 263–266`) | $\|U\| = 0, d = 5$: $h(5) = 36 \le 5\Delta - 10 \iff 46 \le 5\Delta$ | **$\Delta \ge 10$** | **FAILS** at $\Delta = 9$ ($36 > 35$) & $\Delta = 8$ ($36 > 30$) | **Barrier 1A (`P8-A`)** |
| **`1A` §5 Thm. 5.5 (`L301`)**; `1B` §2 (`L65`), §5 (`L414`) | `LD3.case_U_le_3` (`LD3/KST.lean:242, 267–270`) | $\|U\| = 1, d = 4$: $\Delta + h(4) = \Delta + 26 \le 5\Delta - 10 \iff 36 \le 4\Delta$ | **$\Delta \ge 9$** | Passes $\Delta = 9$ ($35 \le 35$); **FAILS** at $\Delta = 8$ ($34 > 30$) | **Barrier 1B (`P8-A`)** |
| **`1A` §5 Thm. 5.5 (`L302`)**; `1B` §2 (`L65`), §5 (`L415`) | `LD3.case_U_le_3` (`LD3/KST.lean:242, 271–273`) | $\|U\| = 2, d = 3$: $2\Delta + h(3) = 2\Delta + 17 \le 5\Delta - 10 \iff 27 \le 3\Delta$ | **$\Delta \ge 9$** | Passes $\Delta = 9$ ($35 \le 35$); **FAILS** at $\Delta = 8$ ($33 > 30$) | **Barrier 1C (`P8-A`)** |
| **`1A` §5 Thm. 5.5 (`L303`)**; `1B` §2 (`L65`), §5 (`L416`) | `LD3.case_U_le_3` (`LD3/KST.lean:242, 274–276`) | $\|U\| = 3, d = 2$: $3\Delta + h(2) = 3\Delta + 10 \le 5\Delta - 10 \iff 20 \le 2\Delta$ | **$\Delta \ge 10$** | **FAILS** at $\Delta = 9$ ($37 > 35$) & $\Delta = 8$ ($34 > 30$) | **Barrier 2 (`P8-B`)** |
| `1B` §3.1–3.3 Lemmas B1–B6, Thm. B7 (`L85–255`) | `LD10/CaseU4_K3.lean` (`case_U_eq_4_k3_killer` takes `7 ≤ Δ`) | $\|U\| = 4, H[C_0] \cong K_3$: $\max(2\Delta+10, \Delta+18, 25) \le 5\Delta - 10$ | **$\Delta \ge 7$** | **Reused verbatim** at $\Delta \ge 8$! | — |
| `1A` §6.2 Lemmas 6.1(1)–(2), 6.2 (`L327–365`); `1B` §2 (`L67–68`) | `LD3.k3_u4_accounting`, `LD3.u4_triple_inter_bound` (`LD3/CaseU4.lean:124, 271`) | None ($\Delta$-independent) | **All $\Delta \ge 1$** | **Reused verbatim** | — |
| **`1A` §6.1 (`L318`)**; **`1B` §3.4 Thm. B8 Subcase 4.0 (`L266–268`)** | `LD10/CaseU4_D10.lean:62–65` | $\|U\| = 4, \sum t_C = 0$: $4\Delta \le 5\Delta - 10 \iff 10 \le \Delta$ | **$\Delta \ge 10$** | **FAILS** at $\Delta = 9$ ($36 > 35$) & $\Delta = 8$ ($32 > 30$) | **Barrier 3A (`P8-C`)** |
| **`1A` §6.2 Thm. 6.3 (`L374, L380`)**; **`1B` §3.4 Thm. B8 Branch 2 (`L275–281`)** | `LD10/CaseU4_D10.lean:100–103, 177, 270` | $\|U\| = 4, \|E(H[C_0])\| \le 2$: budget $\Delta + \|E(G[U])\| + m_{\mathrm{ex}} + e \le 11$ gives $\le 1$ only for **$\Delta \ge 10$**; Subcase 4.1B ($\Delta \le \|Y\| + 7 \implies \|Y\| \ge 3$) also requires **$\Delta \ge 10$** (Subcase 4.1A works for $\Delta \ge 8$) | **$\Delta \ge 10$** | **FAILS** at $\Delta = 9$ (budget $\le 2$) & $\Delta = 8$ (budget $\le 3$) | **Barrier 3B (`P8-C`)** |
| `1A` §7.1 Lemma 7.1 (`L392–411`); `1B` §2 (`L69`) | `LD3.step4_u5_accounting` (`LD3/CaseU5_Accounting.lean:57`) | $5\Delta \ge 10$ ($\Delta \ge 2$; $\Delta$-free in Lean) | **$\Delta \ge 2$** | **Reused verbatim** | — |
| `1A` §7.2 Lemma 7.2 (`L415–426`); `1B` §2 (`L70`) | `LD3.case_U5_compl_maxdeg_le_one` (`LD3/CaseU5_Accounting.lean:208`, takes `6 ≤ Δ`) | $\|U\| = 5, \Delta(\overline{G[U]}) \le 1$: $\Delta - 5 \ge 1$ | **$\Delta \ge 6$** | **Reused verbatim** at $\Delta \ge 8$! | — |
| `1A` §7.3 Lemma 7.3 (`L432–445`); `1B` §2 (`L71`) | `LD3.u5_p3weak_trigger` (`LD3/CaseU5_Accounting.lean:415`, takes `7 ≤ Δ`) | $\Delta \ge 7$ conditional on $M_a + M_b + 3 \le \Delta + d_c$ | **$\Delta \ge 7$** | **Reused verbatim** at $\Delta \ge 8$! | — |
| `1B` §4.1 Lemma B9 (`L296–318`) | `LD10.u5_compl_nbr_sum_bound_strong` (`LD10/CaseU5_SumBound.lean:79`) | None (strengthened in §5 below by retaining $+2\sum_{r \in R} e_r$ and exact $\mathrm{nec}(R, R)$) | **All $\Delta \ge 1$** | **Reused / sharpened** | — |
| **`1B` §4.2–4.3 Lemma B10 & Thm. B11 (`L324–400`)** | `LD10/CaseU5_Algebra_D10.lean:16, 165, 405–440` | $\|U\| = 5, B \neq \emptyset$: proves $M_a + M_b \le d_c + 7$, triggering `u5_p3weak_trigger` ($d_c + 7 + 3 \le \Delta + d_c$) only for **$\Delta \ge 10$** | **$\Delta \ge 10$** | **FAILS** at $\Delta = 9$ (needs $\le d_c + 6$) & $\Delta = 8$ (needs $\le d_c + 5$ or `P3+u`) | **Barrier 4 (`P8-D`)** |

**Completeness conclusion:** Every single $\Delta \ge 9$ or $\Delta \ge 10$ barrier in `PROOF_1A.md` and `PROOF_1B_D10.md` falls strictly into **four** self-contained barriers:
1. **Barrier 1 (`P8-A`, §2):** $|U| \in \{0, 1, 2\}$ ($C_6$-free component edge bounds $h'' = (0, 3, 10, 14, 22, 30)$ for $n \le 2t + 1$, replacing `LD3.KST` for $|U| \le 2$).
2. **Barrier 2 (`P8-B`, §3):** $|U| = 3$ (complement classification of $5$-vertex graphs with $\ge 7$ edges, general `ExtR3` criterion verified on only $2$ minimal subgraphs $F_1, F_2$, and closure of the $2$ surviving $7$-edge graphs $K_2 \vee \overline{K_3}$ and $K_4 + \text{pendant}$ at $\Delta = 8$).
3. **Barrier 3 (`P8-C` & `P9-C`, §4):** $|U| = 4$ with $H[C_0] \not\cong K_3$ (unifying $\sum t_C = 0$ and $\sum t_C = 1, |E(H[C_0])| \le 2$ into $|E(G[U])| + e \le 11 - \Delta \le 3$; closed at $\Delta \ge 9$ by `PDREV`'s corrected `P9-C` center rule, and closed **algebraically with zero 7-graph enumeration** for ALL $\Delta \ge 8$ by our $|B| = 1$ `P3+u` / $|B| \ge 2$ $B_{\mathrm{ok}}$-center proof!).
4. **Barrier 4 (`P8-D`, §5):** $|U| = 5$ with $B \neq \emptyset$ (closed **algebraically with zero 34-graph enumeration, zero `Ham`, zero `2K2`, zero `comp_tri`** for ALL $\Delta \ge 8$ using only `LD3.u5_p3weak_trigger` + `P3_plus_u_C6` + exact double counting!).

*(Sections 2–6 follow incrementally below.)*

---

## 2. Barrier 1 (`P8-A`): Elementary $C_6$-Free Edge Bounds $h'' = (0, 3, 10, 14, 22, 30)$ and Resolution of $|U| \in \{0, 1, 2\}$ for $\Delta \ge 8$

To replace `LD3.KST` (`h = (0, 3, 10, 17, 26, 36)`) for $|U| \in \{0, 1, 2\}$, we prove the sharper $C_6$-free component edge bounds $h'' = (0, 3, 10, 14, 22, 30)$ for $n \le 2t + 1$ ($t \in \{0, \dots, 5\}$) via three self-contained elementary tools, incorporating `PDREV.md`'s 1-line fix to Tool (2).

### 2.1 Tool (1): Exact $P_5$-Free Edge Bound (Zero Tree / Erdős–Gallai Imports)

**Lemma C1 (`conn_p5free_edges_le_card`).**  
*Let $K = (W, E)$ be a connected finite simple graph on $m = |W| \ge 5$ vertices containing no $5$-vertex simple path $P_5$ (i.e., no five pairwise distinct $u_0, u_1, u_2, u_3, u_4 \in W$ with $u_i u_{i+1} \in E$ for $0 \le i \le 3$). Then*
$$|E(K)| \le m.$$

*Proof.* Split on whether $K$ contains a $4$-vertex simple path $P_4$:

- **Case 1 ($K$ contains no $P_4$):** Since $m \ge 5 \ge 2$ and $K$ is connected, $K$ has at least one edge $uv \in E$. Since $m \ge 3$ and $K$ is connected, some vertex $w \in W \setminus \{u, v\}$ is adjacent to $u$ or $v$; without loss of generality (swapping $u, v$ if needed), $uw \in E$, giving a $P_3$ $(v, u, w)$.
  We claim that **every edge $xy \in E$ is incident to $u$** (i.e., $x = u \lor y = u$). Suppose for contradiction that $xy \in E$ with $x \neq u$ and $y \neq u$ (and $x \neq y$ by looplessness):
  1. *If $\{x, y\} = \{v, w\}$:* Then $\{u, v, w\}$ is a triangle. Because $m \ge 5 > 3$ and $K$ is connected, there exists $z \in W \setminus \{u, v, w\}$ adjacent to at least one vertex of $\{u, v, w\}$. By symmetry of the triangle $\{u, v, w\}$, say $zu \in E$; then $(z, u, v, w)$ is a simple $P_4$, contradiction!
  2. *If $|\{x, y\} \cap \{v, w\}| = 1$:* Without loss of generality $x = v$ and $y \notin \{u, v, w\}$. Then $(y, v, u, w)$ is a simple $P_4$, contradiction!
  3. *If $\{x, y\} \cap \{v, w\} = \emptyset$:* Because $K$ is connected, choose a shortest path $P = (p_0, p_1, \dots, p_r)$ in $K$ from $p_0 = u$ to $\{x, y\}$ (so $r \ge 1$, $p_r \in \{x, y\}$, $p_0, \dots, p_{r-1} \notin \{x, y\}$ are pairwise distinct). Without loss of generality $p_r = x$.
     - If $r = 1$: then $ux \in E$, and $(w, u, x, y)$ is a simple $P_4$ ($w, u, x, y$ pairwise distinct), contradiction!
     - If $r \ge 2$: then $p_{r-2}, p_{r-1}, x, y$ are pairwise distinct (as $p_{r-2}, p_{r-1} \notin \{x, y\}$), so $(p_{r-2}, p_{r-1}, x, y)$ is a simple $P_4$, contradiction!

  Hence every edge of $K$ is incident to $u$, so $|E(K)| = \deg_K(u) \le m - 1 \le m$.

- **Case 2 ($K$ contains a simple $P_4$ $(a, b, c, d)$):** Set $S_0 := \{a, b, c, d\}$ ($|S_0| = 4$) and $Z := W \setminus S_0$ ($|Z| = m - 4 \ge 1$). Define $Z_1 := \{z \in Z : zb \in E \lor zc \in E\}$.
  1. For every $z \in Z$: $za \notin E$ (else $(z, a, b, c, d)$ is $P_5$), $zd \notin E$ (else $(a, b, c, d, z)$ is $P_5$), and $\{zb, zc\} \not\subseteq E$ (else $(a, b, z, c, d)$ is $P_5$).
  2. For every $z \in Z_1$ and every $z' \in Z$: $zz' \notin E$ (if $zb \in E$, $(z', z, b, c, d)$ is $P_5$; if $zc \in E$, $(a, b, c, z, z')$ is $P_5$).
  3. By (1)–(2), no edge of $K$ joins $S_0 \cup Z_1$ to $Z \setminus Z_1$. Since $K$ is connected and $a \in S_0 \cup Z_1$, we must have $Z \setminus Z_1 = \emptyset$, i.e., $Z = Z_1$.
  4. Therefore every $z \in Z$ has $\deg_K(z) = 1$, with its unique neighbor in $\{b, c\}$; in particular, the edges of $K$ outside $E(K[S_0])$ are in bijection with $Z$, giving $|E(K)| = |E(K[S_0])| + |Z| = |E(K[S_0])| + (m - 4)$.
  5. Since $|Z| = m - 4 \ge 1$, pick $z_0 \in Z$. Reversing $(a, b, c, d)$ if necessary, assume $z_0 b \in E$. Then $ad \notin E$ (else $(z_0, b, a, d, c)$ is a simple $P_5$) and $ac \notin E$ (else $(z_0, b, a, c, d)$ is a simple $P_5$). Thus at least $2$ of the $\binom{4}{2} = 6$ unordered pairs in $S_0$ are non-edges of $K$, so $|E(K[S_0])| \le 4$.

  Summing yields $|E(K)| \le 4 + (m - 4) = m$. $\square$

**Lemma C2 (`p5free_card_edges_le`, Exact $P_5$-Free Edge Bound).**  
*Define $\mathrm{ex}_{P_5}(d) := 6\lfloor d / 4 \rfloor + \binom{d \bmod 4}{2}$ for $d \in \mathbb{N}$ (explicit values for $d = 0..10$: `0, 0, 1, 3, 6, 6, 7, 9, 12, 12, 13`). Then:*
1. *$\mathrm{ex}_{P_5}(a) + \mathrm{ex}_{P_5}(b) \le \mathrm{ex}_{P_5}(a + b)$ for all $a, b \in \mathbb{N}$, and $m \le \mathrm{ex}_{P_5}(m)$ for all $m \ge 5$;*
2. *for every finite simple $P_5$-free graph $G_0 = (N, E_0)$ on $d = |N|$ vertices, $|E_0| \le \mathrm{ex}_{P_5}(d)$.*

*Proof.*
1. Observe $\mathrm{ex}_{P_5}(4q + k) = 6q + \mathrm{ex}_{P_5}(k)$ for all $q, k \in \mathbb{N}$. Writing $a = 4q_1 + r_1$ and $b = 4q_2 + r_2$ with $r_1, r_2 \in \{0, 1, 2, 3\}$ reduces superadditivity to $\mathrm{ex}_{P_5}(r_1) + \mathrm{ex}_{P_5}(r_2) \le \mathrm{ex}_{P_5}(r_1 + r_2)$ on the $16$ pairs $(r_1, r_2) \in \{0, 1, 2, 3\}^2$: the only nontrivial pairs are $(1,1): 0 \le 1$, $(1,2): 1 \le 3$, $(1,3): 3 \le 6$, $(2,2): 2 \le 6$, $(2,3): 4 \le 6$, $(3,3): 6 \le 7$, all true. For $m \ge 5$, write $m = 4q + r$ with $q \ge 1$ and $r \in \{0, 1, 2, 3\}$: then $2q + \binom{r}{2} \ge 2 + \binom{r}{2} \in \{2, 2, 3, 5\} \ge r$, so $\mathrm{ex}_{P_5}(m) = 6q + \binom{r}{2} \ge 4q + r = m$.
2. Partition $G_0$ into its connected components $K \in \mathrm{comp}(G_0)$ (each $P_5$-free). For each component $K$ of order $m = |V(K)|$: if $m \le 4$ then $|E(K)| \le \binom{m}{2} = \mathrm{ex}_{P_5}(m)$; if $m \ge 5$ then Lemma C1 + part (1) give $|E(K)| \le m \le \mathrm{ex}_{P_5}(m)$. Summing over all components by induction using superadditivity (1) gives $|E_0| = \sum_K |E(K)| \le \sum_K \mathrm{ex}_{P_5}(|V(K)|) \le \mathrm{ex}_{P_5}(\sum_K |V(K)|) = \mathrm{ex}_{P_5}(d)$. $\square$

*(Remark: If $F$ is $C_6$-free and $v \in V(F)$, then $F[N_F(v)]$ is $P_5$-free: any $5$-vertex path $(u_0, u_1, u_2, u_3, u_4)$ in $F[N_F(v)]$ closes with $v$ to the simple $C_6$ $(v, u_0, u_1, u_2, u_3, u_4, v)$. Hence $|E(F[N_F(v)])| \le \mathrm{ex}_{P_5}(\deg_F(v))$.)*

---

### 2.2 Tool (2): Bipartite $F[N(v), R]$ Bound (With `PDREV.md`'s 1-Line Fix)

**Lemma C3 (`c6free_bipartite_NR_bound`, Corrected Tool (2)).**  
*Let $F = (W, E)$ be a finite simple $C_6$-free graph, let $v \in W$, let $N := N_F(v)$ ($|N| = d \ge 1$), and let $R := W \setminus (\{v\} \cup N)$ ($|R| = r$). Define $A(u) := N_F(u) \cap N$ for $u \in R$ and $e_F(N, R) := \sum_{u \in R} |A(u)|$. Then:*
1. *(Corrected `PDREV` formula)* *Setting $S(0, d) := \{0\}$, $S(q, d) := \{3q, \dots, d\}$ for $q \ge 1$, and $c(k) := 2$ if $k \ge 2$ else $1$ (fixing the `min(2, d - s)` bug in `PUSHDOWN_DESIGN.md` line 89 at $d - s = 0$):*
   $$e_F(N, R) \le \max_{\substack{0 \le q \le r,\; 3q \le d \\ s \in S(q, d)}} \bigl(s + c(d - s) \cdot (r - q)\bigr).$$
2. *(Subtraction-free 3-way disjunction for Lean, valid unconditionally for all $d, r \in \mathbb{N}$)*
   $$e_F(N, R) \le 2r \quad \lor \quad e_F(N, R) + 4 \le d + 2r \quad \lor \quad e_F(N, R) + 1 \le d + r.$$

*Proof.* Partition $R$ into $R_{\ge 3} := \{u \in R : |A(u)| \ge 3\}$, $R_2 := \{u \in R : |A(u)| = 2\}$, and $R_{\le 1} := \{u \in R : |A(u)| \le 1\}$. Set $q := |R_{\ge 3}| \le r$.

1. **Disjointness claim:** For all distinct $r_1, r_2 \in R$ with $r_1 \in R_{\ge 3}$ and $r_2 \in R_{\ge 3} \cup R_2$, we have $A(r_1) \cap A(r_2) = \emptyset$.
   *Proof:* Suppose $w_2 \in A(r_1) \cap A(r_2)$. Since $|A(r_2)| \ge 2$, pick $w_3 \in A(r_2) \setminus \{w_2\}$. Since $|A(r_1)| \ge 3$, $|A(r_1) \setminus \{w_2, w_3\}| \ge 3 - 2 = 1$, so pick $w_1 \in A(r_1) \setminus \{w_2, w_3\}$. Because $v \notin N \cup R$, $N \cap R = \emptyset$, $w_1, w_2, w_3 \in N$ are pairwise distinct, and $r_1 \neq r_2 \in R$, the six vertices $(v, w_1, r_1, w_2, r_2, w_3)$ are pairwise distinct and form a simple $C_6$ in $F$, contradicting $C_6$-freeness!

2. **Bounding $s := \sum_{u \in R_{\ge 3}} |A(u)|$:** By (1), the sets $\{A(u) : u \in R_{\ge 3}\}$ are pairwise disjoint subsets of $N$. Writing $U_3 := \bigcup_{u \in R_{\ge 3}} A(u) \subseteq N$, we have $|U_3| = \sum_{u \in R_{\ge 3}} |A(u)| = s$, whence $3q \le s \le d$ (and $s = 0$ if $q = 0$).

3. **Bounding $R \setminus R_{\ge 3} = R_2 \sqcup R_{\le 1}$:** By (1), every $u \in R_2$ has $A(u) \cap U_3 = \emptyset$, so $A(u) \subseteq N \setminus U_3$ and thus $2 = |A(u)| \le |N \setminus U_3| = d - s$.
   - If $d - s \ge 2$: every $u \in R \setminus R_{\ge 3}$ has $|A(u)| \le 2 = c(d - s)$, giving $e_F(N, R) \le s + 2(r - q)$.
   - If $d - s \le 1$: then $R_2 = \emptyset$, so every $u \in R \setminus R_{\ge 3} = R_{\le 1}$ has $|A(u)| \le 1 = c(d - s)$, giving $e_F(N, R) \le s + 1 \cdot (r - q)$.
   This proves Part (1).

4. **Deduction of the subtraction-free 3-way disjunction (Part (2)):**
   - If $q = 0$: then $R_{\ge 3} = \emptyset$, so every $u \in R$ has $|A(u)| \le 2$ and $e_F(N, R) \le 2r$.
   - If $q \ge 1$ and $s + 2 \le d$: then $e_F(N, R) + 4 \le s + 2(r - q) + 4 \le (d - 2) + 2(r - 1) + 4 = d + 2r$.
   - If $q \ge 1$ and $d \le s + 1$: then $R_2 = \emptyset$, so $e_F(N, R) + 1 \le s + (r - q) + 1 \le d + (r - 1) + 1 = d + r$. $\square$

---

### 2.3 Tool (3): Unified $|R| = 1$ $P_3$-Avoidance Lemma

**Lemma C4 (`c6free_R_card_one_p3free`, Unified Tool (3)).**  
*Let $F = (W, E)$ be a finite simple $C_6$-free graph, let $v \in W$, let $N := N_F(v)$ ($|N| = d \ge 5$), and let $r \in W \setminus (\{v\} \cup N)$. If $A := N_F(r) \cap N$ satisfies $|A| \ge d - 1$ (equivalently $|N \setminus A| \le 1$), then $F[N]$ is $P_3$-free (no vertex of $N$ has two distinct neighbors in $N$), and consequently*
$$2|E(F[N])| \le d.$$

*Proof.* Suppose for contradiction that $F[N]$ contains a simple $P_3$ $(w_2, w_3, w_4)$ ($w_2, w_3, w_4 \in N$ pairwise distinct, $w_2 w_3, w_3 w_4 \in E$).
- Because $|N \setminus A| = d - |A| \le 1$ and $w_2 \neq w_4$, at least one of $w_2, w_4$ belongs to $A$; reversing $(w_2, w_3, w_4)$ if necessary, assume $w_2 \in A$ (so $r w_2 \in E$).
- Because $|A| \ge d - 1 \ge 4$, we have $|A \setminus \{w_2, w_3, w_4\}| \ge 4 - 3 = 1$, so pick $w_1 \in A \setminus \{w_2, w_3, w_4\}$ (so $r w_1 \in E$).
- Since $v \notin N \cup \{r\}$, $r \notin N$, and $w_1, w_2, w_3, w_4 \in N$ are pairwise distinct, $(v, w_1, r, w_2, w_3, w_4, v)$ is a simple $C_6$ in $F$, contradicting $C_6$-freeness!

Thus every $w \in N$ has $\deg_{F[N]}(w) \le 1$. By the handshake identity, $2|E(F[N])| = \sum_{w \in N} \deg_{F[N]}(w) \le d$. $\square$

---

### 2.4 Sharp Component Edge Bounds $h'' = (0, 3, 10, 14, 22, 30)$ and Resolution of $|U| \in \{0, 1, 2\}$

**Lemma C5 (`c6free_card_edges_le_h8`).**  
*Define $h'' : \{0, 1, 2, 3, 4, 5\} \to \mathbb{N}$ by*
$$h''(0) = 0, \qquad h''(1) = 3, \qquad h''(2) = 10, \qquad h''(3) = 14, \qquad h''(4) = 22, \qquad h''(5) = 30.$$
*Then for every $t \in \{0, \dots, 5\}$ and every finite simple $C_6$-free graph $F = (W, E)$ on $n = |W| \le 2t + 1$ vertices, $|E(F)| \le h''(t)$.*

*Proof.* For $t \in \{0, 1, 2\}$, $|E(F)| \le \binom{2t+1}{2} = 0, 3, 10 = h''(t)$ verbatim as in `PROOF_1A` Lemma 5.3. Now let $t \in \{3, 4, 5\}$ ($n_0 := 2t + 1 \in \{7, 9, 11\}$, target $B := h''(t) \in \{14, 22, 30\}$). If $n = 0$, $|E(F)| = 0 \le B$. Otherwise pick $v \in W$ of maximum degree $d := \Delta(F) \le n - 1 \le n_0 - 1$, and set $N := N_F(v)$ ($|N| = d$) and $R := W \setminus (\{v\} \cup N)$ ($r := |R| = n - 1 - d \le n_0 - 1 - d$). Then BOTH:
1. *(Handshake bound)* $2|E(F)| = \sum_{u \in W} \deg_F(u) \le n d \le n_0 d$;
2. *(Neighborhood decomposition)* $|E(F)| = d + |E(F[N])| + e_F(N, R) + |E(F[R])| \le d + \mathrm{ex}_{P_5}(d) + e_F(N, R) + \binom{r}{2}$ (using Lemma C2 on $P_5$-free $F[N]$ and $|E(F[R])| \le \binom{r}{2}$).

Checking every value of $d \in \{0, \dots, n_0 - 1\}$ (note: whenever $r = 0$, $e_F(N, R) = \binom{r}{2} = 0$, and whenever $r \le n_0 - 1 - d$, every upper bound in $r$ is nondecreasing in $r$):
- **$t = 3$ ($n \le 7$, target $14$):**
  - $d \le 4$: Handshake gives $2|E(F)| \le 7 \cdot 4 = 28 \implies |E(F)| \le 14$.
  - $d = 5$ ($r \le 1$): If $r = 0$, $|E(F)| \le 5 + \mathrm{ex}_{P_5}(5) = 5 + 6 = 11 \le 14$. If $r = 1$, write $R = \{u_0\}$ and $A := N_F(u_0) \cap N$: if $|A| \le 3$ then $|E(F)| \le 5 + 6 + 3 = 14$; if $|A| \ge 4 = 5 - 1$, Lemma C4 gives $2|E(F[N])| \le 5 \implies |E(F[N])| \le 2$, so $|E(F)| \le 5 + 2 + 5 = 12 \le 14$.
  - $d = 6$ ($r = 0$): $|E(F)| \le 6 + \mathrm{ex}_{P_5}(6) = 6 + 7 = 13 \le 14$.
- **$t = 4$ ($n \le 9$, target $22$):**
  - $d \le 5$: Handshake gives $2|E(F)| \le 9 \cdot 5 = 45 \implies |E(F)| \le 22$.
  - $d = 6$ ($r \le 2$): Lemma C3(2) gives $e_F(N, R) \le \max(4, 6, 7) = 7$, so $|E(F)| \le 6 + \mathrm{ex}_{P_5}(6) + 7 + \binom{2}{2} = 6 + 7 + 7 + 1 = 21 \le 22$.
  - $d = 7$ ($r \le 1$): If $r = 0$, $|E(F)| \le 7 + \mathrm{ex}_{P_5}(7) = 7 + 9 = 16 \le 22$. If $r = 1$, write $R = \{u_0\}$ and $A := N_F(u_0) \cap N$: if $|A| \le 5$ then $|E(F)| \le 7 + 9 + 5 = 21 \le 22$; if $|A| \ge 6 = 7 - 1$, Lemma C4 gives $2|E(F[N])| \le 7 \implies |E(F[N])| \le 3$, so $|E(F)| \le 7 + 3 + 7 = 17 \le 22$.
  - $d = 8$ ($r = 0$): $|E(F)| \le 8 + \mathrm{ex}_{P_5}(8) = 8 + 12 = 20 \le 22$.
- **$t = 5$ ($n \le 11$, target $30$):**
  - $d \le 5$: Handshake gives $2|E(F)| \le 11 \cdot 5 = 55 \implies |E(F)| \le 27 \le 30$.
  - $d = 6$ ($r \le 4$): Lemma C3(2) gives $e_F(N, R) \le \max(8, 10, 9) = 10$, so $|E(F)| \le 6 + 7 + 10 + 6 = 29 \le 30$.
  - $d = 7$ ($r \le 3$): Lemma C3(2) gives $e_F(N, R) \le \max(6, 9, 9) = 9$, so $|E(F)| \le 7 + 9 + 9 + 3 = 28 \le 30$.
  - $d = 8$ ($r \le 2$): Lemma C3(2) gives $e_F(N, R) \le \max(4, 8, 9) = 9$, so $|E(F)| \le 8 + 12 + 9 + 1 = 30 \le 30$. *(Tight under the corrected `PDREV` Tool (2) bound!)*
  - $d = 9$ ($r \le 1$): $e_F(N, R) \le d \cdot r \le 9$ trivially, so $|E(F)| \le 9 + \mathrm{ex}_{P_5}(9) + 9 + 0 = 9 + 12 + 9 = 30 \le 30$.
  - $d = 10$ ($r = 0$): $|E(F)| \le 10 + \mathrm{ex}_{P_5}(10) = 10 + 13 = 23 \le 30$. $\square$

**Theorem C6 (`case_U_le_2_d8`, Resolution of $|U| \in \{0, 1, 2\}$ for $\Delta \ge 8$).**  
*Let $\Delta \ge 8$, let $G$ be a finite simple $C_6$-free graph with $\Delta(G) \le \Delta$, let $S \subseteq E(G)$ be a strong clique, and let $H := (V, S)$. If $U \subseteq V$ satisfies $|U| \le 2$ and $|U| + \sum_{C \in \mathrm{comp}(H - U)} t_C \le 5$, then $|S| \le 5\Delta - 10$.*

*Proof.* The sequence $h'' = (0, 3, 10, 14, 22, 30)$ is nondecreasing and superadditive on $a + b \le 5$ (the six nontrivial pairs: $(1,1): 6 \le 10$; $(1,2): 13 \le 14$; $(1,3): 17 \le 22$; $(2,2): 20 \le 22$; $(1,4): 25 \le 30$; $(2,3): 24 \le 30$). Identically to `PROOF_1A` Lemma 5.4 (`LD3/KST.lean:204`), summing Lemma C5 over components of $H - U$ yields $|E(H - U)| \le h''(5 - |U|)$, hence $|S| = |E(H)| \le |U|\Delta + h''(5 - |U|)$:
- $|U| = 0$: $|S| \le 30 \le 5\Delta - 10 \iff 40 \le 5\Delta \iff \Delta \ge 8$.
- $|U| = 1$: $|S| \le \Delta + 22 \le 5\Delta - 10 \iff 32 \le 4\Delta \iff \Delta \ge 8$.
- $|U| = 2$: $|S| \le 2\Delta + 14 \le 5\Delta - 10 \iff 24 \le 3\Delta \iff \Delta \ge 8$. $\square$

**Python Verification Summary (`/tmp/ld8plan/verify_p8a.py`, `nice -n 19 timeout 600`, `ulimit -v 1500000`, `rc = 0`):**
- Brute-force verified over all $2^{\binom{d}{2}}$ labeled graphs for $d \in \{1..6\}$ that $\mathrm{ex}(d, P_5) = 6\lfloor d/4 \rfloor + \binom{d \bmod 4}{2}$ (`0, 1, 3, 6, 6, 7`), max connected edges for $d \in \{5, 6\}$ is $d$, and `0` failures of Lemma C1's $P_4$/no-$P_4$ structural characterization.
- Exact PySAT (`Glucose4`) verification of Tool (2) confirmed `eNR_pdrev(d, r) == eNR_disj(d, r) == exact_SAT_max(d, r)` with **`0` mismatches** over the verified domain $d \ge 2$, $r \ge 1$, $d + r \le 10$ (domain per the independent exact check in `proof/CRITIQUE_1C.md` §2.2; confirming `PDREV`'s fix matches exact maxima at $(4, 2) \to 5$, $(6, 2) \to 7$, $(8, 2) \to 9$). For degenerate $d \in \{0, 1\}$ or $r = 0$ the three-way disjunction can be strictly looser (still a valid upper bound) — e.g. $(d, r) = (1, 3)$: exact $= \text{PDREV} = 3 < \text{disj} = 6$ — so no equality is claimed there. The four call sites of Lemma C3(2) in Lemma C5 (§2.4) are evaluated at $(d, r) = (6, 2)$, $(6, 4)$, $(7, 3)$, $(8, 2)$ — each bullet takes the bound at the largest $r$ in its range — and each satisfies $d \ge 2$, $r \ge 1$, $d + r \le 10$, inside the verified domain. Smaller $r$ in those ranges (including $r = 0$) uses only the upper-bound direction, which Lemma C3(2) gives unconditionally for all $d, r \in \mathbb{N}$.
- Checked all $(n, d)$ pairs for $n \le 7, 9, 11$ (including all even $n$!), superadditivity of $h''$, and $|U| \in \{0, 1, 2\}$ at $\Delta \in \{8, 9, 10, 11\}$: **ALL PASS**.

---

## 3. Barrier 2 (`P8-B`): Complement Classification, General `ExtR3` Criterion on $F_1, F_2$, and Resolution of $|U| = 3$ for $\Delta \ge 8$

Throughout this section, let $\Delta \ge 8$, let $G = (V, E)$ be a finite simple $C_6$-free graph with $\deg_G(v) \le \Delta$ for all $v \in V$, let $S \subseteq E(G)$ be a strong clique, and let $H := (V, S)$ ($H \le G$).

### 3.1 General `ExtR3` Vertex-Cover Criterion and Verification on Only Two Minimal Graphs ($F_1, F_2$)

**Lemma C7 (`extR3_vertex_cover_criterion`, 5-Line General `ExtR3` Theorem).**  
*Let $C_0 \subseteq V$ satisfy $|C_0| = 5$, and write $F := H[C_0]$. Suppose $F$ satisfies three edge-monotone properties:*
1. *(Independence number $\le 2$)* *Every $3$-element subset of $C_0$ contains an edge of $F$;*
2. *(At most one missing $P_4$-pair)* *There is at most one unordered pair $\{x_0, y_0\} \subseteq C_0$ ($x_0 \neq y_0$) not joined by a $4$-vertex simple path $P_4$ in $F$;*
3. *(No $P_5$-free triple)* *Every $3$-element subset of $C_0$ contains two distinct vertices joined by a $5$-vertex Hamiltonian simple path $P_5$ in $F$.*

*Then $C_0$ is a $5$-vertex cover of $H$: for all $u, w \in V$, if $uw \in E(H)$ then $u \in C_0$ or $w \in C_0$ (equivalently $|E(H - C_0)| = 0$).*

*Proof.* Assume for contradiction that $uw \in E(H) = S$ with $u, w \notin C_0$ ($u \neq w$ by looplessness). Define $S_u := N_G(u) \cap C_0$ and $S_w := N_G(w) \cap C_0$.
1. **$|S_u| \le 2$ and $|S_w| \le 2$:** If $|S_u| \ge 3$, then by (3) there exist distinct $a, b \in S_u$ joined by a Hamiltonian simple path $(a, p_1, p_2, p_3, b)$ in $F = H[C_0] \le G[C_0]$. Since $u \notin C_0$, $(u, a, p_1, p_2, p_3, b, u)$ is a simple $C_6$ in $G$, contradicting $C_6$-freeness! Symmetrically $|S_w| \le 2$.
2. **$|S_u \cup S_w| \ge 3$:** Set $Unc := C_0 \setminus (S_u \cup S_w)$. If $x, y \in Unc$ satisfied $xy \in E(F) \subseteq S$, then $\{u, w\} \cap \{x, y\} = \emptyset$ (as $u, w \notin C_0$) and none of $ux, uy, wx, wy$ belongs to $E(G)$ (by definition of $Unc$), contradicting $\operatorname{StrongAdj}_G(\{u, w\}, \{x, y\})$. Thus $Unc$ is an independent set in $F$. By (1), $|Unc| \le 2$, so $|S_u \cup S_w| = 5 - |Unc| \ge 3$.
3. **At least two distinct unordered cross-pairs:** Both $S_u \neq \emptyset$ and $S_w \neq \emptyset$ (if $S_w = \emptyset$ then $|S_u \cup S_w| = |S_u| \le 2 < 3$, contradiction; symmetrically $S_u \neq \emptyset$). Pick $a \in S_u$. Since $|S_u \cup S_w| \ge 3 > |S_u|$, we have $S_w \setminus \{a\} \neq \emptyset$; pick $b \in S_w \setminus \{a\}$, giving a first cross-pair $\{a, b\}$ ($a \neq b$). Because $|S_u \cup S_w| \ge 3$, pick $c \in (S_u \cup S_w) \setminus \{a, b\}$. If $c \in S_u$, then $\{c, b\}$ is a second unordered cross-pair distinct from $\{a, b\}$ (as $c \notin \{a, b\}$); if $c \in S_w$, then $\{a, c\}$ is a second unordered cross-pair distinct from $\{a, b\}$.
4. **$C_6$ contradiction via (2):** Since at most one unordered pair in $C_0$ lacks a $P_4$ in $F$, at least one of these two distinct cross-pairs yields distinct $a' \in S_u$ and $b' \in S_w$ joined by a simple $P_4$ $(a', p_1, p_2, b')$ in $F \le G[C_0]$. Because $u, w \notin C_0$ are distinct and $a', p_1, p_2, b' \in C_0$ are pairwise distinct, $(u, a', p_1, p_2, b', w, u)$ is a simple $C_6$ in $G$, contradicting $C_6$-freeness! $\square$

**Lemma C8 (`extR3_F1_and_F2`, Verification on the Two Minimal $7$-Edge Graphs).**  
*Let $C_0 = \{v_0, v_1, v_2, v_3, v_4\}$ ($v_0, \dots, v_4$ pairwise distinct) and $F := H[C_0]$. Properties (1)–(3) of Lemma C7 hold whenever $F$ contains a spanning copy of either:*
- **$F_1 := \overline{P_4 \sqcup K_1}$** *(all pairs except $\{v_1 v_3, v_3 v_4, v_4 v_2\}$ are edges of $F$)*, OR
- **$F_2 := \overline{P_3 \sqcup K_2}$** *(all pairs except $\{v_0 v_1, v_2 v_4, v_3 v_4\}$ are edges of $F$).*

*Proof.* Since properties (1)–(3) are monotone under adding edges, it suffices to exhibit explicit witnesses for $F_1$ and $F_2$:
- **For $F_1$** (non-edges $\{v_1 v_3, v_3 v_4, v_4 v_2\}$, so $v_0$ is adjacent to all of $\{v_1, v_2, v_3, v_4\}$, plus edges $v_1 v_2, v_1 v_4, v_2 v_3$):
  1. *$\alpha(F_1) \le 2$:* Every triple containing $v_0$ has an edge incident to $v_0$; every triple in $\{v_1, v_2, v_3, v_4\}$ omits at most one vertex and thus contains one of $v_1 v_2, v_1 v_4, v_2 v_3$ (specifically $\{v_1, v_2, v_3\} \ni v_1 v_2$, $\{v_1, v_2, v_4\} \ni v_1 v_2$, $\{v_1, v_3, v_4\} \ni v_1 v_4$, $\{v_2, v_3, v_4\} \ni v_2 v_3$).
  2. *Zero missing $P_4$-pairs:* Explicit $P_4$ for all $10$ pairs: $(v_0, v_3, v_2, v_1)$, $(v_0, v_4, v_1, v_2)$, $(v_0, v_1, v_2, v_3)$, $(v_0, v_2, v_1, v_4)$, $(v_1, v_0, v_3, v_2)$, $(v_1, v_0, v_2, v_3)$, $(v_1, v_2, v_0, v_4)$, $(v_2, v_1, v_0, v_3)$, $(v_2, v_0, v_1, v_4)$, $(v_3, v_0, v_1, v_4)$.
  3. *No $P_5$-free triple:* Explicit $P_5$ for all $8$ pairs other than $\{v_0, v_1\}$ and $\{v_0, v_2\}$: $(v_0, v_4, v_1, v_2, v_3)$, $(v_0, v_3, v_2, v_1, v_4)$, $(v_1, v_4, v_0, v_3, v_2)$, $(v_1, v_4, v_0, v_2, v_3)$, $(v_1, v_2, v_3, v_0, v_4)$, $(v_2, v_1, v_4, v_0, v_3)$, $(v_2, v_3, v_0, v_1, v_4)$, $(v_3, v_0, v_2, v_1, v_4)$. Since the only two missing pairs $\{v_0, v_1\}$ and $\{v_0, v_2\}$ do not form a triangle (indeed $\{v_1, v_2\}$ has a $P_5$), every $3$-element subset contains a $P_5$-pair!
- **For $F_2$** (non-edges $\{v_0 v_1, v_2 v_4, v_3 v_4\}$, so $v_0, v_1$ are both complete to $\{v_2, v_3, v_4\}$ and $v_2 v_3 \in E(F_2)$):
  1. *$\alpha(F_2) \le 2$:* Every triple in $C_0$ hits both $\{v_0, v_1\}$ and $\{v_2, v_3, v_4\}$ (so has a cross-edge!) UNLESS it equals $\{v_2, v_3, v_4\}$, which contains the edge $v_2 v_3$.
  2. *At most one missing $P_4$-pair (only $\{v_2, v_3\}$):* Explicit $P_4$ for all $9$ other pairs: $(v_0, v_2, v_3, v_1)$, $(v_0, v_3, v_1, v_2)$, $(v_0, v_2, v_1, v_3)$, $(v_0, v_2, v_1, v_4)$, $(v_1, v_3, v_0, v_2)$, $(v_1, v_2, v_0, v_3)$, $(v_1, v_2, v_0, v_4)$, $(v_2, v_3, v_0, v_4)$, $(v_3, v_2, v_0, v_4)$.
  3. *No $P_5$-free triple:* Explicit $P_5$ for all $9$ pairs other than $\{v_0, v_1\}$: $(v_0, v_4, v_1, v_3, v_2)$, $(v_0, v_4, v_1, v_2, v_3)$, $(v_0, v_2, v_3, v_1, v_4)$, $(v_1, v_4, v_0, v_3, v_2)$, $(v_1, v_4, v_0, v_2, v_3)$, $(v_1, v_2, v_3, v_0, v_4)$, $(v_2, v_0, v_4, v_1, v_3)$, $(v_2, v_0, v_3, v_1, v_4)$, $(v_3, v_0, v_2, v_1, v_4)$. Since only ONE pair lacks a $P_5$, every $3$-element subset contains at least two $P_5$-pairs! $\square$

---

### 3.2 Complete Complement Classification of $5$-Vertex Graphs with $\ge 7$ Edges

**Lemma C9 (`classify_five_vert_ge7_edges`).**  
*Let $C_0 \subseteq V$ have $|C_0| = 5$ and let $F := H[C_0]$ satisfy $|E(F)| \ge 7$ (so $|E(\bar F)| \le 3$). Then at least one of the following four exhaustive cases holds:*
1. **($K_4 + \text{pendant}$)** *There exist pairwise distinct $v_0, v_1, v_2, v_3, w_0 \in C_0$ with $C_0 = \{v_0, v_1, v_2, v_3, w_0\}$, $|E(F)| = 7$, $w_0 v_0 \in E(F)$, and $\{v_0, v_1, v_2, v_3\}$ a clique in $F$;*
2. **($K_2 \vee \overline{K_3}$)** *There exist pairwise distinct $p_1, p_2, a_1, a_2, a_3 \in C_0$ with $C_0 = \{p_1, p_2, a_1, a_2, a_3\}$, $|E(F)| = 7$, $p_1 p_2 \in E(F)$, and $p_i a_j \in E(F)$ for all $i \in \{1, 2\}, j \in \{1, 2, 3\}$;*
3. **($F \supseteq F_1$)** *$F$ contains a spanning copy of $F_1 = \overline{P_4 \sqcup K_1}$;*
4. **($F \supseteq F_2$)** *$F$ contains a spanning copy of $F_2 = \overline{P_3 \sqcup K_2}$.*

*Proof.* Consider the complement graph $\bar F$ on $C_0$, which has $|E(\bar F)| = 10 - |E(F)| \le 3$:
- **Case A ($\Delta(\bar F) \ge 3$):** Pick $w_0 \in C_0$ with $\deg_{\bar F}(w_0) \ge 3$. Since $|E(\bar F)| \le 3$, we must have $\deg_{\bar F}(w_0) = 3$ and every edge of $\bar F$ is incident to $w_0$, so $|E(F)| = 7$. Letting $\{v_1, v_2, v_3\} := N_{\bar F}(w_0)$ and $v_0$ the remaining vertex of $C_0$, no pair in $\{v_0, v_1, v_2, v_3\}$ or $\{w_0, v_0\}$ lies in $E(\bar F)$, giving Case (1) ($K_4 + \text{pendant}$).
- **Case B ($\Delta(\bar F) \le 2$ and $\bar F$ contains a triangle $\{a_1, a_2, a_3\}$):** Since $|E(\bar F)| \le 3$, $\{a_1 a_2, a_2 a_3, a_1 a_3\}$ are ALL edges of $\bar F$, so $|E(F)| = 7$. Letting $\{p_1, p_2\} := C_0 \setminus \{a_1, a_2, a_3\}$, all remaining pairs lie in $E(F)$, giving Case (2) ($K_2 \vee \overline{K_3}$).
- **Case C ($\Delta(\bar F) \le 2$ and $\bar F$ is triangle-free):**
  - *Subcase C.1 ($\bar F$ contains a $P_4$ $(v_1, v_3, v_4, v_2)$):* Since $|E(\bar F)| \le 3$, $E(\bar F) = \{v_1 v_3, v_3 v_4, v_4 v_2\}$. Letting $v_0$ be the remaining vertex of $C_0$ gives $F \supseteq F_1$ (Case (3)).
  - *Subcase C.2 ($\bar F$ has no $P_4$, but contains a $P_3$ $(v_2, v_4, v_3)$):* Let $\{v_0, v_1\} := C_0 \setminus \{v_2, v_3, v_4\}$. At most $1$ edge of $\bar F$ lies outside $\{v_2 v_4, v_4 v_3\}$. That edge cannot be $v_2 v_3$ (triangle!), cannot be incident to $v_4$ ($\Delta(\bar F) \le 2$), and cannot connect $v_2$ or $v_3$ to $\{v_0, v_1\}$ (would create a $P_4$!). Thus $E(\bar F) \subseteq \{v_0 v_1, v_2 v_4, v_3 v_4\}$, giving $F \supseteq F_2$ (Case (4)).
  - *Subcase C.3 ($\bar F$ contains no $P_3$, so $\Delta(\bar F) \le 1$):* Then $E(\bar F)$ is a matching of size $\le 2$ on $5$ vertices. Labeling the vertices $v_0, v_1, v_2, v_3, v_4$ so the $\le 2$ disjoint matching edges are a subset of $\{v_1 v_3, v_4 v_2\} \subset \{v_1 v_3, v_3 v_4, v_4 v_2\}$ gives $F \supseteq F_1$ (Case (3)). $\square$

---

### 3.3 Resolution of $|U| = 3$ for $\Delta \ge 8$ (Exact Accounting + Closure of Both $7$-Edge Survivors)

**Lemma C10 (`u3_accounting_exact`, Exact $|U| = 3$ Accounting).**  
*Let $U, C_0 \subseteq V$ be disjoint with $|U| = 3$ and $|E(H - U)| = |E(H[C_0])|$. Set $I_0 := V \setminus (U \cup C_0)$, and for each $x \in U$ define $d_x := |N_G(x) \cap U|$, $c_x := |N_G(x) \cap C_0|$, $N_x^0 := N_H(x) \cap I_0$, $S_x^0 := N_G(x) \cap I_0$, $r_x^{C_0} := |(N_G(x) \setminus N_H(x)) \cap C_0|$, $r_x^{I_0} := |(N_G(x) \setminus N_H(x)) \cap I_0|$, $e_x := (\Delta - \deg_G(x)) + r_x^{C_0} + r_x^{I_0}$, $e := \sum_{x \in U} e_x$, and $m_{\mathrm{ex}} := |E(G[U]) \setminus E(H[U])|$. Then:*
1. *For every $x \in U$: $|S_x^0| + d_x + c_x \le \Delta$ and $|N_x^0| + d_x + c_x + e_x = \Delta + r_x^{C_0} \ge \Delta$;*
2. *$|S| + |E(G[U])| + m_{\mathrm{ex}} + e = 3\Delta + |E(H[C_0])|$.*

*Proof.* Identical verbatim to `PROOF_1A` Lemma 6.1(1)–(2) (`LD3/CaseU4.lean:124–268`), replacing $|U| = 4$ with $|U| = 3$ (so $\sum_{x \in U} \Delta = 3\Delta$). $\square$

**Theorem C11 (`case_U_eq_3_d8`, Resolution of $|U| = 3$ for $\Delta \ge 8$, Calling Theorem C18 for $5$-Vertex Covers).**  
*Let $\Delta \ge 8$, let $G$ be a finite simple $C_6$-free graph with $\deg_G(v) \le \Delta$ for all $v \in V$, let $S \subseteq E(G)$ be a strong clique, and let $H := (V, S)$. If $U \subseteq V$ satisfies $|U| = 3$ and $\sum_{C \in \mathrm{comp}(H - U)} t_C \le 2$, then $|S| \le 5\Delta - 10$.*

*Proof.* Recall $|S| = |E(H)| \le \sum_{x \in U} \deg_H(x) + |E(H - U)| \le 3\Delta + |E(H - U)|$. If $|E(H - U)| \le 6$, then $|S| \le 3\Delta + 6 \le 5\Delta - 10$ (since $\Delta \ge 8 \implies 16 \le 2\Delta$). Thus assume $|E(H - U)| \ge 7$.

1. **Extracting the unique $5$-vertex component $C_0$:** Because $\sum_{C \in \mathrm{comp}(H - U)} t_C \le 2$:
   - If $\sum t_C \le 1$, then $|E(H - U)| \le 3 < 7$ (by `h''(1) = 3`), impossible.
   - If $\sum t_C = 2$ with two components $C_1, C_2$ of $t_{C_1} = t_{C_2} = 1$ (and all others of $t_C = 0$), then $|E(H - U)| \le \binom{3}{2} + \binom{3}{2} = 6 < 7$, impossible.
   - Therefore there is a unique component $C_0 \in \mathrm{comp}(H - U)$ with $t_{C_0} = 2$ (all other components have $|V(C)| = 1$ and $0$ edges), so $U \cap C_0 = \emptyset$, $|C_0| \in \{4, 5\}$, and $|E(H - U)| = |E(H[C_0])|$. Since $|C_0| = 4$ would give $|E(H[C_0])| \le \binom{4}{2} = 6 < 7$, we must have **$|C_0| = 5$** and **$|E(H[C_0])| \ge 7$**.

2. **Dispatch via Lemma C9:** Apply Lemma C9 to $F := H[C_0]$:
   - **Cases (3)–(4) ($F \supseteq F_1$ or $F \supseteq F_2$):** By Lemmas C8 and C7, $C_0$ is a **$5$-vertex cover** of $H$ ($|C_0| = 5$, $|E(H - C_0)| = 0$). Applying **Theorem C18** (Section 5 below, which holds for ANY $5$-vertex cover of $H$ at $\Delta \ge 8$ and has zero dependency on Section 3) yields $|S| \le 5\Delta - 10$!
   - **Cases (1)–(2) ($H[C_0] \cong K_4 + \text{pendant}$ or $H[C_0] \cong K_2 \vee \overline{K_3}$, both having $|E(H[C_0])| = 7$):**
     - If $\Delta \ge 9$: $|S| \le 3\Delta + 7 \le 5\Delta - 10$ (since $17 \le 2\Delta$).
     - Otherwise **$\Delta = 8$**. Assume for contradiction that $|S| \ge 5(8) - 9 = 31$. By Lemma C10(2),
       $$31 + |E(G[U])| + m_{\mathrm{ex}} + e \le |S| + |E(G[U])| + m_{\mathrm{ex}} + e = 3(8) + 7 = 31,$$
       forcing **$|E(G[U])| = 0$** ($U$ is independent in $G$, so $d_x = 0$ for all $x \in U$) and **$e = 0$** (so $e_x = 0$ for all $x \in U$). By Lemma C10(1), $|S_x^0| + c_x \le 8$ and $|N_x^0| + c_x \ge 8$ for all $x \in U$. Write $U = \{u_1, u_2, u_3\}$ ordered $c_{u_1} \le c_{u_2} \le c_{u_3}$.
       - **Subcase 2A ($H[C_0] \cong K_2 \vee \overline{K_3}$, $C_0 = \{p_1, p_2, a_1, a_2, a_3\}$):** For any distinct $i, j \in \{1, 2, 3\}$ with third index $k$, $(a_i, p_1, a_k, p_2, a_j)$ is a $5$-vertex path in $H[C_0] \le G[C_0]$. Hence no $u \in U$ can be $G$-adjacent to two distinct vertices of $\{a_1, a_2, a_3\}$ (else $(u, a_i, p_1, a_k, p_2, a_j, u)$ is a simple $C_6$ in $G$). Thus $|N_G(u) \cap \{a_1, a_2, a_3\}| \le 1$, so $c_u \le 2 + 1 = 3$ for all $u \in U$ (in particular $c_{u_3} \le 3$). Applying verified `LD3.u4_triple_inter_bound` (Lemma 6.2, valid for any disjoint $U, I_0$!) with $g(x) = c_x$ and $d_c(x) = c_x$ gives
         $$8 + c_{u_3} \le |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| + 2c_{u_3} + 2 \implies |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge 6 - c_{u_3} \ge 3.$$
         By verified `LD3.K33_contains_C6` on $U = \{u_1, u_2, u_3\}$ and $S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0 \subseteq I_0$, $G$ contains a $C_6$, contradiction!
       - **Subcase 2B ($H[C_0] \cong K_4 + \text{pendant}$, $C_0 = \{v_0, v_1, v_2, v_3, w_0\}$ with $K_4 = \{v_0, v_1, v_2, v_3\}$ and $w_0 v_0 \in E(H)$):** For any $i \in \{1, 2, 3\}$ with $\{j, k\} = \{1, 2, 3\} \setminus \{i\}$, $(w_0, v_0, v_j, v_k, v_i)$ is a $5$-vertex path in $H[C_0]$. Hence no $u \in U$ can be $G$-adjacent to both $w_0$ and any $v_i$ ($i \in \{1, 2, 3\}$), else $(u, w_0, v_0, v_j, v_k, v_i, u)$ is a simple $C_6$ in $G$. Therefore, for every $u \in U$: if $w_0 \in N_G(u)$ then $N_G(u) \cap C_0 \subseteq \{w_0, v_0\}$ so $c_u \le 2$; if $w_0 \notin N_G(u)$ then $N_G(u) \cap C_0 \subseteq K_4$ so $c_u \le 4$, with equality $c_u = 4 \iff N_G(u) \cap C_0 = K_4$.
         - *If $c_{u_3} \le 3$:* Identical to Subcase 2A above (`u4_triple_inter_bound` gives $|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge 6 - c_{u_3} \ge 3 \implies$ `K33_contains_C6`), contradiction!
         - *If $c_{u_3} = 4$:* Then $N_G(u_3) \cap C_0 = K_4$. We claim $N_G(u_i) \cap K_4 = \emptyset$ for both $i \in \{1, 2\}$. Indeed, suppose $a \in N_G(u_i) \cap K_4$. Since $u_i u_3 \notin E(G)$ and $|N_{u_i}^0| \ge 8 - c_{u_i} \ge 4$, $|N_{u_3}^0| \ge 8 - 4 = 4$, verified `LD3.step5_bipartite_C6_common_nbrs` on $I_0$ gives $|S_{u_i}^0 \cap S_{u_3}^0| \ge 4 - 1 = 3 \ge 1$; pick $z \in S_{u_i}^0 \cap S_{u_3}^0 \subseteq I_0$. Pick distinct $q, b \in K_4 \setminus \{a\}$ (exists since $|K_4 \setminus \{a\}| = 3 \ge 2$). Because $b \in K_4 = N_G(u_3) \cap C_0$ and $a q, q b \in E(H) \subseteq E(G)$, $(u_i, a, q, b, u_3, z, u_i)$ is a simple $C_6$ in $G$ (six pairwise distinct vertices across $U, C_0, I_0$), contradiction!
           Therefore $N_G(u_i) \cap C_0 \subseteq \{w_0\}$, so **$c_{u_1} \le 1$ and $c_{u_2} \le 1$**. Applying `step5_bipartite_C6_common_nbrs` on $I_0$ to $u_1 u_2 \notin E(G)$ and $u_1 u_3 \notin E(G)$ gives:
           $$|S_{u_1}^0 \cap S_{u_2}^0| \ge \min(8 - c_{u_1}, 8 - c_{u_2}) - 1 \ge 7 - 1 = 6 \ge 3,$$
           $$|S_{u_1}^0 \cap S_{u_3}^0| \ge \min(8 - c_{u_1}, 8 - 4) - 1 = 4 - 1 = 3 \ge 2.$$
           By verified `LD3.card_inter_tri_bound` and $|S_{u_1}^0| \le 8 - c_{u_1} \le 8$,
           $$|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge |S_{u_1}^0 \cap S_{u_2}^0| + |S_{u_1}^0 \cap S_{u_3}^0| - |S_{u_1}^0| \ge 6 + 3 - 8 = 1.$$
           Since $I_0 \subseteq V \setminus U$, we have $S_x^0 \subseteq N_G(x) \setminus U$, so verified `LD3.P3_weak_C6` (with $a = u_2, b = u_3, c = u_1$) contradicts $C_6$-freeness! $\square$

**Python Verification Summary (`/tmp/ld8plan/verify_p8b.py`, `nice -n 19 timeout 600`, `ulimit -v 1500000`, `rc = 0`):**
- Exhaustively checked all `176` labeled $5$-vertex graphs with $|E(F)| \ge 7$: `20` are $K_4 + \text{pendant}$ ($\Delta(\bar F) \ge 3$), `10` are $K_2 \vee \overline{K_3}$ ($K_3 \subseteq \bar F$), `116` contain $F_1$, `30` contain $F_2$ (only), `0` unclassified (`20 + 10 + 116 + 30 = 176`).
- Verified all `10` explicit $P_4$-witnesses and `8` $P_5$-witnesses of $F_1$, all `9` $P_4$-witnesses and `9` $P_5$-witnesses of $F_2$, and verified exhaustively across all $32 \times 32 = 1{,}024$ pairs $(S_u, S_w)$ that both $F_1$ and $F_2$ leave `0` surviving pairs.
- Verified $\Delta \ge 9$ arithmetic ($3\Delta + 7 \le 5\Delta - 10$) and both $\Delta = 8$ 7-edge closures across all feasible $(c_1, c_2, c_3)$: **ALL PASS**.

---

## 4. Barrier 3 (`P9-C` & `P8-C`): Shared `P3+u` Closure and Zero-Enumeration Algebraic Resolution of $|U| = 4$ for $\Delta \ge 8$

### 4.1 Shared $C_6$-Builder: `P3_plus_u_C6` (`P3+u`, Reused by Both $|U| = 4$ and $|U| = 5$)

**Lemma C12 (`P3_plus_u_C6`, Shared `P3+u` Pattern).**  
*Let $G = (V, E)$ be a finite simple graph, let $U, I_0 \subseteq V$ be disjoint ($U \cap I_0 = \emptyset$), and write $S_x^0 := N_G(x) \cap I_0$ for $x \in U$. Suppose $u, a, w, b \in U$ are four pairwise distinct vertices such that $aw \in E(G)$, $wb \in E(G)$, and*
$$|S_u^0 \cap S_a^0| \ge 1, \qquad |S_u^0 \cap S_b^0| \ge 2.$$
*(Equivalently by symmetry in $a, b$: $\min(|S_u^0 \cap S_a^0|, |S_u^0 \cap S_b^0|) \ge 1$ and $\max(|S_u^0 \cap S_a^0|, |S_u^0 \cap S_b^0|) \ge 2$.) Then $G$ contains a simple $C_6$.*

*Proof.* Since $|S_u^0 \cap S_a^0| \ge 1$, pick $x \in S_u^0 \cap S_a^0 \subseteq I_0$. Since $|(S_u^0 \cap S_b^0) \setminus \{x\}| \ge |S_u^0 \cap S_b^0| - 1 \ge 1$, pick $y \in (S_u^0 \cap S_b^0) \setminus \{x\} \subseteq I_0$. Then $x \neq y \in I_0$, $u, a, w, b \in U$ are pairwise distinct, and $U \cap I_0 = \emptyset$, so $(u, x, a, w, b, y)$ are six pairwise distinct vertices with $ux, xa, aw, wb, by, yu \in E(G)$, forming a simple $C_6$ in $G$. $\square$

*(Step 5 Trigger Corollary `p3_plus_u_trigger`: Under the Step 5 setup on disjoint $U, I_0$ with $|N_x^0| + g(x) \ge \Delta$ for all $x \in U$, if $u, a, w, b \in U$ are pairwise distinct with $aw, wb \in E(G)$, $ua, ub \notin E(G)$, and $\max(g(u), g(a)) + 3 \le \Delta$ and $\max(g(u), g(b)) + 2 \le \Delta$ [or symmetrically with $a, b$ swapped], then verified `LD3.step5_bipartite_C6_common_nbrs` yields $|S_u^0 \cap S_a^0| \ge 2$ and $|S_u^0 \cap S_b^0| \ge 1$, so Lemma C12 contradicts $C_6$-freeness! At $\Delta \ge 8$, the trigger is simply $\max(g(u), g(a)) \le 5$ and $\max(g(u), g(b)) \le 6$.)*

---

### 4.2 Unified $|U| = 4$ Accounting for $H[C_0] \not\cong K_3$ (Merging Subcase 4.0 and Subcase 4.1 Branch 2)

Let $\Delta \ge 8$, $|U| = 4$, and $\sum_{C \in \mathrm{comp}(H - U)} t_C \le 1$:
- If $\sum t_C = 1$, verified `LD10.exists_unique_comp_k3_or_le_two` (Lemma B1) yields $C_0 \subseteq V$ disjoint from $U$ with $|C_0| \le 3$, $|E(H - U)| = |E(H[C_0])|$, and either $H[C_0] \cong K_3$ — immediately closed by verified `LD10.case_U_eq_4_k3_killer` (Theorem B7, valid for all $\Delta \ge 7$!) — OR $|E(H[C_0])| \le 2$.
- If $\sum t_C = 0$, set $C_0 := \emptyset$; then $U \cap C_0 = \emptyset$, $|C_0| = 0 \le 3$, $|E(H[C_0])| = 0 \le 2$, and $|E(H - U)| = 0 = |E(H[C_0])|$ (by `LD3.delGraph_edges_zero_of_compHalfSum_zero`).

Thus in **BOTH** Barrier 3A ($\sum t_C = 0$) and Barrier 3B ($\sum t_C = 1, |E(H[C_0])| \le 2$), we have a subset $C_0 \subseteq V$ disjoint from $U$ with $|C_0| \le 3$, $|E(H[C_0])| \le 2$, and $|E(H - U)| = |E(H[C_0])|$. Assuming for contradiction $|S| \ge 5\Delta - 9$ (i.e. $5\Delta \le |S| + 9$), verified `LD3.k3_u4_accounting` (Lemma 6.1, which takes ONLY `hU : U.card = 4`, `hdisj : Disjoint U C₀`, `hC₀_card : C₀.card ≤ 3`, `hdel : |E(H - U)| = |E(H[C₀])|` — working verbatim when $C_0 = \emptyset$!) gives, with $I_0 := V \setminus (U \cup C_0)$ and $g(x) := d_x + c_x + e_x$:
1. $c_x \le 3$, $|S_x^0| + d_x + c_x \le \Delta$, and $|N_x^0| + g(x) = \Delta + r_x^{C_0} \ge \Delta$ for all $x \in U$;
2. $|S| + |E(G[U])| + m_{\mathrm{ex}} + e = 4\Delta + |E(H[C_0])| \le 4\Delta + 2$, whence $\Delta + |E(G[U])| + m_{\mathrm{ex}} + e \le 11$, forcing
   $$|E(G[U])| + e \le 11 - \Delta \qquad (\le 2 \text{ at } \Delta \ge 9;\; \le 3 \text{ at } \Delta \ge 8).$$

---

### 4.3 Corrected `P9-C` Center Rule (`PDREV.md` Fix, Closing $\Delta \ge 9$ via Pure $K_{3,3}$)

Before giving the strictly stronger $\Delta \ge 8$ theorem (Lemma C14), we record the short algebraic proof of `PDREV.md`'s corrected `P9-C` rule at $\Delta \ge 9$ (`|E(G[U])| + e ≤ 2`), which also illuminates the exact obstruction at $\Delta = 8$:

**Proposition C13 (`u4_p9c_center_rule`, Corrected `P9-C` for $\Delta \ge 9$).**  
*Under the unified $|U| = 4$ setup with $|E(G[U])| + e \le 2$ and $c_x \le 3$ for all $x \in U$, let $B := \{x \in U : d_x \le 1\}$ (equivalently $\bar{d}_x \ge 2$). Then $|B| \ge 3$, every $c \in B$ minimizing $e_c$ over $B$ satisfies $e_c = 0$, and choosing $c \in B$ to minimize $e_c$ and break ties by **maximizing $d_c + c_c$** yields (for the two smallest-$g$ vertices $a, b \in N := N_{\overline{G[U]}}(c)$, $g(a) \le g(b)$)*
$$M_a + M_b \le d_c + c_c + 4, \qquad \text{where } M_a := \max(g(c), g(a)),\; M_b := \max(g(c), g(b)).$$
*Consequently, for all $\Delta \ge 9$, Lemma 6.2 (`LD3.u4_triple_inter_bound`) yields $|S_a^0 \cap S_b^0 \cap S_c^0| \ge \Delta - 4 - 2 \ge 3$, closing $|U| = 4$ via pure $K_{3,3}$ (`LD3.K33_contains_C6`).*

*Proof.*
1. **$|B| \ge 3$ and $e_c = 0$:** Suppose $|U \setminus B| \ge 2$, picking distinct $y_1, y_2 \in U$ with $d_{y_1}, d_{y_2} \ge 2$. If $y_1 y_2 \in E(G)$ then $y_1, y_2$ each have at least one edge outside $\{y_1 y_2\}$, giving $|E(G[U])| \ge 3$; if $y_1 y_2 \notin E(G)$ then the edges incident to $y_1$ and $y_2$ are disjoint, giving $|E(G[U])| \ge 4$; both contradict $|E(G[U])| \le 2$. Hence $|B| \ge 3$. Since $\sum_{x \in B} e_x \le e \le 2 < |B|$, the minimum of $e_x$ over $B$ is $e_c = 0$, so $g(c) = d_c + c_c \le 1 + 3 = 4$.
2. **Checking the three orderings of $g(c)$ relative to $g(a) \le g(b)$:**
   - *Ordering (i) [$g(b) \le g(c)$]:* $M_a + M_b = 2g(c) = (d_c + c_c) + (d_c + c_c) \le d_c + c_c + 4$.
   - *Ordering (ii) [$g(a) \le g(c) < g(b)$]:* Need $g(b) \le 4$. If $d_c = 1$, $c$'s unique $G$-neighbor $w \notin \{c, b\}$ gives an edge $cw$ distinct from all $d_b$ edges incident to $b$ (as $cb \notin E(G)$), so $1 + d_b \le |E(G[U])|$, giving $d_b + e_b \le |E(G[U])| - 1 + e \le 1$, hence $g(b) = d_b + e_b + c_b \le 1 + 3 = 4$. If $d_c = 0$, $N = \{a, b, x_3\}$ with $g(b) \le g(x_3)$: if $d_b + e_b \le 1$ then $g(b) \le 4$; else $d_b + e_b \ge 2$ forces $d_b = |E(G[U])|$ and $e_b = e$ (since $d_b \le |E(G[U])|$, $e_b \le e$, and $|E(G[U])| + e \le 2$), whence $e_{x_3} = 0$ and every edge of $G[U]$ hits $b$, forcing $d_{x_3} \le 1$ and $g(b) \le g(x_3) = d_{x_3} + c_{x_3} \le 1 + 3 = 4$.
   - *Ordering (iii) [$g(c) < g(a) \le g(b)$]:* Impossible! Every $x \in N \cap B$ with $e_x = 0$ satisfies $g(a) \le g(x) = d_x + c_x \le d_c + c_c = g(c)$ (by tie-breaking maximality of $d_c + c_c$), contradiction. Yet $|N \cap B| \ge 2$ when $d_c = 0$ and $|E| \in \{0, 1, 2\}$ always leaves at least one $x \in N \cap B$ with $e_x = 0$ (since $e \le 2 - |E|$ and $|N \cap B| \ge 3 - |E|$), and when $d_c = 1$, $N = \{a, b\} \subseteq B$ (as $|E| \le 2$ and $cw \in E$) with $e \le 2 - |E| \le 1 < 2 = |N|$ also leaves at least one $x \in N$ with $e_x = 0$, contradiction! $\square$

---

### 4.4 Pure Algebraic Resolution of $|U| = 4$ for ALL $\Delta \ge 8$ (Zero 7-Graph Enumeration!)

At $\Delta = 8$, the budget widens from $2$ to $3$ (`|E(G[U])| + e ≤ 3`), introducing two new phenomena: (a) $G[U] \cong K_3 \sqcup K_1$ has $|B| = 1$; and (b) when $|B| \ge 2$, the `min e_c` rule fails on tuples such as $G[U] = \overline{K_4}, e = (0, 1, 1, 1), c = (0, 1, 3, 3)$ because the `e_c = 0` vertex has $d_c + c_c = 0$ too small while the `e = 1` vertices have $d_x + c_x + 2e_x \le 5$. Shifting the candidate set from $\{e_x = \min\}$ to the self-margin-feasible set $B_{\mathrm{ok}} := \{x \in B : d_x + c_x + 2e_x \le 5\}$ resolves **ALL** $|B| \ge 2$ graphs simultaneously in one pure algebraic proof!

**Lemma C14 (`u4_algebraic_d8`, Zero-Enumeration Algebraic Core for $|U| = 4, \Delta \ge 8$).**  
*Let $G = (V, E)$ be a finite simple graph, let $U \subseteq V$ have $|U| = 4$, and let $c_x, e_x : V \to \mathbb{N}$ satisfy $c_x \le 3$ for all $x \in U$ and $|E(G[U])| + \sum_{x \in U} e_x \le 3$. Write $d_x := |N_G(x) \cap U|$, $e := \sum_{x \in U} e_x$, $g(x) := d_x + c_x + e_x$, and $B := \{x \in U : d_x \le 1\}$. Then at least one of the following holds:*
1. *(Unique $|B| = 1$ case: `P3+u`)* *There exist four pairwise distinct $u, a, w, b \in U$ with $aw, wb \in E(G)$, $ua, ub \notin E(G)$, $\max(g(u), g(a)) \le 5$, and $\max(g(u), g(b)) \le 5$;*
2. *($|B| \ge 2$ case: `P3_weak`)* *There exist three pairwise distinct $c, a, b \in U$ with $ca, cb \notin E(G)$, $g(a) \le g(b)$, and, setting $M_a := \max(g(c), g(a))$ and $M_b := \max(g(c), g(b))$,*
   $$M_a + M_b \le d_c + c_c + 5, \qquad M_a \le 4, \qquad M_b \le 5.$$

*Proof.* First, $\sum_{x \in U} d_x = 2|E(G[U])| \le 6 < 2 \cdot 4$, so some $x \in U$ has $d_x \le 1$, i.e., $|B| \ge 1$.

- **Case 1 ($|B| = 1$):** Write $B = \{u\}$ and $U \setminus \{u\} = \{a, b, w\}$ (pairwise distinct). Every $x \in \{a, b, w\}$ has $d_x \ge 2$, so $6 \le d_a + d_b + d_w \le \sum_{x \in U} d_x = 2|E(G[U])| \le 6$. This forces **$|E(G[U])| = 3$**, **$e = 0$** (hence $e_x = 0$ for all $x \in U$), **$d_u = 0$** (hence $ua, ub \notin E(G)$), and $d_a = d_b = d_w = 2$ inside $\{a, b, w\}$, so $aw, wb \in E(G)$. Thus $g(u) = c_u \le 3$ and $g(a) = 2 + c_a \le 5$, $g(b) = 2 + c_b \le 5$, giving $\max(g(u), g(a)) \le 5$ and $\max(g(u), g(b)) \le 5$ — **Conclusion (1)**!

- **Case 2 ($|B| \ge 2$):** Define the self-margin-feasible candidate set
  $$B_{\mathrm{ok}} := \{x \in B : d_x + c_x + 2e_x \le 5\}.$$
  1. **$B_{\mathrm{ok}} \neq \emptyset$ (2-line proof):** Every $x \in B \setminus B_{\mathrm{ok}}$ has $1 + 3 + 2e_x \ge d_x + c_x + 2e_x \ge 6$, forcing $e_x \ge 1$. Meanwhile every $y \in U \setminus B$ has $d_y \ge 2$, so $2|E(G[U])| = \sum_{x \in U} d_x \ge 2|U \setminus B| = 2(4 - |B|)$, i.e., $|E(G[U])| \ge 4 - |B|$. If $B_{\mathrm{ok}} = \emptyset$, then $e \ge \sum_{x \in B} e_x \ge |B|$, whence $|E(G[U])| + e \ge (4 - |B|) + |B| = 4 > 3$, contradiction!
  2. **Choice of $c, a, b$:** Choose $c \in B_{\mathrm{ok}}$ maximizing $d_c + c_c$, breaking ties by minimizing $e_c$ (equivalently maximizing the $\mathbb{N}$-key $4(d_x + c_x) + (3 - e_x)$ over $B_{\mathrm{ok}}$, noting $e_x \le 3$). Since $c \in B$, $|N| = \bar{d}_c = 3 - d_c \in \{2, 3\}$ where $N := N_{\overline{G[U]}}(c)$. Choose distinct $a, b \in N$ minimizing $g$ on $N$ (`LD10.exists_two_min_image`) with $g(a) \le g(b)$.
  3. **Reduction to the single inequality $M_a + M_b \le d_c + c_c + 5$:** Observe that once $M_a + M_b \le d_c + c_c + 5$ is proved:
     - since $M_a \ge g(c) \ge d_c + c_c$, we immediately get $M_b \le 5$;
     - since $M_a \le M_b$ and $d_c + c_c \le 1 + 3 = 4$, we get $2M_a \le M_a + M_b \le 9$, hence $M_a \le 4$.
     Thus it suffices to prove **$M_a + M_b \le d_c + c_c + 5$**!
  4. **Proof of $M_a + M_b \le d_c + c_c + 5$ across the three orderings of $g(c)$:**
     - **Ordering (i) [$g(b) \le g(c)$]:** $M_a + M_b = 2g(c) = (d_c + c_c) + (d_c + c_c + 2e_c) \le d_c + c_c + 5$ (by $c \in B_{\mathrm{ok}}$).
     - **Ordering (ii) [$g(a) \le g(c) < g(b)$]:** Here $M_a + M_b = (d_c + c_c) + e_c + g(b)$, so we prove **$e_c + g(b) \le 5$**:
       - *Subcase $d_c = 1$:* Let $w \in U$ be the unique $G$-neighbor of $c$ ($w \notin \{c, a, b\}$). Because $cb \notin E(G)$, the edge $cw \in E(G[U])$ is distinct from all $d_b$ edges of $G[U]$ incident to $b$, so $1 + d_b \le |E(G[U])|$. Combined with $e_c + e_b \le e$ and $|E(G[U])| + e \le 3$, we get $d_b + e_c + e_b \le 2$, hence $e_c + g(b) = (d_b + e_c + e_b) + c_b \le 2 + 3 = 5$.
       - *Subcase $d_c = 0$:* Here $N = \{a, b, x_3\}$ with $g(b) \le g(x_3)$. If $d_b + e_c + e_b \le 2$, then $e_c + g(b) \le 2 + 3 = 5$. Otherwise $d_b + e_c + e_b \ge 3$; since $d_b \le |E(G[U])|$, $e_c + e_b \le e$, and $|E(G[U])| + e \le 3$, this forces equality $d_b = |E(G[U])|$, $e_c + e_b = e$, and hence $e_a = e_{x_3} = 0$. Because every edge of $G[U]$ is incident to $b$ (and $d_c = 0$), we have $d_{x_3} \le 1$, so $x_3 \in B_{\mathrm{ok}}$ (as $d_{x_3} + c_{x_3} + 0 \le 4 \le 5$) and $g(x_3) = d_{x_3} + c_{x_3} \le 4$. If $e_c \le 1$, then $e_c + g(b) \le 1 + g(x_3) \le 5$. If $e_c \ge 2$, then $c \in B_{\mathrm{ok}}$ forces $d_c + c_c \le 5 - 2e_c \le 1$; comparing $x_3 \in B_{\mathrm{ok}}$ (which has $e_{x_3} = 0 < e_c$) against $c$ via maximality of $(d_c + c_c, -e_c)$ forces $d_{x_3} + c_{x_3} < d_c + c_c \le 1$, i.e., $g(x_3) = 0$, contradicting $g(b) \le g(x_3)$ and $0 \le g(c) < g(b)$!
     - **Ordering (iii) [$g(c) < g(a) \le g(b)$]:** Here $M_a + M_b = g(a) + g(b)$, so we prove **$g(a) + g(b) \le d_c + c_c + 5$**. First observe that **every $x \in N \cap B$ satisfies $e_x \ge 1$**: indeed, if $x \in N \cap B$ had $e_x = 0$, then $d_x + c_x + 2(0) \le 4 \le 5 \implies x \in B_{\mathrm{ok}}$, so maximality of $d_c + c_c$ on $B_{\mathrm{ok}}$ would yield $g(a) \le g(x) = d_x + c_x \le d_c + c_c \le g(c)$, contradicting $g(c) < g(a)$!
       - *Subcase $d_c = 1$ ($N = \{a, b\}$, $cw \in E(G)$):* Every $y \in N \setminus B$ has $d_y \ge 2$; since $cy \notin E(G)$, $y$'s neighbors lie in $\{a, b, w\} \setminus \{y\}$. If $|N \setminus B| = 2$, then $d_a, d_b \ge 2$ forces $a, b$ both adjacent to $w$ and to each other, giving $|E(G[U])| \ge 4 > 3$, impossible. If $|N \setminus B| = 1$, say $y \in N \setminus B$ and $x \in N \cap B$, then $d_y \ge 2$ plus $cw \in E(G)$ gives $|E(G[U])| \ge 3$, forcing $e = 0$ and contradicting $e_x \ge 1$. Therefore $N \subseteq B$, so $e_a \ge 1$ and $e_b \ge 1$, giving $e \ge 2$ and hence $|E(G[U])| \le 1$. Because $d_c = 1$, we have $|E(G[U])| = 1$ ($cw$ is the sole edge of $G[U]$), forcing $d_a = d_b = 0$, $e_a = e_b = 1$, and $e_c = 0$. Then $d_a + c_a + 2e_a = c_a + 2 \le 5 \implies a \in B_{\mathrm{ok}}$, so $c_a = d_a + c_a \le d_c + c_c = 1 + c_c$. Hence $g(a) + g(b) = (c_a + 1) + (c_b + 1) \le (c_c + 2) + (3 + 1) = c_c + 6 = d_c + c_c + 5$!
       - *Subcase $d_c = 0$ ($N = U \setminus \{c\}$):* Here $|N \cap B| = |B| - 1$, so $e \ge \sum_{x \in N \cap B} e_x \ge |B| - 1$. Combined with $|E(G[U])| \ge 4 - |B|$ and $|E(G[U])| + e \le 3$, we get exact equality $|E(G[U])| = 4 - |B|$ and $e = |B| - 1$. Because all edges of $G[U]$ lie inside the $3$-element set $N$:
         - if $|B| = 2$, then $|E(G[U])| = 2$ on $3$ vertices has degree sequence $(1, 1, 2)$, giving $|B| = 3 \neq 2$, impossible;
         - if $|B| = 3$, then $|E(G[U])| = 1$ on $3$ vertices has degree sequence $(0, 1, 1)$, giving $|B| = 4 \neq 3$, impossible;
         - thus $|B| = 4$, $|E(G[U])| = 0$ ($d_x = 0$ for all $x \in U$), $e = 3$, $e_c = 0$, and $e_x = 1$ for every $x \in N$. Then $d_a + c_a + 2e_a = c_a + 2 \le 5 \implies a \in B_{\mathrm{ok}}$, so $c_a \le c_c$, giving $g(a) + g(b) = (c_a + 1) + (c_b + 1) \le (c_c + 1) + (3 + 1) = c_c + 5 = d_c + c_c + 5$! $\square$

**Theorem C15 (`case_U_eq_4_d8`, Complete Resolution of $|U| = 4$ for $\Delta \ge 8$).**  
*Let $\Delta \ge 8$, let $G$ be a finite simple $C_6$-free graph with $\deg_G(v) \le \Delta$ for all $v \in V$, let $S \subseteq E(G)$ be a strong clique, and let $H := (V, S)$. If $U \subseteq V$ satisfies $|U| = 4$ and $\sum_{C \in \mathrm{comp}(H - U)} t_C \le 1$, then $|S| \le 5\Delta - 10$.*

*Proof.* By §4.2, either $H[C_0] \cong K_3$ (closed by verified `LD10.case_U_eq_4_k3_killer` since $\Delta \ge 8 \ge 7$) or we obtain $C_0 \subseteq V$ disjoint from $U$ with $|C_0| \le 3$, $|E(H[C_0])| \le 2$, $|E(H - U)| = |E(H[C_0])|$, and (assuming $|S| \ge 5\Delta - 9$) $|E(G[U])| + e \le 11 - \Delta \le 3$ and $c_x \le 3$ for all $x \in U$. Apply Lemma C14:
- **Outcome (1):** $u, a, w, b \in U$ pairwise distinct with $aw, wb \in E(G)$, $ua, ub \notin E(G)$, $\max(g(u), g(a)) \le 5$, $\max(g(u), g(b)) \le 5$. Since $\Delta \ge 8$, `step5_bipartite_C6_common_nbrs` on $I_0$ gives $|S_u^0 \cap S_a^0| \ge 8 - 5 - 1 = 2 \ge 1$ and $|S_u^0 \cap S_b^0| \ge 2$, so Lemma C12 (`P3_plus_u_C6`) contradicts $C_6$-freeness!
- **Outcome (2):** $c, a, b \in U$ pairwise distinct with $ca, cb \notin E(G)$, $M_a + M_b \le d_c + c_c + 5$, $M_a \le 4$, $M_b \le 5$. Since $\Delta \ge 8$:
  - `step5_bipartite_C6_common_nbrs` gives $|S_c^0 \cap S_a^0| \ge \Delta - M_a - 1 \ge 8 - 4 - 1 = 3$ and $|S_c^0 \cap S_b^0| \ge \Delta - M_b - 1 \ge 8 - 5 - 1 = 2$;
  - `LD3.u4_triple_inter_bound` (Lemma 6.2) gives $\Delta + d_c + c_c \le |S_a^0 \cap S_b^0 \cap S_c^0| + M_a + M_b + 2$, whence $|S_a^0 \cap S_b^0 \cap S_c^0| \ge \Delta - 5 - 2 \ge 1$.
  Since $S_x^0 \subseteq N_G(x) \setminus U$, verified `LD3.P3_weak_C6` contradicts $C_6$-freeness! $\square$

**Python Verification Summary (`/tmp/ld8plan/verify_p8c.py`, `nice -n 19 timeout 600`, `ulimit -v 1500000`, `rc = 0`):**
- Verified Proposition C13 (`P9-C`, `PDREV`'s corrected center rule) across ALL `15,360` labeled $(G[U], e, c)$ tuples on all $2^6 = 64$ masks with $|E| + e \le 2, c_x \le 3$: `min |B| = 3`, `max e_c = 0`, `max(M_a + M_b - d_c - c_c) = 4`, **`0` failures**.
- Verified Lemma C14 (`P8-C`, every branch and intermediate assertion) across ALL `56,320` labeled $(G[U], e, c)$ tuples on all $64$ masks with $|E| + e \le 3, c_x \le 3$: `|B| = 1`: `1,024` tuples (`0` failures of `P3+u`); `|B| ≥ 2`: `55,296` tuples (`0` empty `B_ok`, `0` failures of `M_a + M_b ≤ d_c + c_c + 5`, `M_a ≤ 4`, `M_b ≤ 5`), and confirmed Ordering (iii) occurs strictly in `d_c = 0, m = 0` (`96` hits) and `d_c = 1, m = 1` (`144` hits): **ALL PASS**.

---

## 5. Barrier 4 (`P8-D`): Zero-Enumeration Algebraic Resolution of $|U| = 5$ for $\Delta \ge 8$

Rather than enumerating all $34$ non-isomorphic $5$-vertex graphs or invoking `Ham`, `2K2`, or `comp_tri`, our proof of $|U| = 5$ for $\Delta \ge 8$ builds directly on `LD3.CaseU5_Accounting` (`step4_u5_accounting`, `case_U5_compl_maxdeg_le_one` for $\Delta \ge 6$, `u5_p3weak_trigger` for $\Delta \ge 7$) and a 2-line refinement of `LD10.u5_compl_nbr_sum_bound_strong`, using **ONLY** `LD3.u5_p3weak_trigger` (`P3_weak`) and Lemma C12 (`P3_plus_u_C6`, `P3+u`)!

### 5.1 Exact Complement-Neighborhood Double Counting (Retaining $+2\sum_{r \in R} e_r$ and Exact $\mathrm{nec}(R, R)$)

**Lemma C16 (`u5_compl_nbr_sum_bound_exact`, 2-Line Sharpening of `LD10` Lemma B9).**  
*Under the hypotheses of `PROOF_1B_D10` Lemma B9 (`|U| = 5`, $2m_G = \sum_{x \in U} \bar{d}_x$, $\sum_{x \in U} e_x + 1 \le m_G$, $f(x) := d_x + e_x$), let $c \in U$, $N := \{y \in U : y \neq c \land cy \notin E(G)\}$, and $R := (U \setminus \{c\}) \setminus N$. Then (division-free in $\mathbb{N}$):*
$$2\sum_{x \in N} f(x) + 2e_c + 2\sum_{r \in R} e_r + \mathrm{nonEdgeCount}_G(N, N) + 2 \le 8|N| + \mathrm{nonEdgeCount}_G(R, R),$$
*equivalently in integers (writing $|E_{\mathrm{in}}| = |E(\overline{G[U]}[N])|$ and $|E_{\mathrm{out}}| = |E(\overline{G[U]}[R])| \le \binom{4 - |N|}{2}$):*
$$\sum_{x \in N} f(x) + e_c + \sum_{r \in R} e_r + |E_{\mathrm{in}}| + 1 \le 4|N| + |E_{\mathrm{out}}|.$$

*Proof.* Identical verbatim to `PROOF_1B_D10` Lemma B9 (`LD10/CaseU5_SumBound.lean:79–193`), making two trivial omissions of relaxations:
1. Keep the exact term $\mathrm{nonEdgeCount}_G(R, R)$ on the right-hand side instead of bounding it immediately by $2\binom{4 - |N|}{2}$ (retaining $2\sum_{x \in N} d_x + 2m_G + \mathrm{nonEdgeCount}_G(N, N) = 8|N| + \mathrm{nonEdgeCount}_G(R, R)$);
2. Use the exact partition $U = \{c\} \sqcup N \sqcup R$ to write $\sum_{x \in N} e_x + e_c + \sum_{r \in R} e_r = \sum_{x \in U} e_x \le m_G - 1$ instead of dropping $\sum_{r \in R} e_r \ge 0$.
Adding $2\sum_{x \in N} e_x + 2e_c + 2\sum_{r \in R} e_r + 2 \le 2m_G$ to the identity above and canceling $2m_G$ gives the exact inequality. $\square$

---

### 5.2 Pure Algebraic Dichotomy (`P3W` or `P3U`) When $B \neq \emptyset$

**Lemma C17 (`u5_algebraic_d8`, Zero-Enumeration Core for $|U| = 5, \Delta \ge 8$).**  
*Under the setup of Lemma C16, define $B := \{x \in U : \bar{d}_x \ge 2\} = \{x \in U : d_x \le 2\}$. Assume $B \neq \emptyset$. Then at least one of the following two conclusions holds:*
- **(P3W)** *There exist $c \in B$ and distinct $u, v \in N_{\overline{G[U]}}(c)$ with $f(u) \le f(v)$ and*
  $$\max(f(c), f(u)) + \max(f(c), f(v)) \le d_c + 5;$$
- **(P3U)** *There exist four pairwise distinct $u, a, w, b \in U$ with $aw, wb \in E(G)$, $ua, ub \notin E(G)$, $\max(f(u), f(a)) \le 5$, and $\max(f(u), f(b)) \le 6$.*

*Proof.* Split on $|B| = 1$ vs. $|B| \ge 2$:

#### Case 1: $|B| = 1$ (Closes Directly by **(P3U)** — Valid Even for $\Delta \ge 7$!)

Write $B = \{c\}$ and $N := N_{\overline{G[U]}}(c)$ ($|N| \in \{2, 3, 4\}$). Every $x \in U \setminus \{c\}$ has $\bar{d}_x \le 1$; in particular every $x \in N$ has $c$ as its **unique** non-neighbor in $U$ (so $\bar{d}_x = 1$, $d_x = 3$, and $xy \in E(G)$ for EVERY $y \in U \setminus \{c, x\}$!). Choose distinct $a, b \in N$ minimizing $f$ on $N$ with $f(a) \le f(b)$. Since $|U| = 5$, pick ANY $w \in U \setminus \{c, a, b\}$ (there are $2$ such vertices!). Then $aw, wb \in E(G)$ and $ca, cb \notin E(G)$. Recall from `PROOF_1B_D10` Lemma B10 Case 1 (`2m_G ≤ |N| + 4`):
- $|N| = 2$: $m_G \le 3 \implies e_a + e_b + e_c \le 2$. Since $e_a \le e_b$, $2e_a \le 2 \implies e_a \le 1$, so $f(c) = 2 + e_c \le 4$, $f(a) = 3 + e_a \le 4$, and $f(b) = 3 + e_b \le 5$. Thus $\max(f(c), f(a)) \le 4 \le 5$ and $\max(f(c), f(b)) \le 5 \le 6$.
- $|N| = 3$: $m_G \le 3 \implies \sum_{x \in N} e_x + e_c \le 2$, giving $f(c) = 1 + e_c \le 3$ and $e_a + e_b \le 1$, so $f(a) = 3, f(b) \le 4$. Thus $\max(f(c), f(a)) = 3 \le 5$ and $\max(f(c), f(b)) \le 4 \le 6$.
- $|N| = 4$: $m_G \le 4 \implies \sum_{x \in N} e_x + e_c \le 3$, giving $f(c) = e_c \le 3$ and $e_a + e_b \le 1$, so $f(a) = 3, f(b) \le 4$. Thus $\max(f(c), f(a)) = 3 \le 5$ and $\max(f(c), f(b)) \le 4 \le 6$.

In all three subcases, $(c, a, w, b)$ satisfies **(P3U)** (even with bounds $\le 4, \le 5$, valid for $\Delta \ge 7$)!

#### Case 2: $|B| \ge 2$

Assume for contradiction that **BOTH (P3W) and (P3U) fail** across all of $U$.
Choose $c \in B$ minimizing $e_c$ over $B$. As proved in `PROOF_1B_D10` Lemma B10 Case 2 (`m_G ≤ 2|B|`, `|B| · e_c < m_G ≤ 2|B|`), we have **$e_c \le 1$**. Set $N := N_{\overline{G[U]}}(c)$ ($|N| \in \{2, 3, 4\}$, $d_c = 4 - |N| \in \{0, 1, 2\}$) and $R := (U \setminus \{c\}) \setminus N$, and choose distinct $a, b \in N$ minimizing $f$ on $N$ ($f(a) \le f(b)$). Set $M_a := \max(f(c), f(a))$ and $M_b := \max(f(c), f(b))$. Because **(P3W)** fails at $(c, a, b)$, we have
$$M_a + M_b \ge d_c + 6.$$
We derive a contradiction in each of the three exhaustive subcases $|N| \in \{4, 3, 2\}$:

- **Subcase 2.1 ($|N| = 4$, $d_c = 0$, $R = \emptyset$, $N = \{a, b, x_3, x_4\}$ ordered $f(a) \le f(b) \le f(x_3) \le f(x_4)$):**  
  Lemma C16 gives $f(a) + f(b) + f(x_3) + f(x_4) + e_c \le 15$, while $f(c) = e_c \le 1$ and $M_a + M_b \ge 6$.
  1. *Eliminating $f(a) < f(c)$:* If $f(b) < f(c) \le 1$ then $M_a + M_b = 2e_c \le 2 < 6$; if $f(a) < f(c) \le f(b)$ then $e_c = 1, f(a) = 0$, and $3f(b) \le f(b) + f(x_3) + f(x_4) \le 14 \implies f(b) \le 4 \implies M_a + M_b = 1 + f(b) \le 5 < 6$. Thus **$f(c) \le f(a) \le f(b)$**, so $M_a = f(a)$, $M_b = f(b)$, and $f(a) + f(b) \ge 6$.
  2. *Tight bounds on all four $f$-values:*
     - $2(f(a) + f(b)) \le 15 \implies f(a) + f(b) \le 7 \implies 2f(a) \le 7 \implies f(a) \le 3$;
     - If $f(a) \le 1$ then $f(b) \ge 6 - f(a)$, giving $f(a) + 3f(b) \ge 18 - 2f(a) \ge 16 > 15$, impossible! Thus $f(a) \ge 2$, whence $3f(b) \le 15 - 2 = 13 \implies f(b) \le 4$;
     - Since $f(a) \le 3$ and $f(a) + f(b) \ge 6$, we have $f(b) \ge 3$, so $f(x_3) \ge 3$;
     - $2f(x_3) \le f(x_3) + f(x_4) \le 15 - 6 = 9 \implies f(x_3) \le 4$;
     - $f(x_4) \le 15 - (f(a) + f(b) + f(x_3)) \le 15 - (6 + 3) = 6$.
     Hence $f(c) \le 1 \le 5$, $f(a), f(b), f(x_3) \le 4 \le 5$, and $f(x_4) \le 6$.
  3. *Forcing $G[N]$ $P_3$-free:* Every pair of distinct vertices $u, v \in N$ satisfies $\max(f(c), \min(f(u), f(v))) \le 5$ and $\max(f(c), \max(f(u), f(v))) \le 6$, with $cu, cv \notin E(G)$. Because **(P3U)** fails for $u = c$, no $w \in N \setminus \{u, v\}$ can be adjacent to both $u$ and $v$; i.e., every $w \in N$ has $d_w = \deg_{G[N]}(w) \le 1$!
  4. *Contradiction:* Since $d_c = 0$ and $d_w \le 1$ for all $w \in N$, we have $2|E(G[U])| = \sum_{x \in N} d_x \le 4$, so $|E(G[U])| \le 2$. Using $m_G = 10 - |E(G[U])|$ and $\sum_{x \in N} e_x \le e \le m_G - 1 = 9 - |E(G[U])|$, we obtain
     $$\sum_{x \in N} f(x) = \sum_{x \in N} d_x + \sum_{x \in N} e_x \le 2|E(G[U])| + (9 - |E(G[U])|) = 9 + |E(G[U])| \le 11.$$
     Therefore $2(f(a) + f(b)) \le \sum_{x \in N} f(x) \le 11 \implies f(a) + f(b) \le 5$, contradicting $f(a) + f(b) \ge 6$!

- **Subcase 2.2 ($|N| = 3$, $d_c = 1$, $R = \{r\}$, $N = \{a, b, x_3\}$ ordered $f(a) \le f(b) \le f(x_3)$):**  
  Here $|E_{\mathrm{out}}| = 0$, $f(c) = 1 + e_c \le 2$, $M_a + M_b \ge 7$, and Lemma C16 gives
  $$f(a) + f(b) + f(x_3) + e_c + e_r + |E_{\mathrm{in}}| \le 11.$$
  1. *Eliminating $f(a) < f(c)$:* If $f(b) < f(c) \le 2$ then $M_a + M_b \le 4 < 7$. If $f(a) < f(c) \le f(b)$: when $e_c = 0$, $2f(b) \le 11 \implies f(b) \le 5 \implies M_a + M_b = 1 + f(b) \le 6 < 7$; when $e_c = 1$, we must have $f(a) \ge 1$ (if $f(a) = 0$ then $d_a = e_a = 0 \implies a \in B$ with $e_a = 0 < e_c$, contradicting minimality of $e_c$ on $B$!), so $2f(b) \le 11 - 1 - 1 = 9 \implies f(b) \le 4 \implies M_a + M_b = 2 + f(b) \le 6 < 7$.
  2. *Exact equality forces $G[N] \cong K_3$:* Thus **$f(c) \le f(a) \le f(b) \le f(x_3)$** and $f(a) + f(b) \ge 7$. Since $f(a) \le f(b)$, $f(b) \ge 4$ (else $f(a) + f(b) \le 6$), hence $f(x_3) \ge 4$ and $f(a) + f(b) + f(x_3) \ge 11$. Combined with $f(a) + f(b) + f(x_3) + e_c + e_r + |E_{\mathrm{in}}| \le 11$, this forces $f(a) = 3$, $f(b) = 4$, $f(x_3) = 4$, $e_c = 0$, and **$|E_{\mathrm{in}}| = 0$** (i.e., $\mathrm{nonEdgeCount}_G(N, N) = 0$, so $a x_3, x_3 b \in E(G)$!).
  3. *Contradiction:* Then $(c, a, x_3, b)$ has $a x_3, x_3 b \in E(G)$, $ca, cb \notin E(G)$, $\max(f(c), f(a)) = 3 \le 5$, and $\max(f(c), f(b)) = 4 \le 6$, contradicting failure of **(P3U)**!

- **Subcase 2.3 ($|N| = 2$, $d_c = 2$, $N = \{a, b\}$, $R = \{r_1, r_2\}$):**  
  Here $f(c) = 2 + e_c \le 3$, $M_a + M_b \ge 8$, and Lemma C16 gives
  $$f(a) + f(b) + e_c + e_{r_1} + e_{r_2} + |E_{\mathrm{in}}| \le 7 + |E_{\mathrm{out}}| \le 8,$$
  where $|E_{\mathrm{out}}| = 1 \iff r_1 r_2 \notin E(G)$ (and $|E_{\mathrm{out}}| = 0 \iff r_1 r_2 \in E(G)$), and $|E_{\mathrm{in}}| = 1 \iff ab \notin E(G)$. Check the three orderings of $f(c)$:
  1. *Ordering (i) [$f(b) < f(c) \le 3$]:* $M_a + M_b = 2f(c) \le 6 < 8$, impossible.
  2. *Ordering (ii) [$f(c) \le f(a) \le f(b)$]:* Here $f(a) + f(b) = M_a + M_b \ge 8$, forcing exact equality:
     $$f(a) + f(b) = 8, \quad e_c = e_{r_1} = e_{r_2} = 0, \quad |E_{\mathrm{in}}| = 0\;(ab \in E(G)), \quad |E_{\mathrm{out}}| = 1\;(r_1 r_2 \notin E(G)).$$
     Also $2f(a) \le 8 \implies f(a) \le 4$, and $f(a) \ge f(c) = 2 \implies f(b) = 8 - f(a) \le 6$. Thus $\max(f(c), f(a)) \le 4 \le 5$ and $\max(f(c), f(b)) \le 6$. By failure of **(P3U)** at $u = c$ with pair $(a, b)$, neither $r_1$ nor $r_2$ is adjacent to BOTH $a$ and $b$!
     Therefore each $r_i \in \{r_1, r_2\}$ is non-adjacent to $r_{3-i}$ AND to at least one of $\{a, b\}$ (while $c r_i \in E(G)$), so **$r_1, r_2 \in B$** with $1 \le d_{r_i} \le 2$ and $f(r_i) = d_{r_i} \le 2$ (as $e_{r_i} = 0$).
     - If $r_1 a \notin E(G)$: then $\{r_2, a\} \subseteq N_{\overline{G[U]}}(r_1)$, and $\max(f(r_1), f(r_2)) + \max(f(r_1), f(a)) \le 2 + 4 = 6 \le d_{r_1} + 5$ (since $d_{r_1} \ge 1$), contradicting failure of **(P3W)** at $r_1$!
     - Symmetrically if $r_2 a \notin E(G)$: **(P3W)** holds at $r_2$ with $\{r_1, a\}$, contradiction!
     - Otherwise BOTH $r_1 a \in E(G)$ and $r_2 a \in E(G)$: combined with $ab \in E(G)$, we get $d_a = 3$, hence $f(a) \ge 3$ and $f(b) = 8 - f(a) \le 5$. Because $r_1$ is NOT adjacent to both $a$ and $b$, we have $r_1 b \notin E(G)$ (and $d_{r_1} = 2$, $f(r_1) = 2$, $f(r_2) = 2$). Then at $r_1 \in B$ with $\{r_2, b\} \subseteq N_{\overline{G[U]}}(r_1)$, $\max(2, 2) + \max(2, f(b)) \le 2 + 5 = 7 = d_{r_1} + 5$, contradicting failure of **(P3W)** at $r_1$!
  3. *Ordering (iii) [$f(a) < f(c) \le f(b)$]:* Here $f(a) \le f(c) - 1 \le 2$, so $d_a \le 2 \implies$ **$a \in B$**, whence $e_c \le e_a$ by minimality of $e_c$ on $B$. Also $(2 + e_c) + f(b) = M_a + M_b \ge 8 \implies e_c + f(b) \ge 6$, which combined with Lemma C16 gives $f(a) + e_{r_1} + e_{r_2} + |E_{\mathrm{in}}| \le 1 + |E_{\mathrm{out}}| \le 2$:
     - *If $e_c = 1$:* Then $e_a \ge 1$ and $f(a) < 3 \implies f(a) \in \{1, 2\}$.
       - If $f(a) = 1$: then $d_a = 0, e_a = 1 \implies ab \notin E(G) \implies |E_{\mathrm{in}}| = 1$, forcing $e_{r_1} = e_{r_2} = 0$ and $|E_{\mathrm{out}}| = 1$ ($r_1 r_2 \notin E(G)$). Since $a$ is isolated and $r_1 r_2 \notin E(G)$, $d_{r_1}, d_{r_2} \le 2 \implies f(r_1), f(r_2) \le 2$. At $a \in B$ ($d_a = 0, f(a) = 1$) with $\{r_1, r_2\} \subseteq N_{\overline{G[U]}}(a)$, $\max(1, f(r_1)) + \max(1, f(r_2)) \le 2 + 2 = 4 \le d_a + 5 = 5$, contradicting failure of **(P3W)**!
       - If $f(a) = 2$: then $e_{r_1} = e_{r_2} = 0$, $|E_{\mathrm{in}}| = 0$ ($ab \in E(G)$), $|E_{\mathrm{out}}| = 1$ ($r_1 r_2 \notin E(G)$), and $d_a = 1, e_a = 1$ (as $e_a \ge 1$ and $ab \in E(G) \implies d_a \ge 1$). Because $d_a = 1$ and $ab \in E(G)$, $a r_1, a r_2 \notin E(G)$, so $\{r_1, r_2\} \subseteq N_{\overline{G[U]}}(a)$ and $d_{r_1}, d_{r_2} \le 2 \implies f(r_1), f(r_2) \le 2$. At $a \in B$ ($d_a = 1, f(a) = 2$), $\max(2, f(r_1)) + \max(2, f(r_2)) = 2 + 2 = 4 \le d_a + 5 = 6$, contradicting failure of **(P3W)**!
     - *If $e_c = 0$:* Then $f(c) = 2$, $f(b) \ge 6$, and $f(a) \in \{0, 1\}$:
       - If $f(a) = 0$: then $d_a = e_a = 0$, $|E_{\mathrm{in}}| = 1$, so $e_{r_1} + e_{r_2} \le 1$. Pick $r_i \in \{r_1, r_2\}$ with $e_{r_i} = 0$; since $a r_i \notin E(G)$, $d_{r_i} \le 3$ so $f(r_i) \le 3$. At $a \in B$ ($d_a = 0, f(a) = 0$) with $\{c, r_i\} \subseteq N_{\overline{G[U]}}(a)$, $\max(0, 2) + \max(0, f(r_i)) \le 2 + 3 = 5 = d_a + 5$, contradicting failure of **(P3W)**!
       - If $f(a) = 1$: then $e_{r_1} + e_{r_2} + |E_{\mathrm{in}}| \le |E_{\mathrm{out}}| \le 1$:
         - If $d_a = 0, e_a = 1$: $|E_{\mathrm{in}}| = 1 \implies e_{r_1} = e_{r_2} = 0$ and $|E_{\mathrm{out}}| = 1$ ($r_1 r_2 \notin E(G)$), giving $f(r_1), f(r_2) \le 2$. At $a \in B$ ($d_a = 0, f(a) = 1$) with $\{r_1, r_2\} \subseteq N_{\overline{G[U]}}(a)$, $\max(1, f(r_1)) + \max(1, f(r_2)) \le 4 \le d_a + 5 = 5$, contradiction!
         - If $d_a = 1, e_a = 0$: if $ab \notin E(G)$ ($|E_{\mathrm{in}}| = 1$), then $e_{r_1} = e_{r_2} = 0$ and $r_1 r_2 \notin E(G)$, and since $d_a = 1$, $a$ misses at least one $r_i \in \{r_1, r_2\}$, which satisfies $d_{r_i} \le 2 \implies f(r_i) \le 2$; at $a \in B$ ($d_a = 1, f(a) = 1$) with $\{c, r_i\} \subseteq N_{\overline{G[U]}}(a)$, $\max(1, 2) + \max(1, f(r_i)) \le 4 \le d_a + 5 = 6$, contradiction! If $ab \in E(G)$ ($|E_{\mathrm{in}}| = 0$), then $b$ is $a$'s unique $G$-neighbor, so $a r_1, a r_2 \notin E(G)$; since $e_{r_1} + e_{r_2} \le 1$, pick $r_i \in \{r_1, r_2\}$ with $e_{r_i} = 0$, giving $f(r_i) = d_{r_i} \le 3$; at $a \in B$ ($d_a = 1, f(a) = 1$) with $\{c, r_i\} \subseteq N_{\overline{G[U]}}(a)$, $\max(1, 2) + \max(1, f(r_i)) \le 2 + 3 = 5 \le d_a + 5 = 6$, contradiction!

Every subcase yields a contradiction, completing the proof! $\square$

---

### 5.3 Resolution of Any $5$-Vertex Cover for $\Delta \ge 8$

**Theorem C18 (`case_U_eq_5_d8_of_del0` & `case_U_eq_5_d8`, Complete Resolution of $|U| = 5$ for $\Delta \ge 8$).**  
*Let $\Delta \ge 8$, let $G = (V, E)$ be a finite simple $C_6$-free graph with $\deg_G(v) \le \Delta$ for all $v \in V$, let $S \subseteq E(G)$ be a strong clique, and let $H := (V, S)$. If $U \subseteq V$ is ANY $5$-vertex cover of $H$ (i.e., $|U| = 5$ and $|E(H - U)| = 0$; in particular whenever $\sum_{C \in \mathrm{comp}(H - U)} t_C = 0$), then*
$$|S| \le 5\Delta - 10.$$

*(Note: Taking $|E(H - U)| = 0$ directly lets Theorem C11 (`|U| = 3`, Section 3) call Theorem C18 directly on $C_0$ with zero circularity!)*

*Proof.* Assume for contradiction $5\Delta \le |S| + 9$. Apply verified `LD3.step4_u5_accounting` (Lemma 7.1) on $U$ ($I := V \setminus U$), obtaining $|S_x| + d_x \le \Delta$, $|N_x| + f(x) = \Delta$, $2m_G = \sum_{x \in U} \bar{d}_x$, $m_G \ge 1$, and $e + 1 \le m_G$. Set $B := \{x \in U : \bar{d}_x \ge 2\}$:
- If $B = \emptyset$: since $\Delta \ge 8 \ge 6$, verified `LD3.case_U5_compl_maxdeg_le_one` (Lemma 7.2) yields a $C_6$ in $G$, contradiction!
- If $B \neq \emptyset$: apply Lemma C17:
  - **(P3W):** Since $\Delta \ge 8 \ge 7$ and $M_a + M_b + 3 \le d_c + 8 \le \Delta + d_c$, verified `LD3.u5_p3weak_trigger` (Lemma 7.3) yields a $C_6$ in $G$, contradiction!
  - **(P3U):** With $I_0 := I = V \setminus U$, `step5_bipartite_C6_common_nbrs` on $ua, ub \notin E(G)$ gives $|S_u \cap S_a| \ge \Delta - 5 - 1 \ge 2$ and $|S_u \cap S_b| \ge \Delta - 6 - 1 \ge 1$; Lemma C12 (`P3_plus_u_C6`, swapping $a, b$ as needed) yields a $C_6$ in $G$, contradiction! $\square$

**Python Verification Summary (`/tmp/ld8plan/verify_p8d.py`, `nice -n 19 timeout 600`, `ulimit -v 1500000`, `rc = 0`):**
- Verified Lemma C16 (exact double-counting inequality) across all `1,025,920` $(G[U], e, c)$ triples (`max(LHS - RHS) = 0`).
- Executed every branch and intermediate assertion of Lemma C17 across ALL `205,184` labeled $(G[U], e)$ tuples on all $2^{10} = 1{,}024$ $5$-vertex graphs (`B = ∅`: `100`; `|B| = 1`: `1,510`; `|B| ≥ 2`: `203,574`, checking EVERY min-$e_c$ tie-breaking choice): **`0` failures** across all `444,895` evaluations (`Case2_direct_P3W`: `436,565`; `Case1_|B|=1_P3U`: `1,510`; `Case2.1_|N|=4_P3U`: `1,210`; `Case2.2_|N|=3_P3U`: `420`; `Case2.3_Ord(ii)_P3U`: `780`; `Case2.3_Ord(ii)_P3W_at_r`: `1,290`; `Case2.3_Ord(iii)_ec0_fa0`: `1,200`; `ec0_fa1_da0`: `240`; `ec0_fa1_da1`: `1,680`). Also verified Case 1 holds down to $\Delta \ge 7$.

---

## 6. Final Assembly of Theorem 1C, $\Delta = 8$ & $\Delta = 9$ Sanity Table, and Gap Audit

### 6.1 Final Assembly of Theorem 1C ($\Delta \ge 8$)

**Proof of Theorem 1C.** Let $\Delta \ge 8$, let $G = (V, E)$ be a finite simple $C_6$-free graph with $\Delta(G) \le \Delta$ (so $\deg_G(v) \le \Delta$ for every $v \in V$), and let $S \subseteq E(G)$ be any strong clique of $G$. Form the ambient spanning subgraph $H := (V, S)$ on $V$.
1. By verified `LD3.matchingNumber_le_five` (from verified `CCKP43` Lemma 4.3 at $k = 3$), $\mu(H) \le 5$.
2. By verified `LD3.tutte_berge_exists` (derived from Mathlib `SimpleGraph.tutte`), there exists $U \subseteq V$ such that $|U| + \sum_{C \in \mathrm{comp}(H - U)} t_C = \mu(H) \le 5$, whence $|U| \in \{0, 1, 2, 3, 4, 5\}$:
   - **$|U| \in \{0, 1, 2\}$:** Theorem C6 (§2, `LD8.case_U_le_2_d8`) gives $|S| \le 5\Delta - 10$.
   - **$|U| = 3$:** Theorem C11 (§3, `LD8.case_U_eq_3_d8`, invoking Theorem C18 on `ExtR3` $5$-vertex covers) gives $|S| \le 5\Delta - 10$.
   - **$|U| = 4$:** Theorem C15 (§4, `LD8.case_U_eq_4_d8`, invoking verified `LD10.case_U_eq_4_k3_killer` on $K_3$ and Lemma C14 on $|E(H[C_0])| \le 2$) gives $|S| \le 5\Delta - 10$.
   - **$|U| = 5$:** Theorem C18 (§5, `LD8.case_U_eq_5_d8`, via `LD3.delGraph_edges_zero_of_compHalfSum_zero`, `LD3.case_U5_compl_maxdeg_le_one`, Lemma C17, `LD3.u5_p3weak_trigger`, and Lemma C12) gives $|S| \le 5\Delta - 10$.

In all six cases, $|S| \le 5\Delta - 10 = 5(\Delta - 2)$. Sharpness is attained at every $\Delta \ge 8$ (including $\Delta = 8$ and $\Delta = 9$) by hairy $K_5$ ($H_{3, \Delta}$, §1.2). $\blacksquare$

---

### 6.2 $\Delta = 8$ and $\Delta = 9$ Complete Sanity Table

| Tutte–Berge Case | Bound / Mechanism in Theorem 1C | Concrete Check at $\Delta = 8$ (Target $\le 30$, Contradiction $\ge 31$) | Concrete Check at $\Delta = 9$ (Target $\le 35$, Contradiction $\ge 36$) |
|---|---|---|---|
| **Sharpness $H_{3,\Delta}$** | $\|V\| = 5(\Delta - 3)$, $\|S\| = 5\Delta - 10$ | $\|V\| = 25$, $\Delta = 8$, $\|S\| = 30 = 30$ (tight, $C_6$-free, $\max \mathrm{dist}_L = 2$) | $\|V\| = 30$, $\Delta = 9$, $\|S\| = 35 = 35$ (tight, $C_6$-free, $\max \mathrm{dist}_L = 2$) |
| **$\|U\| = 0$ ($d = 5$)** | Thm. C6: $h''(5) = 30$ (tight at $d \in \{8, 9\}$ under corrected Tool (2)) | $0 + 30 = 30 \le 30$ (tight, margin `0`) | $0 + 30 = 30 \le 35$ (margin `5`) |
| **$\|U\| = 1$ ($d = 4$)** | Thm. C6: $\Delta + h''(4) = \Delta + 22$ (handshake $d \le 5$, Tool (2) $d = 6$, Tool (3) $d = 7$) | $8 + 22 = 30 \le 30$ (tight, margin `0`) | $9 + 22 = 31 \le 35$ (margin `4`) |
| **$\|U\| = 2$ ($d = 3$)** | Thm. C6: $2\Delta + h''(3) = 2\Delta + 14$ (handshake $d \le 4$, Tool (3) $d = 5$) | $16 + 14 = 30 \le 30$ (tight, margin `0`) | $18 + 14 = 32 \le 35$ (margin `3`) |
| **$\|U\| = 3$ ($d = 2$)** | Thm. C11: $\|E(H-U)\| \le 6 \implies 3\Delta + 6$; $F \supseteq F_1, F_2 \to$ `ExtR3` $\to$ Thm. C18; 2 survivors ($K_2 \vee \overline{K_3}$, $K_4+\text{pend}$, $\|E\| = 7$) | $\|E\| \le 6$: $24 + 6 = 30 \le 30$; $F \supseteq F_1, F_2 \to$ Thm. C18; 2 survivors force $\|E(G[U])\| = e = 0 \to K_{3,3}$ ($\|Y\| \ge 3$) or `P3_weak` ($\ge 1, 3, 6$) | $\|E\| \le 6$: $27 + 6 = 33 \le 35$; 2 survivors directly satisfy $27 + 7 = 34 \le 35$ (margin `1`); $F \supseteq F_1, F_2 \to$ Thm. C18 |
| **$\|U\| = 4$ ($K_3$)** | Verified `LD10.case_U_eq_4_k3_killer` ($\Delta \ge 7$): $\max(2\Delta+10, \Delta+18, 25)$ | $\max(26, 26, 25) = 26 \le 30$ (margin `4`) | $\max(28, 27, 25) = 28 \le 35$ (margin `7`) |
| **$\|U\| = 4$ ($\|E(C_0)\| \le 2$)** | Thm. C15: unified budget $\|E(G[U])\| + e \le 11 - \Delta$; $\|B\| = 1 \to$ `P3+u`; $\|B\| \ge 2 \to B_{\mathrm{ok}}$ (`P3_weak`, margin $\le 5$) | Budget $\le 3$; $\|B\|=1$ ($K_3 \sqcup K_1$): `P3+u` $\mathrm{lb} \ge (2, 2)$; $\|B\| \ge 2$: `P3_weak` ($\ge 1, 2, 3$ tight!) | Budget $\le 2$ (Prop. C13 `P9-C` already gives $\|B\| \ge 3$, $e_c = 0$, margin $\le 4 \implies K_{3,3}$ $\|Y\| \ge 3$); Thm. C15 also gives `P3_weak` ($\ge 2, 3, 4$) |
| **$\|U\| = 5$ ($B = \emptyset$)** | Verified `LD3.case_U5_compl_maxdeg_le_one` ($\Delta \ge 6$) | $\|S_u \cap S_v\| \ge 8 - 5 = 3 \ge 1$ | $\|S_u \cap S_v\| \ge 9 - 5 = 4 \ge 1$ |
| **$\|U\| = 5$ ($B \neq \emptyset$)** | Thm. C18 (Lemma C17): $\|B\| = 1 \to$ `P3+u` ($M_a \le 4, M_b \le 5$); $\|B\| \ge 2 \to$ `P3W` (margin $\le 5$) or `P3U` ($M_a \le 5, M_b \le 6$) | `P3W`: $\mathrm{tri} \ge 1, \|S_c \cap S_b\| \ge 2, \|S_c \cap S_a\| \ge 3$ (tight!); `P3U`: $\mathrm{lb} \ge (2, 1)$ (tight!) | `P3W`: $\mathrm{tri} \ge 2, \|S_c \cap S_b\| \ge 3, \|S_c \cap S_a\| \ge 4$; `P3U`: $\mathrm{lb} \ge (3, 2)$ |

---

### 6.3 Complete Summary of Executed Python Verification Scripts (`/tmp/ld8plan/`)

All scripts ran under `ulimit -v 1500000`, `nice -n 19`, `timeout 600` (`rc = 0`, `< 5 s` each):
1. **`/tmp/ld8plan/verify_p8a.py`:** Exhaustive brute-force $P_5$-free graphs on $d \in \{1..6\}$ (confirming $\mathrm{ex}_{P_5}$ and Lemma C1's $P_4$/no-$P_4$ characterization), exact PySAT (`Glucose4`) verification of Tool (2) across $(d, r)$ with $d \ge 2$, $r \ge 1$, $d + r \le 10$ (`0` mismatches between `PDREV` formula, 3-way disjunction, and exact SAT max on that domain; for degenerate $d \in \{0, 1\}$ or $r = 0$ the disjunction can be strictly looser but remains a valid upper bound, e.g. $(1, 3)$: $3 < 6$), full $(n, d)$ table for $n \le 7, 9, 11$, and $h''$ superadditivity.
2. **`/tmp/ld8plan/verify_p8b.py`:** Exhaustive check of all `176` labeled $5$-vertex graphs with $|E| \ge 7$ (`20` $K_4+\text{pend}$, `10` $K_2 \vee \overline{K_3}$, `116` $\supseteq F_1$, `30` $\supseteq F_2$ only, `0` unclassified), explicit $P_4$/$P_5$ witnesses for $F_1$ and $F_2$, `1,024`-pair $(S_u, S_w)$ exhaustion (`0` survivors each), and $\Delta = 8, 9$ survivor arithmetic.
3. **`/tmp/ld8plan/verify_p8c.py`:** Exhaustive verification of Proposition C13 (`P9-C`, `15,360` tuples, `0` failures) and every branch assertion of Lemma C14 (`P8-C`, `56,320` tuples across all $64$ labeled 4-vertex graphs, `0` failures).
4. **`/tmp/ld8plan/verify_p8d.py`:** Exhaustive verification of Lemma C16 (`1,025,920` triples, `max(LHS - RHS) = 0`) and every branch assertion of Lemma C17 (`205,184` tuples across all $1{,}024$ labeled 5-vertex graphs, `444,895` evaluations across all min-$e_c$ ties, `0` failures).
5. **`/tmp/ld8plan/verify_sanity_d8_d9.py`:** Exact line-graph BFS ($\max \mathrm{dist}_L = 2$) and exhaustive $C_6$-freeness check of hairy $K_5$ at $\Delta = 8, 9, 10$, plus full numerical verification of the §6.2 sanity table.

---

### 6.4 Explicit List of Anything Still Unproved

**None.** Every single $\Delta \ge 9$ and $\Delta \ge 10$ barrier in `PROOF_1A.md` and `PROOF_1B_D10.md` is completely closed at **$\Delta \ge 8$** with full, self-contained, elementary, zero-enumeration algebraic proofs (and all finite claims independently verified in Python with zero exceptions). No barrier remains open at $\Delta = 8$.

Status: READY
