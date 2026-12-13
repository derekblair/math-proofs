Proof outline for planning; NOT verified; no claim.

# Detailed Proof Outline v2 (Direction #1): Large-$\Delta$ Theorem for $C_{2k}$-Free Strong Cliques

- **Status:** Proof outline for planning; NOT verified; no claim.
- **Date:** 2026-11-28 (PST)
- **Revision:** v2 — incorporates all 6 MAJOR (`F2, F4, F5, F6, F10, F11`) and 6 MINOR (`F1, F3, F7, F8, F9, F12`) findings plus the §6.3 re-ranking and §6.4 top-target first step from [LARGE_DELTA_OUTLINE_CRITIQUE.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md) (Verdict `NEEDS-CHANGES`), together with the independent Python check in [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md).
- **Target Theorem (NOT a proved/verified result):**
  > For every integer $k \ge 3$ and every finite simple $C_{2k}$-free graph $G$ with maximum degree $\Delta(G) \le \Delta$ and $\Delta \ge \Delta_0(k)$,
  > $$\omega'_2(G) \le (2k - 1)(\Delta - k + 1) = (2k - 1)\Delta - \binom{2k - 1}{2},$$
  > first for $k = 3$ ($C_6$-free, $\omega'_2(G) \le 5\Delta - 10$) with $\Delta_0(3) = 11$ (and exploring sharper $\Delta_0(3)$ down to candidate $\Delta_0(3) = 9$ and toward $\Delta \ge 6$), and then for general $k \ge 3$ (comparing the audited $O(k^3)$ bound $\Delta_0^{\mathrm{crude}}(k) = 2k^3 - 5k + 2$ against the 6-line quadratic improvement $\Delta_0^{\mathrm{quad}}(k) = \frac{7k^2 - 13k + 6}{2}$, plus a folded 10-line extremal uniqueness & linear-gap stability corollary for $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1$, and pushing toward the full repaired range $\Delta \ge 2k - 1$).
- **Primary Inputs Synthesized:** [LARGE_DELTA_OUTLINE.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE.md) (v1), [LARGE_DELTA_OUTLINE_CRITIQUE.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md), [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md), [NEXT_STRC6.md](file:///workspace/research/STRC6/NEXT_STRC6.md) (§D), [D1_PRIOR_WORK.md](file:///workspace/research/STRC6/D1_PRIOR_WORK.md), [D2_AUDIT.md](file:///workspace/research/STRC6/D2_AUDIT.md), [D2B_AUDIT.md](file:///workspace/research/STRC6/D2B_AUDIT.md), [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md), [CORRECTED_PROOF_v2.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md), [CORRECTED_PROOF_REVIEW.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_REVIEW.md), [RESULTS.md](file:///workspace/research/STRC6/d2b_runs/RESULTS.md), [RESULT_A_v2.md](file:///workspace/research/STRC6/RESULT_A_v2.md), [RESULT_D5_v2.md](file:///workspace/research/STRC6/RESULT_D5_v2.md).

---

## Changes from v1

All 6 MAJOR and 6 MINOR findings from [LARGE_DELTA_OUTLINE_CRITIQUE.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md), plus the §6.3 re-ranking and §6.4 concrete first step, were independently checked and applied below.

| Finding | Severity | v1 Lines | v2 Lines | Summary of Revision |
|---|---|---|---|---|
| **F1** | MINOR | `31, 103` | `56, 138` | Define $\Delta(G) := \max(\{0\} \cup \{\deg_G(v) : v \in V\})$ (safe for $V = \emptyset$, matching Mathlib `SimpleGraph.maxDegree`); note contradiction hypothesis forces $S \neq \emptyset, |V(H)| \ge 2$. |
| **F2** | MAJOR | `129, 424, 473` | `162–166, 492, 543` | Fix Tutte-to-Tutte–Berge apex reduction: split on deficiency $q := |V(H)| - 2\mu(H) \in \{0, 1\}$ ($U = \emptyset$) vs. $q \ge 2$ (add **$q - 2$** universal apices, not $q$); add `matchingNumber_le` (~20 LOC) and conditional Mathlib LOC estimate (`~200–350` vs `~600–1,000`) to L19 and W4. |
| **F3** | MINOR | `345–354, 454, 472` | `410–421, 524, 542` | Add multi-component superadditivity check for $h' = (0, 3, 10, 17, 26, 33)$ over all partitions of $5$ at $|U| = 0$ (covering $|V(H)| > 11$); add `L19, L32` to L39's `Depends On`; add elementary 5-line connected-component proof of $\mathrm{ex}(d, P_5) \le \lfloor 3d/2 \rfloor$ in R4/W3. |
| **F4** | MAJOR | `374, 383, 475` | `442, 451, 545` | Fix two §3.2 general-$k$ roadmap inaccuracies: (a) Barrier G1 bottleneck is $1 \le d \le \varepsilon k$ (all $d = o(k)$), not $d = O(1)$; (b) Barrier G2 Regime 1 replaces Erdős–Gallai/Woodall (which give length $\ge k$) with exact cycle-length Turán / Bondy–Bollobás pancyclicity and notes the $m_G \lesssim k^2$ handoff to Regime 3; update W6. |
| **F5** | MAJOR | `298–304, 427–428, 443, 451–453, 471` | `335–340, 495–496, 512–513, 521–523, 541` | Decouple L22 from L19 (arbitrary size-$(2k-1)$ vertex cover, needed by L38); parameterize L23 over arbitrary $H$-independent $I_0$ disjoint from $U$ and explicitly export `min(|A|, |B|) ≤ k - 2`; insert new lemma **L32b (`k3_u4_accounting`, ~80 LOC)** covering $C_0 = \emptyset$ and $r_x^{C_0}$ before L33, L36, L37. |
| **F6** | MAJOR | `440, 452, 474` | `509, 522, 544` | Drop unfeasible naive kernel `decide` reflection for L30 (`205,184` labeled `(G[U], e)` tuples; note: independent exact check of $\sum_{m=1}^{10}\binom{10}{m}\binom{m+4}{5}$ gives `205,184`, correcting the critique's `507,604` slip while confirming the same `-M 3000` infeasibility) and L37 (`56,320` $P_3$ tuples / `61,191` total); commit L30 to the 4-case algebraic hand proof (`D2B_AUDIT` §1.8) and L37 to symmetry-reduced + $c$-pruned or algebraic proof. |
| **F7** | MINOR | `34–38, 178–198, 423` | `64, 235, 491` | Update L18 to define `H : SimpleGraph V` directly on ambient vertex type $V$ (`H.Adj u v ↔ s(u, v) ∈ S`) so `H ≤ G` holds definitionally, isolated vertices in $V \setminus V(H)$ have $t_C = 0$, and $r_x^{\mathrm{out}}$ folds cleanly into $r_x^I$ (with corresponding note in §1.1 & §2.4). |
| **F8** | MINOR | `432–433` | `500–501` | Revise L27 (`ore_hamiltonian_connected`) to `Hard (~250–380 LOC)` and `Depends On: —` (moving `L4` cycle conversion to L28). |
| **F9** | MINOR | `407, 416, 429, 433–434, 442, 453` | `475, 484, 497, 501, 503, 511, 523` | Apply all 7 Lean-table polishes: L7 `~100 LOC`; L16 add `cckp_lemma43_fin`; L24 simplified 30–50 LOC greedy connected-prefix list; L28 add `L4, L18, L19, L20`; L29 exact `maxDegree = Δ`; L32 `n ≤ 2t + 1`; L38 add `L19`. |
| **F10** | MAJOR | `72–79, 388, 513–521, 566–569` | `103–112, 456, 579–588, 664–667` | Replace falsified Rank #4 ($\Delta = 2k - 2$, disproved for every $k \ge 4$ by $C_{\ge 2k}$-free, $P_{2k+2}$-free family $F_{k, k-1, 2k-2}$ achieving $2k^2 - 2k - 1$, beating the conjecture by $+(k-2)$; see [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md)) with Stronger Target S2 (exact $\Delta = 2k - 2$ bound $2k^2 - 2k - 1$ & $(k-1)$-family tie classification at $\Delta = 2k - 1$); reflect $F_{k, a, \Delta}$ in §1.4, §3.2 Barrier G3, and Plan Item 4. |
| **F11** | MAJOR | `48–54, 496–504, 522–530, 558–564` | `74–84, 348–365, 502, 558–568, 599–606, 654–662` | (a) Fold original Rank #2 directly into Target Theorem 1B as Target Corollary 1B′ (§1.2, §2.6, L28b, Plan Item 3: 10-line uniqueness & linear-gap stability for $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1$, using exact verified $|\bigcap S_v| \ge k$ rather than the critique's `+1` typo); (b) fix reversed Rank #5(1) bipartite construction to $K_{k-1, \Delta_A}$ ($k-1$ vertices in $A$) + $\Delta_B - (k-1)$ pendants at one vertex of $B$; (c) incorporate CvBKP Thm. 20(i) (`strongclique_subm.tex:582–624`) 15-line greedy path-cover shortcut (zero Lemma 4.3, zero Tutte–Berge) for $P_\ell$-free and $\{C_{\ell-1}, C_\ell, C_{\ell+1}\}$-free into Stronger Target S1. |
| **F12** | MINOR | `79, 327, 332–336, 342, 361–362, 451, 453, 476` | `112, 388–392, 397–402, 407, 429–430, 521, 523, 546` | Qualify $G_3^{(1)}$ tie at `RESULT_D5_v2:53` as unverified local observation; clarify R2 Claim B when one $w_1$ sees both $q, r$ and Claim C uniform cycle; tighten R3 consequence from $\Delta \ge 6$ to $\Delta \ge 5$; incorporate critique's verified 3-line $K_3$-killer sharpening ($2\Delta + 10 \implies \Delta \ge 7$) and analytical W7 closure eliminating $|U| = 5$ at $k = 3$ for all $\Delta \ge 6$ (retaining `unverified candidate` status). |
| **§6.3–6.4 & §5.2** | Re-ranking / Plan | `464–577` | `534–675` | Apply critique's §6.3 re-ranking (New Ranks #1–#6: S1, Complete $C_6$-free, S2, S3, Asymmetric Bipartite, Asymptotic $\chi'_s$), include §6.4 concrete first step (Linear Cycle-or-Path-Cover Dichotomy + 1,044-graph $k = 4$ test), and update Section 5 (W1–W7 statuses) and Section 7 (Items 1–5) per critique §5.2. |

- **Disputed findings:** None. All 12 findings (`F1–F12`), plus the re-ranking (§6.3) and top-target first step (§6.4), were independently verified and adopted (noting only two harmless arithmetic slips in the critique's own supporting prose — `205,184` vs `507,604` in F6, and $|\bigcap S_v| \ge k$ vs `k + 1` in F11(a) — both corrected here without disputing either finding).

---

## Contents

1. **Section 1:** Precise Target Statements, Hypothesis Accounting, Gaps, and Sharpness
2. **Section 2:** Full Proof Skeleton: $k = 3$ ($\Delta_0(3) = 11$), General $k \ge 3$ ($\Delta_0^{\mathrm{crude}}(k)$ and $\Delta_0^{\mathrm{quad}}(k)$), and Folded Uniqueness/Stability Corollary (§2.6)
3. **Section 3:** Pushing the Target Further: Closing $6 \le \Delta \le 10$ ($k = 3$) and $2k - 1 \le \Delta < \Delta_0(k)$ (General $k$)
4. **Section 4:** Complete Numbered Table of Lemmas for Lean 4 Formalization (L1–L40 + L28b, L32b)
5. **Section 5:** Weak Points, Risk Register, and Tiny Computational Checks (W1–W8)
6. **Section 6:** BOLDER TARGETS (Re-Ranked Candidate Theorems #1–#6 + Top-Target Concrete First Step)
7. **Section 7:** PLAN OF ATTACK (Updated Next 5 Concrete Work Items)

---

## 1. Precise Target Statements, Hypothesis Accounting, Gaps, and Sharpness

### 1.1 Conventions and Definitions (Standard Mathlib-Aligned)

Let $G = (V, E)$ be a **finite simple undirected graph** (no loops, no parallel edges) with maximum degree $\Delta(G) := \max(\{0\} \cup \{\deg_G(v) : v \in V\})$ (well-defined even when $V = \emptyset$, matching Mathlib `SimpleGraph.maxDegree`).
- **$C_{2k}$-free:** $G$ contains no simple cycle of length $2k$ as a subgraph (not necessarily induced; chords are allowed; equivalent to Mathlib `¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k`).
- **Strong clique and strong clique number $\omega'_2(G)$:** Two edges $e_1, e_2 \in E(G)$ are *strongly adjacent* if $\operatorname{dist}_{L(G)}(e_1, e_2) \le 2$, equivalently $\exists a \in e_1, \exists b \in e_2,\; (a = b \lor ab \in E(G))$. A **strong clique** of $G$ is a set $S \subseteq E(G)$ of pairwise strongly adjacent edges; $\omega'_2(G) := \max\{|S| : S \subseteq E(G) \text{ is a strong clique}\} = \omega(L(G)^2)$.
- **Edge-induced subgraph discipline:** Given any strong clique $S \subseteq E(G)$ (maximality of $S$ is **never** required in any step of the proof), let $H := G[S]$ denote the **edge-induced** subgraph $(V(S), S)$ with $V(H) := \bigcup_{e \in S} e \subseteq V(G)$ and $E(H) := S$. Crucially, $H$ is **not** assumed vertex-induced in $G$: four classes of non-$H$ edges of $G$ may exist relative to a vertex set $U \subseteq V(H)$ and $I := V(H) \setminus U$:
  1. $E_{\mathrm{ex}}^U := E(G[U]) \setminus E(H[U])$ (extra $G$-edges inside $U$),
  2. $E_{\mathrm{ex}}^{UI} := E_G(U, I) \setminus E_H(U, I)$ (extra $G$-edges between $U$ and $I$),
  3. $E_{\mathrm{ex}}^I := E(G[I])$ ($G$-edges inside $I$, which is independent in $H$ but need **not** be independent in $G$),
  4. $E_{\mathrm{ex}}^{\mathrm{out}} := E_G(V(H), V(G) \setminus V(H)) \cup E(G - V(H))$.
  *(Lean 4 design note — Finding F7 / L18: In Lean formalization, defining `H : SimpleGraph V` directly on the ambient vertex type $V$ via `H.Adj u v ↔ s(u, v) ∈ S` avoids subtype coercions, makes `H ≤ G` definitional, leaves every $v \in V \setminus V(H)$ as an isolated vertex of $H$ with $t_C = 0$ that can never enter a Tutte–Berge barrier $U$, and folds class 4 (`r_x^{\mathrm{out}}`) cleanly into $r_x^I$ on $I := V \setminus U$.)*
- **Matching number $\mu(H)$:** Size of a largest *ordinary* matching (pairwise vertex-disjoint edges, pairwise $L(G)$-distance $\ge 2$) in $H$. (Never an induced matching.)

### 1.2 Precise Target Statements (NOT Yet Verified Claims)

> **Target Theorem 1A ($k = 3$, $C_6$-free, audited baseline $\Delta_0(3) = 11$).**  
> Every finite simple $C_6$-free graph $G$ with $\Delta(G) \ge 11$ (more generally, with $\Delta(G) \le \Delta$ for any integer $\Delta \ge 11$) satisfies
> $$\omega'_2(G) \le 5\Delta - 10 \qquad (\text{in particular, } \omega'_2(G) \le 5\Delta(G) - 10).$$
> *(Unmodified Steps 1–7 from `D2_AUDIT` give $\Delta_0(3) = 13$; the three short refinements in `D2B_AUDIT` §1.9 give $\Delta_0(3) = 11$. Section 3.1 develops a candidate push to **$\Delta_0(3) = 9$** — with $|U| = 5$ closed analytically for $\Delta \ge 6$ and the $K_3$-killer sharpened to $\Delta \ge 7$ — and analyzes the remaining gap $6 \le \Delta \le 10$ / $6 \le \Delta \le 8$; all §3.1 extensions remain `unverified candidate` until Lean-verified.)*

> **Target Theorem 1B (General $k \ge 3$, $C_{2k}$-free, audited baseline vs. quadratic threshold + folded uniqueness & linear-gap stability).**  
> For every integer $k \ge 3$, every finite simple $C_{2k}$-free graph $G$ with $\Delta(G) \ge \Delta_0(k)$ (more generally, with $\Delta(G) \le \Delta$ for any integer $\Delta \ge \Delta_0(k)$) satisfies
> $$\omega'_2(G) \le (2k - 1)(\Delta - k + 1) = (2k - 1)\Delta - \binom{2k - 1}{2}$$
> (in particular, $\omega'_2(G) \le (2k - 1)(\Delta(G) - k + 1)$), where:
> - **Audited cubic baseline (`D2_AUDIT` / `D2B_AUDIT`):** $\Delta_0^{\mathrm{crude}}(k) := 2k^3 - 5k + 2$ (`41, 110, 227, 404` for $k = 3, 4, 5, 6$);
> - **Quadratic candidate refinement (§2.4 below, audited on paper/Python in `LARGE_DELTA_OUTLINE_CRITIQUE.md §2.4`, still `unverified candidate` until Lean-verified):** $\Delta_0^{\mathrm{quad}}(k) := \dfrac{7k^2 - 13k + 6}{2} = \dfrac{(k - 1)(7k - 6)}{2}$ (`15, 33, 58, 90` for $k = 3, 4, 5, 6$).
>
> **Target Corollary 1B′ (Extremal Uniqueness & Sharp Linear-Gap Stability — folded from v1 Rank #2, `unverified candidate`, §2.6):**  
> For every integer $k \ge 3$ and every $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1 = \dfrac{7k^2 - 13k + 8}{2}$, let $G$ be a finite simple $C_{2k}$-free graph with $\Delta(G) \le \Delta$ and let $S \subseteq E(G)$ be a strong clique with edge-induced subgraph $H := G[S]$:
> 1. *(Linear-Gap Stability):* If $|S| \ge (2k - 2)\Delta + \dfrac{3k^2 - 7k + 6}{2}$ (equivalently, deficit $\delta := (2k - 1)(\Delta - k + 1) - |S| \le \Delta - \Delta_0^{\mathrm{quad}}(k) - 1$), then $H$ is a subgraph of the hairy clique $H_{k, \Delta}$ (with a $K_{2k - 1}$ core $U$ in $G$ and every vertex of $V(H) \setminus U$ a pendant leaf in $H$); contrapositively, any strong clique $H \not\subseteq H_{k, \Delta}$ satisfies $|S| \le (2k - 2)\Delta + \dfrac{3k^2 - 7k + 4}{2}$ — a sharp linear drop of $\Omega(\Delta)$ below the extremal bound.
> 2. *(Exact Extremal Uniqueness of $H = G[S]$):* At equality $|S| = (2k - 1)(\Delta - k + 1)$, the edge-induced subgraph $H = G[S]$ is **uniquely isomorphic to $H_{k, \Delta}$** (while $G$ may additionally contain arbitrary $C_{2k}$-avoiding non-$H$ edges inside the leaf set $I$). *(Extending exact uniqueness down to the sharp boundary $\Delta \ge 2k$ remains open and is subsumed into Bolder Target New Rank #1 / S1.)*

> **Target Conjecture 1C (Full Repaired CvBKP Conj. 7 / CCKP Conj. 5 — aspirational horizon).**  
> For every integer $k \ge 3$ and every finite simple $C_{2k}$-free graph $G$ with $\Delta(G) \ge 2k - 1$ (more generally, $\Delta(G) \le \Delta$ with $\Delta \ge 2k - 1$), $\omega'_2(G) \le (2k - 1)(\Delta - k + 1)$.

### 1.3 Exactly Where Each Hypothesis Is Used

| Hypothesis | Exact Proof Steps Requiring It | What Fails If Dropped |
|---|---|---|
| **Finite simple graph** (no loops, no parallel edges) | **All steps:** Step 1 (`|V(M)| = 2|M|`, $v' \neq v$); Step 2 (finite Tutte–Berge + $|E(C)| \le \binom{2t_C+1}{2}$); Step 4 (`|E(G[U])| \le \binom{2k-1}{2}`); Steps 5–7 (simple paths & cycles). | Multigraphs can pack arbitrarily many parallel edges into a strong clique with $\mu = 1$ (e.g. $\Delta$ parallel edges). |
| **$k \ge 3$** (forbidding $C_{2k}$ with $2k \ge 6$) | **Step 1 (CCKP Lemma 4.3):** `obs:special (a)` requires $|M'| \ge 3$; Claim 4.4 Part 1 uses $|M'| = 2k - 3 \ge 3$; Claim 4.6 needs $|W| = k \ge 3$ to pick a third vertex $w \in W \setminus \{y, z\}$. **Step 5:** bipartite $C_{2k}$ walk $u - a_1 - b_1 - v - b_2 - \dots - a_{k-1} - u$ requires $k - 1 \ge 2$ ($a_1 \neq a_{k-1}, b_1 \neq b_2$). **Step 3:** $g(1) \ge g(2k-1) \iff 2(k-1)(k-3) \ge 0$ needs $k \ge 3$. | At **$k = 2$** ($C_4$-free), Lemma 4.3 is **FALSE** ($x_1$-special matching of size $4$ is $C_4$-free, [CORRECTED_PROOF_v2.md §2.1](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md#L75-L92)). (The bound $\omega'_2 \le 3\Delta - 3$ for $C_4$-free, $\Delta \ge 4$ is true by CvBKP Thm. 8(i), using a different proof; at $\Delta = 2$, $C_5$ beats $3(2)-3 = 3$.) |
| **$G$ is $C_{2k}$-free** (subgraph sense, chords allowed) | **Step 1** (forces $\mu(H) \le 2k - 1$); **Step 5** (forces $\min(|A|, |B|) \le k - 2$); **Step 6** (forbids $K_{k,k} \supseteq C_{2k}$); **Step 7** (forbids Hamiltonian $u$-$v$ path in $G[U]$ closed via $w \in S_u \cap S_v$); **$k = 3$ refinements** (KST $K_{3,3}$-freeness, $P_3$-in-$K_4$, $|U|=4$ $K_{3,3}$ in $I_0$). | Without $C_{2k}$-freeness, $K_{\Delta, \Delta}$ has $\omega'_2 = \Delta^2$ (quadratic in $\Delta$); even with $\mu(H) \le 2k-1$ retained, $K_{2k-1,\Delta}$ has $\omega'_2 = (2k-1)\Delta$ (beating the bound by $+\binom{2k-1}{2}$). |
| **$\Delta(G) \le \Delta$** (applied to **all** vertices of $G$, specifically $U$ — note $\deg_G(v) \le \Delta$ is in fact only invoked for $v \in U$, never $V(G) \setminus U$) | **Step 3** ($\deg_H(x) \le \Delta$ for $x \in U$); **Step 4** ($s_x = \Delta - \deg_H(x) \ge \deg_{G[U]\setminus H[U]}(x)$ uses $\deg_G(x) \le \Delta$ — NOT merely $\Delta(H) \le \Delta$!); **Step 6** (safe upper bound $|S_x| \le \Delta - \deg_{G[U]}(x)$ uses $\deg_G(x) \le \Delta$). | If only $\Delta(H) \le \Delta$ were assumed (allowing $\deg_G(x) > \Delta$ via extra $G$-edges), $s \ge 2m_{\mathrm{ex}}$ and $|S_x| \le \Delta - \deg_{G[U]}(x)$ both break; e.g., $H = K_{2k-1,\Delta}$ inside $G$ with extra edges could not be bounded via $s_x$. |
| **$\Delta \ge \Delta_0(k)$** | **Step 3** kills $|U| \le 2k - 2$ ($\Delta \ge 2k^2 - 3k + 4$ raw; $\Delta \ge 11$ refined at $k=3$); **Step 6** forces $|\bigcap_{v \in V(T)} S_v| \ge k$ ($\Delta \ge \Delta_0^{\mathrm{crude}}(k)$ or $\Delta_0^{\mathrm{quad}}(k)$; $\Delta \ge 11$ refined at $k=3$); **Step 7** forces $|S_u \cap S_v| \ge 1$. | Below $\Delta_0(k)$, individual inequalities of Step 3 and Step 6 have explicit step-counterexamples (see §1.4 & §3). Below $2k - 1$, the **theorem itself is FALSE** (§1.4). |
| *(NOT needed)* Connectivity (of $G$ or $H$), $\Delta(G) = \Delta$ exact, maximality of $S$, vertex-inducedness of $H$, finiteness of $V(G)$ in Step 1 | Never used anywhere in Steps 1–7. | Stating $\Delta(G) \le \Delta$ handles all $\Delta(G) \le \Delta$ uniformly without vacuity if $\Delta(G) < \Delta$. |

### 1.4 Why the Repaired Range Starts at $\Delta \ge 2k - 1$ (and What Happens for $\Delta \le 2k - 2$ and $2k - 1 \le \Delta < \Delta_0(k)$)

1. **$\Delta \le 2k - 3$ (trivially false):** $K_{\Delta + 1}$ is $C_{2k}$-free (too few vertices: $\Delta + 1 \le 2k - 2 < 2k$) with $\omega'_2(K_{\Delta+1}) = \binom{\Delta+1}{2}$, which exceeds $(2k-1)(\Delta - k + 1)$ whenever $\Delta \le 2k - 3$ (with exact excess $\binom{2k - 1 - \Delta}{2} \ge 1$; e.g. at $k = 3$, $\Delta = 3$: $K_4$ gives $6 > 5$, and the non-$2K_2$-free witness in [NEXT_STRC6.md §A.1](file:///workspace/research/STRC6/NEXT_STRC6.md#L50-L61) achieves $8 > 5$; at $\Delta = 2$, $C_5$ gives $5 > 0$).
2. **$\Delta = 2k - 2$ (nontrivially FALSE — verified for $G_k$ in [RESULT_A_v2.md](file:///workspace/research/STRC6/RESULT_A_v2.md); candidate $+(k - 2)$ strengthening via $F_{k, k-1, 2k-2}$ in [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md)):** All four published versions of the conjecture (CvBKP Conj. 7, CCKP Conj. 5, CvB Thesis Conj. 4.1.8, Cranston DS25 Conj. `\ref{CvBKP-conj}`) cover $\Delta = 2k - 2$, where hairy $K_{2k-1}$ reduces to $K_{2k-1}$ ($\omega'_2 = \binom{2k-1}{2} = (2k-1)(k-1)$).
   - **Verified $+1$ family ($G_k$, [RESULT_A_v2.md](file:///workspace/research/STRC6/RESULT_A_v2.md)):** For every $k \ge 3$, the explicit $(4k-4)$-vertex graph **$G_k$** ($K_{2k-2} - uv$ on $\{u,v\} \cup W$, $|W| = 2k-4$, plus two twins $x, y$ adjacent to $\{u,v\}$ and one pendant leaf on each $w \in W$) is simple, connected, $C_{\ge 2k}$-free, has $\Delta(G_k) = 2k - 2$, and has **every** edge in a single strong clique of size $\omega'_2(G_k) = 2k^2 - 3k + 2 = (2k - 1)(\Delta - k + 1) + 1$. At $k = 3, \Delta = 4$, `RESULT_B4_v2` proves $\max \omega'_2 = 11$ is exact. Mechanically, $G_k$ has $\mu(G_k) = 2k - 2$ and Tutte–Berge set $|U| = 2k - 2$ ($I$ independent), so it lives inside Step 3 and never triggers $|U| = 2k - 1$.
   - **Candidate unbounded $+(k - 2)$ family ($F_{k, k-1, 2k-2}$, `unverified in Lean` — Critique F10, independently Python-checked for $k = 3..7$ in [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md)):** $G_k$ is **not** extremal at $\Delta = 2k - 2$ for $k \ge 4$! More generally, for $k \ge 3$, $1 \le a \le k - 1$, $w := 2k - 2a$, and $\Delta \ge 2k - 2$, define **$F_{k, a, \Delta}$** as an independent set $A$ ($|A| = a$) completely joined to a clique $W$ ($|W| = w$) and to an independent set $X$ ($|X| = \Delta - w$), plus $p := \Delta - (2k - a - 1)$ pendant leaves on each vertex of $W$ (so $a = 1$ recovers hairy $K_{2k-1} = H_{k, \Delta}$, and $a = 2$ recovers $G_k^{(\Delta - (2k - 2))}$). Every $F_{k, a, \Delta}$ has $\Delta(F_{k, a, \Delta}) = \Delta$, is both **$C_{\ge 2k}$-free and $P_{2k + 2}$-free**, and puts all its edges into one strong clique of size
     $$|E(F_{k, a, \Delta})| = (2k^2 - 3k + a) + (2k - a)\bigl(\Delta - (2k - 2)\bigr).$$
     At $\Delta = 2k - 2$, taking **$a = k - 1$** ($w = 2$, $|V| = 5k - 7$) yields
     $$\omega'_2(F_{k, k-1, 2k-2}) = 2k^2 - 2k - 1 = (2k - 1)(k - 1) + (k - 2),$$
     tying $G_3$ at $11$ for $k = 3$, and strictly beating both the published conjecture by **$+(k - 2)$** and $G_k$ by $+(k - 3)$ for every $k \ge 4$ (e.g., $k = 4, \Delta = 6 \implies \mathbf{23 > 22 > 21}$; $k = 5, \Delta = 8 \implies \mathbf{39 > 37 > 36}$)! This also disproves the $P_{2k + 2}$-free half of CvB Thesis Conj. 4.1.8 by $+(k - 2)$ at $\Delta = 2k - 2$.
3. **$\Delta = 2k - 1$ (first valid degree of the repaired range; $(k - 1)$-family extremal non-uniqueness):** Evaluating $F_{k, a, \Delta}$ above gives
   $$(2k - 1)(\Delta - k + 1) - |E(F_{k, a, \Delta})| = (a - 1)\bigl(\Delta - (2k - 1)\bigr) = \begin{cases} -(a - 1) & \text{at } \Delta = 2k - 2 \text{ (maximized at } a = k - 1\text{)}, \\ 0 & \text{at } \Delta = 2k - 1 \text{ (all } k - 1 \text{ families } F_{k, 1}, \dots, F_{k, k-1} \text{ tie!)}, \\ (a - 1)(\Delta - (2k - 1)) > 0 & \text{for } \Delta \ge 2k \text{ and } a \ge 2 \text{ (hairy } K_{2k-1} \text{ wins strictly)}. \end{cases}$$
   Because the vertex sets of degree $\Delta$ ($A \cup W$) have strictly distinct sizes $2k - a \in \{k + 1, \dots, 2k - 1\}$, all $k - 1$ graphs $F_{k, 1, 2k-1}, \dots, F_{k, k-1, 2k-1}$ are pairwise non-isomorphic and tie at $(2k - 1)k$ (`unverified in Lean`, slated for Plan Item 4). At $k = 3, \Delta = 5$, [RESULT_D5_v2.md](file:///workspace/research/STRC6/RESULT_D5_v2.md#L53) certifies $\omega'_2(G) \le 15$ (sharp via hairy $K_5$, with $G_3^{(1)} = F_{3, 2, 5}$ also tying at $15$ as an unverified local observation, slated for Lean certification in Plan Item 4).
4. **The open gap $2k - 1 \le \Delta < \Delta_0(k)$:**
   - **For $k = 3$ ($C_6$-free):** $\Delta = 5$ is already certified (`RESULT_D5_v2`, $\omega'_2 \le 15$). Under the audited baseline $\Delta_0(3) = 11$, the **open gap** is the 5 finite degrees **$\Delta \in \{6, 7, 8, 9, 10\}$** (under §3.1's candidate $\Delta_0(3) = 9$, only **$\Delta \in \{6, 7, 8\}$**, with $|U| = 5$ analytically closed for all $\Delta \ge 6$ and $C_0 = K_3$ at $|U| = 4$ sharpened to $\Delta \ge 7$). In [RESULTS.md](file:///workspace/research/STRC6/d2b_runs/RESULTS.md) (`search_k3_delta6_14_v2.py`) and [NEXT_STRC6.md §A.1](file:///workspace/research/STRC6/NEXT_STRC6.md#L53-L62), all structured constructions and heuristic searches across $\Delta \in \{6, \dots, 14\}$ peak at exactly $5\Delta - 10$.
   - **For general $k \ge 4$:** The **open gap** is **$2k - 1 \le \Delta \le \Delta_0(k) - 1$** — i.e., $7 \le \Delta \le 109$ (cubic baseline) or $7 \le \Delta \le 32$ (quadratic candidate) at $k = 4$, and $2k - 1 \le \Delta < \frac{7k^2 - 13k + 6}{2}$ in general. **These gaps are left explicitly OPEN by Target Theorems 1A–1B**; Section 3 analyzes exactly which step fails in each gap and what new ideas can close them.

### 1.5 Sharpness Example: Hairy $K_{2k-1}$ and Its Complete Check

For any integers $k \ge 3$ and $\Delta \ge 2k - 1$ (in fact $\Delta \ge 2k - 2$), define the **hairy clique** $H_{k,\Delta}$:
- **Vertices:** $V(H_{k,\Delta}) := A \sqcup B$, where $A = \{a_1, \dots, a_{2k-1}\}$ is a core clique of size $2k - 1$, and $B = \bigsqcup_{i=1}^{2k-1} L_i$ attaches $p := \Delta - (2k - 2) \ge 1$ pendant leaves $L_i = \{b_{i,1}, \dots, b_{i,p}\}$ to each core vertex $a_i$. Total order: $|V(H_{k,\Delta})| = (2k - 1)(p + 1) = (2k - 1)(\Delta - 2k + 3)$.
- **Edges:** $E(H_{k,\Delta}) := \{a_i a_j : 1 \le i < j \le 2k - 1\} \cup \{a_i b_{i,r} : 1 \le i \le 2k - 1,\; 1 \le r \le p\}$.

**Complete verification of all four properties:**
1. **Simple & exact maximum degree $\Delta$:** Every core vertex $a_i \in A$ has degree $(2k - 2) + p = \Delta$; every leaf $b_{i,r} \in B$ has degree $1 \le \Delta$. Hence $\Delta(H_{k,\Delta}) = \Delta$.
2. **$C_{2k}$-free (in fact $C_{\ge 2k}$-free):** Every vertex on a simple cycle $C$ has at least $2$ distinct neighbors on $C$ (degree $\ge 2$). Since $\deg(b_{i,r}) = 1$ for all $b_{i,r} \in B$, we have $V(C) \cap B = \emptyset$, so $V(C) \subseteq A$ and $|V(C)| \le |A| = 2k - 1 < 2k$. Thus $H_{k,\Delta}$ contains no $C_{2k}$.
3. **Every edge belongs to one strong clique:** Let $e_1, e_2 \in E(H_{k,\Delta})$. Every edge of $H_{k,\Delta}$ has at least one endpoint in $A$, say $a_i \in e_1 \cap A$ and $a_j \in e_2 \cap A$. If $i = j$, then $e_1 \cap e_2 \neq \emptyset$ ($\operatorname{dist}_{L} \le 1$); if $i \neq j$, then $a_i a_j \in E(H_{k,\Delta})$ bridges $e_1$ and $e_2$ ($\operatorname{dist}_{L} \le 2$). Thus $S = E(H_{k,\Delta})$ is a strong clique.
4. **Exact edge count & matching number:**
   $$\omega'_2(H_{k,\Delta}) = |E(H_{k,\Delta})| = \binom{2k - 1}{2} + (2k - 1)(\Delta - 2k + 2) = (2k - 1)\bigl((k - 1) + \Delta - 2k + 2\bigr) = (2k - 1)(\Delta - k + 1) = (2k - 1)\Delta - \binom{2k - 1}{2}.$$
   At $k = 3$: $|V(H_{3,\Delta})| = 5(\Delta - 3)$ and $|E(H_{3,\Delta})| = 10 + 5(\Delta - 4) = 5\Delta - 10$ (at $\Delta = 5$: $10$ vertices, $15$ edges, Lean-verified in `HairyK5.lean`). Moreover, the $2k - 1$ edges $\{a_i b_{i,1} : 1 \le i \le 2k - 1\}$ form a strong-clique matching of size $2k - 1$ (attaining CCKP Lemma 4.3's bound $\mu(H) = 2k - 1$), and $U = A$ achieves $|U| = 2k - 1$ with $m_G = m_{\mathrm{ex}} = s = 0$ (equality in Step 4).
5. **Non-induced supergraph variant (important structural check):** Pairing the $p$ pendant leaves of each $a_i$ into $\lfloor p / 2 \rfloor$ disjoint sibling edges inside $L_i$ preserves $\Delta(G) = \Delta$ and $C_{2k}$-freeness (every block outside $K_{2k-1}$ is a $K_3$ or $K_2$), adds $(2k-1)\lfloor p/2 \rfloor$ non-$H$ edges inside $I$, and keeps $\omega'_2(G) = (2k-1)(\Delta - k + 1)$ — illustrating both non-uniqueness of extremal host graphs $G$ for all $\Delta \ge 2k$ and why $H = G[S]$ is genuinely non-induced even at equality.

---

## 2. Full Proof Skeleton: $k = 3$ ($\Delta_0(3) = 11$), General $k \ge 3$, and Folded Stability Corollary

Let $k \ge 3$, let $G$ be a finite simple $C_{2k}$-free graph with $\Delta(G) \le \Delta$ ($\Delta \ge 2k - 1$), and let $S \subseteq E(G)$ be **any** strong clique of $G$ with edge-induced subgraph $H := G[S]$. Assume for contradiction that
$$|E(H)| \ge (2k - 1)\Delta - \binom{2k - 1}{2} + 1 = (2k - 1)(\Delta - k + 1) + 1.$$
(At $k = 3$: $|E(H)| \ge 5\Delta - 9$. Note that since $k \ge 3$ and $\Delta \ge 2k - 1 > k - 1$, the right-hand side is $\ge 1$, automatically forcing $S \neq \emptyset$ and $|V(H)| \ge 2$, so $V(G) = \emptyset$ is ruled out.)

---

### 2.1 Step 1: Matching Number Bound $\mu(H) \le 2k - 1$ via Corrected CCKP Lemma 4.3

**Claim:** Every ordinary matching $M \subseteq E(H)$ satisfies $|M| \le 2k - 1$, i.e., $\mu(H) \le 2k - 1$ (at $k = 3$: $\mu(H) \le 5$).

**Proof routing:** If $|M| \ge 2k$, choose a $2k$-element subset $M_0 \subseteq M \subseteq S$. Since matchinghood and strong-cliquehood are hereditary under subsets, $M_0$ is both an ordinary matching of $G$ and a strong clique of $G$ of size $2k \ge 6$. By the **Corrected CCKP Lemma 4.3** ([CORRECTED_PROOF_v2.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md)), $G$ contains a simple cycle $C_{2k}$, contradicting $C_{2k}$-freeness.

**Why the arXiv `2003.10139v1` proof cannot be imported verbatim (and how the corrected proof works):**
Independent audits ([D2_AUDIT.md §1.3](file:///workspace/research/STRC6/D2_AUDIT.md#L128-L185), [D2B_AUDIT.md §1.1](file:///workspace/research/STRC6/D2B_AUDIT.md#L41-L81), [CORRECTED_PROOF_REVIEW.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_REVIEW.md)) confirmed the *statement* of CCKP Lemma 4.3 is true for all $k \ge 3$, while diagnosing and repairing three literal preprint bugs (**L1–L3**) and four omitted/compressed steps (**L4a–d**):
- **L1 (`Main_2020_3_22.tex:641–643`):** Defining $W(x) \subseteq V(M) \cap N_G(x)$ failed to exclude $x'$, forcing $x' \in W(x)$ and $x \in W'(x)$. *Repair:* define valid $x$-transversals strictly inside $V(M \setminus \{xx'\}) \cap N_G(x)$, so $\{x, x'\}$, $W$, and $W'$ are pairwise disjoint.
- **L2 (`lines 642, 686, 706, 745`):** Fixing one arbitrary maximum $W(v)$ per vertex fails when $v$ sees both endpoints of an edge in $M \setminus \{vv'\}$ (explicit 12-vertex counterexample to literal `line 706` and lift to all $k \ge 4$ in [CORRECTED_PROOF_v2.md §3.2](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md#L125-L131)). *Repair:* prove Claims 4.4–4.6 in **transversal-free** form on $3$ or $4$ distinct edges of $M$ (any 3-edge triangle, 4-edge fan with $P_3$, 4-edge fan with mate-$P_3$, or 4-edge fan with mate-edge forces $C_{2k}$), then derive the universal-over-all-valid-transversals corollaries.
- **L3 (`line 748`):** Typo `$|M'| = 2m - 3 \ge 5$` while $k = 3$ is still live. *Repair:* use $|M'| = 2k - 3 \ge 3$ and keep Claim 4.6 Subcase 2 uniform for all $k \ge 3$.
- **L4a–d:** Supply full proofs of Observation 4.1(a)–(b), size-$4$/size-$5$ special-matching consequences, the mate-lifting helper (`xmPath_lift_from_mate`) bundled into the 3-case Failure Corollary (`L = 1` isolated, `L = 2` $v$-special, `L = 3` $v'$-special), the symmetric Claim 4.4(b) helper, 6-line pigeonhole for a size-$k$ transversal (`exists_large_transversal`), and Rédei's theorem for semicomplete digraphs (CCKP Lemma 2.1 Part 1).

Once $W$ is a valid $x$-transversal of size $k \ge 3$, $C_{2k}$-freeness forces both $W$ and $W'$ to be independent sets, making $G[W \cup W']$ bipartite; Rédei's theorem yields an alternating $P_{2k-1}$ in $W \cup W'$ closed via $x$ to a $C_{2k}$, contradiction. This entire module is already designed for standalone Lean formalization in [cckp43/PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md) (`7` files, ~`1,890` LOC).

---

### 2.2 Step 2: Tutte–Berge vs. Gallai–Edmonds — Exact Form Used

**Choice: Tutte–Berge formula** (not full Gallai–Edmonds structure theorem).
- *Why Tutte–Berge suffices and is strictly preferable:* We never need the finer $(D, A, C)$ canonical partition, factor-criticality of odd components, or matching-augmenting properties of Gallai–Edmonds. We only need **one** barrier set $U \subseteq V(H)$ attaining the matching-number formula, and Tutte–Berge is a ~25-line corollary of Tutte's 1-factor theorem via the **$(q - 2)$-apex reduction** (Mathlib availability of Tutte's theorem / Tutte–Berge to be checked by the Lean planner):
  - Set matching deficiency $q := |V(H)| - 2\mu(H) \ge 0$.
  - If $q = 0$: take $U = \emptyset$ ($H$ has a 1-factor, so $o(H) = 0$ and $\frac{1}{2}(|V(H)| + 0 - 0) = \mu(H)$).
  - If $q = 1$: take $U = \emptyset$ ($|V(H)| = 2\mu(H) + 1$ is odd $\implies o(H) \ge 1$, matching the easy upper bound $o(H) \le |V(H)| - 2\mu(H) = 1$, so $\frac{1}{2}(|V(H)| - 1) = \mu(H)$).
  - If $q \ge 2$: form $H' := H \vee K_{q - 2}$ by adding **$q - 2$** universal apex vertices $A$ (note: adding $q$ apices would give $H'$ a 1-factor and yield nothing!). Then $|V(H')| = 2(|V(H)| - \mu(H) - 1)$ is **even**, and $H'$ has **no** 1-factor (any 1-factor of $H'$ covers at most $q - 2$ vertices of $H$ via $A$, leaving $\ge 2\mu(H) + 2$ vertices to match inside $H$, impossible). By Tutte's 1-factor theorem, $\exists S' \subseteq V(H')$ with $o(H' - S') > |S'|$, hence by even parity $o(H' - S') \ge |S'| + 2 \ge 2$. Since any $a \in A \setminus S'$ would make $H' - S'$ connected ($o(H' - S') \le 1$), we must have $A \subseteq S'$. Setting $U := S' \setminus A \subseteq V(H)$ gives $o(H - U) = o(H' - S') \ge (|U| + q - 2) + 2 = |U| + |V(H)| - 2\mu(H)$, matching the easy direction and proving equality.

**Exact form of Tutte–Berge invoked:**
For any finite simple graph $H$, let $o(H - U)$ denote the number of connected components of $H - U$ of odd vertex cardinality. Then there exists a subset $U \subseteq V(H)$ such that
$$\mu(H) = \frac{1}{2}\Bigl(|V(H)| + |U| - o(H - U)\Bigr).$$
Equivalently, setting $t_C := \lfloor |V(C)| / 2 \rfloor \in \mathbb{Z}_{\ge 0}$ for each connected component $C \in \mathrm{comp}(H - U)$, every component satisfies $|V(C)| = 2t_C + \mathbf{1}_{|V(C)|\text{ odd}}$; summing over all $C$ yields $|V(H)| - |U| = 2\sum_C t_C + o(H - U)$ and hence:
$$|U| + \sum_{C \in \mathrm{comp}(H - U)} t_C = \mu(H) \le 2k - 1.$$

**Superadditivity bound on $|E(H - U)|$:**
Set $d := 2k - 1 - |U| \ge \sum_{C \in \mathrm{comp}(H - U)} t_C \ge 0$.
- Every component $C$ with $t_C = 0$ has $|V(C)| = 1$ and $|E(C)| = 0$.
- Every component $C$ has $|V(C)| \le 2t_C + 1$ and therefore $|E(C)| \le f(t_C) := \binom{2t_C + 1}{2} = 2t_C^2 + t_C$.
- Because $f(0) = 0$, $f$ is strictly increasing on $\mathbb{Z}_{\ge 0}$, and $f(a + b) - f(a) - f(b) = 4ab \ge 0$ for all $a, b \ge 0$ (superadditivity),
$$|E(H - U)| = \sum_{C \in \mathrm{comp}(H - U)} |E(C)| \le \sum_C f(t_C) \le f\!\left(\sum_C t_C\right) \le f(d) = \binom{2d + 1}{2} = d(2d + 1).$$
*(Explicit $k = 3$ values of $f(d)$ for $d = 0, 1, 2, 3, 4, 5$: `0, 3, 10, 21, 36, 55`.)*

---

### 2.3 Step 3: Case $|U| \le 2k - 2$ ($1 \le d \le 2k - 1$)

Every edge of $H$ either lies inside $H - U$ or has at least one endpoint in $U$. Using $\deg_H(x) \le \deg_G(x) \le \Delta$ for all $x \in U$:
$$|E(H)| \le |U|\Delta + |E(H - U)| \le (2k - 1 - d)\Delta + d(2d + 1).$$
This satisfies $|E(H)| \le (2k - 1)\Delta - \binom{2k-1}{2} = (2k - 1)\Delta - (2k - 1)(k - 1)$ if and only if
$$d\Delta \ge d(2d + 1) + (2k - 1)(k - 1) \iff \Delta \ge g_k(d) := 2d + 1 + \frac{(2k - 1)(k - 1)}{d}.$$
On $(0, \infty)$, $g_k''(d) = \frac{2(2k-1)(k-1)}{d^3} > 0$, so $g_k$ is strictly convex on $[1, 2k - 1]$ and attains its maximum at an endpoint:
- $d = 1$ ($|U| = 2k - 2$): $g_k(1) = 3 + (2k - 1)(k - 1) = \mathbf{2k^2 - 3k + 4}$;
- $d = 2k - 1$ ($|U| = 0$): $g_k(2k - 1) = (4k - 1) + (k - 1) = \mathbf{5k - 2}$.

Since $g_k(1) - g_k(2k - 1) = 2(k - 1)(k - 3) \ge 0$ for all $k \ge 3$, we obtain the exact general-$k$ Step 3 threshold:
$$\Delta_3^{\mathrm{raw}}(k) := \max(2k^2 - 3k + 4,\; 5k - 2) = 2k^2 - 3k + 4 \qquad (\forall\, k \ge 3).$$

**Explicit $k = 3$ Step 3 raw numerics ($\binom{5}{2} = 10$):**

| $\|U\|$ | $d = 5 - \|U\|$ | Max component order $2d + 1$ | Raw $f(d) = \binom{2d+1}{2}$ | Inequality $\|U\|\Delta + f(d) \le 5\Delta - 10$ | Exact $g_3(d)$ | Raw $\Delta$ threshold |
|---:|---:|---:|---:|---|---:|---:|
| 4 | 1 | 3 | 3 | $4\Delta + 3 \le 5\Delta - 10$ | $13.00$ | **13** |
| 3 | 2 | 5 | 10 | $3\Delta + 10 \le 5\Delta - 10$ | $10.00$ | **10** |
| 2 | 3 | 7 | 21 | $2\Delta + 21 \le 5\Delta - 10$ | $10.33$ | **11** |
| 1 | 4 | 9 | 36 | $\Delta + 36 \le 5\Delta - 10$ | $11.50$ | **12** |
| 0 | 5 | 11 | 55 | $55 \le 5\Delta - 10$ | $13.00$ | **13** |

*General-$k$ Step 3 raw thresholds:* $k = 3 \to \mathbf{13}$, $k = 4 \to \mathbf{24}$, $k = 5 \to \mathbf{39}$, $k = 6 \to \mathbf{58}$, $k = 7 \to \mathbf{81}$, $k = 8 \to \mathbf{108}$.

---

### 2.4 Steps 4–7: Case $|U| = 2k - 1$ (Vertex Cover of $H$)

When $|U| = 2k - 1$, $d = 0$, so $t_C = 0$ ($|V(C)| = 1$) for every component $C$ of $H - U$. Hence $I := V(H) \setminus U$ is an **independent set in $H$** (not necessarily in $G$), i.e., $U$ is a vertex cover of $H$.

#### Step 4: Exact Slack Accounting (All 4 Non-$H$ Edge Types Tracked)
For every $x \in U$, define:
- $d_x := \deg_{G[U]}(x) \in \{0, \dots, 2k - 2\}$, and $\bar{d}_x := (2k - 2) - d_x = \deg_{\overline{G[U]}}(x)$;
- $m_G := \binom{2k-1}{2} - |E(G[U])| = |E(\overline{G[U]})| \ge 0$, and $m_{\mathrm{ex}} := |E(G[U]) \setminus E(H[U])| \ge 0$;
- $s_x := \Delta - \deg_H(x) \ge 0$, $s := \sum_{x \in U} s_x$;
- $d_x^{\mathrm{slack}} := \Delta - \deg_G(x) \ge 0$, $r_x^I := |(N_G(x) \setminus N_H(x)) \cap I| \ge 0$, $r_x^{\mathrm{out}} := |N_G(x) \cap (V(G) \setminus V(H))| \ge 0$;
- $e_x := d_x^{\mathrm{slack}} + r_x^I + r_x^{\mathrm{out}} \ge 0$, and $e := \sum_{x \in U} e_x \ge 0$.

Because $I$ is independent in $H$, every edge of $H[U]$ is counted twice in $\sum_{x \in U} \deg_H(x)$ and every edge of $E_H(U, I)$ once:
$$|E(H)| = \sum_{x \in U} \deg_H(x) - |E(H[U])| = (2k - 1)\Delta - s - \left(\binom{2k - 1}{2} - m_G - m_{\mathrm{ex}}\right) = (2k - 1)\Delta - \binom{2k - 1}{2} + m_G + m_{\mathrm{ex}} - s.$$
Partitioning $N_G(x)$ into $N_H(x) \cap U$, $N_H(x) \cap I$, $(N_G(x) \setminus N_H(x)) \cap U$, and $(N_G(x) \setminus N_H(x)) \setminus U$ yields
$$s_x = \deg_{G[U]\setminus H[U]}(x) + e_x \ge \deg_{G[U]\setminus H[U]}(x), \qquad s = 2m_{\mathrm{ex}} + e \ge 2m_{\mathrm{ex}}.$$
The contradiction hypothesis $|E(H)| \ge (2k - 1)\Delta - \binom{2k-1}{2} + 1$ therefore forces:
$$m_G + m_{\mathrm{ex}} - s = m_G - m_{\mathrm{ex}} - e \ge 1,$$
which immediately implies:
1. **$m_G \ge m_{\mathrm{ex}} + e + 1 \ge 1$** (so $G[U]$ has at least one non-edge, and extra edges $m_{\mathrm{ex}} > 0$ strictly hurt a counterexample);
2. **$e \le m_G - m_{\mathrm{ex}} - 1 \le m_G - 1 \le \binom{2k-1}{2} - 1 = 2k^2 - 3k$**;
3. **$s \le m_G + m_{\mathrm{ex}} - 1 \le \binom{2k-1}{2} - 1 = 2k^2 - 3k$**;
4. **Cancellation identity (eliminating $H[U]$):** letting $N_x := N_H(x) \cap I$ and $S_x := N_G(x) \cap I$:
   $$|N_x| = \Delta - (s_x + \deg_{H[U]}(x)) = \Delta - (e_x + d_x), \qquad |N_x| \le |S_x| = |N_x| + r_x^I \le \Delta - d_x.$$
   *(Critical safety warning from [D2B_AUDIT.md §2.1(1)](file:///workspace/research/STRC6/D2B_AUDIT.md#L310-L315): $|S_x|$ can exceed $|N_x|$ by up to $r_x^I \le e_x$, so any upper bound on $|S_x|$ MUST use the safe bound $\Delta - d_x$, never $\Delta - d_x - e_x$. Lean note — Finding F7 / L18: when `H : SimpleGraph V` is defined on the ambient vertex type $V$ with $I := V \setminus U$, $r_x^{\mathrm{out}}$ disappears into $r_x^I$ and $e_x = d_x^{\mathrm{slack}} + r_x^I$, while every isolated vertex of $H$ in $V \setminus V(H)$ has $t_C = 0$ and never enters $U$.)*

#### Step 5: Bipartite $C_{2k}$ Forces Large Common $I$-Neighborhoods for Every Non-Edge in $U$
Let $u, v \in U$ be distinct with $uv \notin E(G)$. Define
$$A := N_u \setminus S_v = (N_H(u) \cap I) \setminus N_G(v), \qquad B := N_v \setminus S_u = (N_H(v) \cap I) \setminus N_G(u).$$
- **Disjointness:** $A, B \subseteq I$ are disjoint from $\{u, v\} \subseteq U$, and $A \cap B = \emptyset$ (since $a \in A \implies a \in N_H(u) \subseteq N_G(u) \implies a \notin B$).
- **Complete bipartite $G$-edges between $A$ and $B$:** For every $a \in A, b \in B$, $ua, vb \in E(H)$ are vertex-disjoint edges of the strong clique $S$, while $uv \notin E(G)$, $ub \notin E(G)$ (as $b \notin N_G(u)$), and $va \notin E(G)$ (as $a \notin N_G(v)$). Hence **$ab \in E(G)$** for all $a \in A, b \in B$. *(Subtracting $N_G$, not $N_H$, is essential here.)*
- **$C_{2k}$ obstruction:** If $|A| \ge k - 1$ and $|B| \ge k - 1$ (using $k \ge 3$, so $k - 1 \ge 2$), pick distinct $a_1, \dots, a_{k-1} \in A$ and $b_1, \dots, b_{k-1} \in B$; then
  $$u - a_1 - b_1 - v - b_2 - a_2 - b_3 - a_3 - \cdots - b_{k-1} - a_{k-1} - u$$
  is a simple cycle of length $2k$ in $G$, contradiction!
- **Resulting common-neighborhood lower bound:** Therefore $\min(|A|, |B|) \le k - 2$, whence
  $$|S_u \cap S_v| \ge \min(|N_u|,\; |N_v|) - (k - 2) = \Delta - \max(d_u + e_u,\; d_v + e_v) - (k - 2).$$
  *(At $k = 3$: $|S_u \cap S_v| \ge \Delta - \max(d_u + e_u, d_v + e_v) - 1$.)*

#### Step 6: Component Size Bound in $\overline{G[U]}$ via $K_{k, k} \supseteq C_{2k}$ — Cubic Audited Baseline vs. New 6-Line Quadratic Bound
Suppose the complement graph $\overline{G[U]}$ has a connected component $K$ of size $|V(K)| \ge k$. Prune a spanning tree of $K$ to a $k$-vertex tree $T \subseteq \overline{G[U]}$ ($|E(T)| = k - 1$), root $T$ at $v_1 \in V(T)$, and orient all $k - 1$ edges away from $v_1$.

- **Version 6A — Audited Cubic Baseline (`D2_AUDIT` / `D2B_AUDIT`, $\Delta_0^{\mathrm{crude}}(k) = 2k^3 - 5k + 2$):**
  For any oriented edge $(x \to y) \in E(T)$, $d_x, d_y \le 2k - 3$, so using the safe bound $|S_x| \le \Delta - d_x$:
  $$|S_x \setminus S_y| = |S_x| - |S_x \cap S_y| \le \max(e_x,\; e_y + d_y - d_x) + (k - 2) \le s + 3k - 5 =: C.$$
  By the tree union bound $S_{v_1} \setminus \bigcap_{v \in V(T)} S_v \subseteq \bigcup_{(x \to y) \in E(T)} (S_x \setminus S_y)$ and $|S_{v_1}| \ge |N_{v_1}| \ge \Delta - s - (2k - 3)$:
  $$\left|\bigcap_{v \in V(T)} S_v\right| \ge \Delta - ks - (3k^2 - 6k + 2).$$
  Since $s \le 2k^2 - 3k$, this is $\ge k$ whenever
  $$\Delta \ge \Delta_0^{\mathrm{crude}}(k) := k(2k^2 - 3k) + 3k^2 - 5k + 2 = \mathbf{2k^3 - 5k + 2}$$
  (`41, 110, 227, 404` for $k = 3, 4, 5, 6$). Choosing $k$ distinct vertices in $\bigcap_{v \in V(T)} S_v \subseteq I$ forms $K_{k, k} \supseteq C_{2k}$ with $V(T) \subseteq U$, contradiction!

- **Version 6B — 6-Line Quadratic Improvement (independently audited on paper + `6,000` adversarial trials in `LARGE_DELTA_OUTLINE_CRITIQUE.md §2.4`; still `unverified candidate` until Lean-verified; $\Delta_0^{\mathrm{quad}}(k) = \frac{7k^2 - 13k + 6}{2}$):**
  Notice why Version 6A was cubic: bounding $e_x, e_y \le s$ on all $k - 1$ edges of $T$ multiplied $s = O(k^2)$ by $k$. Working directly on $N_v := N_H(v) \cap I \subseteq S_v$ eliminates this factor of $k$ completely! *(Lean discipline: perform all subtractions below in `ℤ` via `(· : ℤ)` casts of `Finset.card` to avoid `ℕ` truncated-subtraction hazards.)*
  1. *Asymmetric $N_x \setminus N_y$ bound (valid for every non-edge $xy \notin E(G[U])$):* Recall $A = N_x \setminus S_y$ and $B = N_y \setminus S_x$ satisfy $\min(|A|, |B|) \le k - 2$ (Step 5).
     - If $|A| \le k - 2$: since $N_x \setminus N_y \subseteq A \cup (S_y \setminus N_y)$ and $|S_y \setminus N_y| = r_y^I \le e_y$, we get
       $$|N_x \setminus N_y| \le (k - 2) + r_y^I \le e_y + (k - 2).$$
     - If $|B| \le k - 2$: then $|S_x \cap N_y| = |N_y| - |B| \ge \Delta - d_y - e_y - (k - 2)$. Since $N_x \subseteq S_x$ and $|S_x| \le \Delta - d_x$ (the safe bound!),
       $$|N_x \setminus N_y| \le |S_x \setminus N_y| = |S_x| - |S_x \cap N_y| \le e_y + (d_y - d_x) + (k - 2).$$
     In **both** cases ($e_x$ completely cancels!):
     $$|N_x \setminus N_y| \le e_y + \max(0,\; d_y - d_x) + (k - 2).$$
  2. *Telescoping along the rooted tree $T$:* Every $y \in V(T) \setminus \{v_1\}$ is the head of exactly one oriented edge $(x \to y) \in E(T)$. Thus:
     $$\left|\bigcap_{v \in V(T)} S_v\right| \ge \left|\bigcap_{v \in V(T)} N_v\right| \ge |N_{v_1}| - \sum_{(x \to y) \in E(T)} |N_x \setminus N_y|$$
     $$\ge \Delta - \sum_{v \in V(T)} e_v - \Bigl(d_{v_1} + \sum_{(x \to y) \in E(T)} \max(0, d_y - d_x)\Bigr) - (k - 1)(k - 2).$$
     *(Root-independence identity: $d_{v_1} + \sum_{(x \to y)} \max(0, d_y - d_x) = \sum_{v \in V(T)} d_v - \sum_{xy \in E(T)} \min(d_x, d_y) \le \sum_{v \in V(T)} d_v$.)*
  3. *Double-counting $m_G$ against $\sum_{v \in V(T)} \bar{d}_v$:* Partition $E(\overline{G[U]})$ into $E_{\mathrm{in}}$ (inside $V(T)$), $E_{\mathrm{cross}}$, and $E_{\mathrm{out}}$ (inside $U \setminus V(T)$, of size $k - 1$). Then $m_G = |E_{\mathrm{in}}| + |E_{\mathrm{cross}}| + |E_{\mathrm{out}}|$ and $\sum_{v \in V(T)} \bar{d}_v = 2|E_{\mathrm{in}}| + |E_{\mathrm{cross}}|$, so
     $$m_G - \sum_{v \in V(T)} \bar{d}_v = |E_{\mathrm{out}}| - |E_{\mathrm{in}}| \le \binom{k - 1}{2} - (k - 1)$$
     (since $E(T) \subseteq E_{\mathrm{in}}$ has size $k - 1$). Using $\sum_{v \in V(T)} e_v \le e \le m_G - 1$ and $d_v = (2k - 2) - \bar{d}_v$:
     $$\sum_{v \in V(T)} e_v + \sum_{v \in V(T)} d_v \le k(2k - 2) - 1 + \binom{k - 1}{2} - (k - 1) = \frac{5k^2 - 9k + 2}{2}.$$
  4. *Final quadratic threshold:* Subtracting $(k - 1)(k - 2)$ gives
     $$\left|\bigcap_{v \in V(T)} S_v\right| \ge \Delta - \frac{7k^2 - 15k + 6}{2} \ge k \iff \Delta \ge \Delta_0^{\mathrm{quad}}(k) := \frac{7k^2 - 13k + 6}{2} = \frac{(k - 1)(7k - 6)}{2}$$
     (always an exact integer, and strictly $\ge \Delta_3^{\mathrm{raw}}(k) = 2k^2 - 3k + 4$ for all $k \ge 3$!).

**Comparison of General-$k$ Thresholds ($\Delta_0^{\mathrm{crude}}$ vs. $\Delta_0^{\mathrm{quad}}$ vs. Step 3 raw):**

| $k$ | Forb. $C_{2k}$ | Repaired start $2k - 1$ | Step 3 raw $2k^2 - 3k + 4$ | **New Step 6 $\Delta_0^{\mathrm{quad}}(k) = \frac{(k-1)(7k-6)}{2}$** | Audited Step 6 $\Delta_0^{\mathrm{crude}}(k) = 2k^3 - 5k + 2$ | Step 7 min $\|S_u \cap S_v\|$ at $\Delta_0^{\mathrm{quad}}$ (crude / tight) |
|---:|---|---:|---:|---:|---:|---:|
| **3** | $C_6$ | 5 | 13 | **15** *(11 via §2.5; 9 via §3.1)* | 41 | 2 / 10 |
| **4** | $C_8$ | 7 | 24 | **33** | 110 | 6 / 21 |
| **5** | $C_{10}$ | 9 | 39 | **58** | 227 | 13 / 37 |
| **6** | $C_{12}$ | 11 | 58 | **90** | 404 | 23 / 58 |
| **7** | $C_{14}$ | 13 | 81 | **129** | 653 | 36 / 84 |
| **8** | $C_{16}$ | 15 | 108 | **175** | 986 | 52 / 115 |

Hence every connected component of $\overline{G[U]}$ has size at most $k - 1$.

#### Step 7: Ore's Hamiltonian-Connectedness Theorem (1963) Closes $C_{2k}$
Since every component of $\overline{G[U]}$ has size $\le k - 1$, every $x \in U$ has $\bar{d}_x \le k - 2$ and hence $d_x = (2k - 2) - \bar{d}_x \ge k$. Thus for all distinct $x, y \in U$,
$$d_x + d_y \ge 2k = |U| + 1.$$
By **Ore's theorem (1963)** (10-line self-contained $(n+1)$-closure proof verified in [D2_AUDIT.md §2.1 Step 7](file:///workspace/research/STRC6/D2_AUDIT.md#L271) and [D2B_AUDIT.md §1.7](file:///workspace/research/STRC6/D2B_AUDIT.md#L202-L212): adding a non-edge $xy$ with $\deg(x) + \deg(y) \ge n + 1$ creates no new Hamiltonian $u$-$v$ path because pigeonhole finds an index $j \in \{1, \dots, n-1\} \setminus \{i\}$ with $xw_j, yw_{j+1} \in E(F)$, reversing a subsegment to eliminate $xy$; iterating reaches $K_n$), $G[U]$ is **Hamiltonian-connected**.

Since $m_G \ge 1$ (Step 4), pick any non-edge $uv \notin E(G[U])$. Then $G[U]$ contains a Hamiltonian $u$-$v$ path $P$ of length $2k - 2$ (covering all $2k - 1$ vertices of $U$). Moreover, $|S_u \cap S_v| \ge 1$ holds explicitly:
- Even crudely ($e \le 2k^2 - 3k$, $d_u, d_v \le 2k - 3$), $|S_u \cap S_v| \ge \Delta - e - (3k - 5) \ge \Delta - 2k^2 + 5$, which at $\Delta \ge \Delta_0^{\mathrm{quad}}(k)$ is $\ge \frac{3k^2 - 13k + 16}{2} \ge 2 \ge 1$ for all $k \ge 3$ (and at $\Delta_0^{\mathrm{crude}}(k)$ is $\ge 10$ — in fact $\ge 28$ at $k = 3$!).
- Tightly: since every component of $\overline{G[U]}$ has size $\le k - 1$ and $\sum |C_i| = 2k - 1$, convexity gives $m_G \le 2\binom{k-1}{2} = (k-1)(k-2)$, so $e \le (k-1)(k-2) - 1$ and $|S_u \cap S_v| \ge \Delta - k^2 + 4 \ge 1$ already for $\Delta \ge k^2 - 3$ (and at $k = 3$, $m_G \le 2, e \le 1 \implies |S_u \cap S_v| \ge \Delta - 5 \ge 1$ for all $\Delta \ge 6$, or $\Delta \ge 5$ on a zero-slack non-edge).

Picking any $w \in S_u \cap S_v \subseteq I$ (disjoint from $U = V(P)$) closes the simple cycle $P + v - w - u$ of length $(2k - 2) + 2 = 2k$ in $G$, contradiction! $\blacksquare$

---

### 2.5 Exact $k = 3$ Numerics and the Audited Refinement from $\Delta_0(3) = 13$ to $\Delta_0(3) = 11$ (`D2B_AUDIT` §1.8–1.9)

For $k = 3$ ($C_6$-free, $|U| \le 5$, target $5\Delta - 10$), the unmodified proof above with exact 5-vertex check yields $\Delta_0(3) = 13$, and three short refinements from [D2B_AUDIT.md §1.8–1.9](file:///workspace/research/STRC6/D2B_AUDIT.md#L224-L300) lower it completely by hand to **$\Delta_0(3) = 11$**:

1. **Exact $|U| = 5$ analysis ($\Delta \ge 12$ pure Step 6–7; $\Delta \ge 11$ with $K_4 \sqcup \{4\}$ fix):**
   For any $P_3$ $a - c - b$ in $\overline{G[U]}$ (center $c$, leaves $a, b$) and $f(x) := d_x + e_x$, Step 5 + safe bound $|S_c| \le \Delta - d_c$ gives
   $$|S_a \cap S_b \cap S_c| \ge |S_c \cap S_a| + |S_c \cap S_b| - |S_c| \ge \Delta - \max(f(c), f(a)) - \max(f(c), f(b)) + d_c - 2,$$
   forcing $K_{3, 3} \supseteq C_6$ whenever $\Delta \ge R(c; a, b) := 5 + \max(f(c), f(a)) + \max(f(c), f(b)) - d_c$. Classifying all 34 graphs on 5 vertices by $\Delta(\overline{G[U]}) \in \{1, 2, 3, 4\}$ ([D2B_AUDIT.md §1.8](file:///workspace/research/STRC6/D2B_AUDIT.md#L230-L264), computationally cross-checked across all `(G[U], H[U], s)` tuples in [out_audit_d3_and_general_k.txt](file:///workspace/research/STRC6/d2b_runs/out_audit_d3_and_general_k.txt#L13-L41)):
   - $\Delta(\overline{G[U]}) = 1$ ($K_5 - e$, $K_5 - 2K_2$): Step 7 (no full Ore needed; explicit 4-edge Hamiltonian paths) kills all $\Delta \ge 6$ (even $\Delta \ge 5$ on a zero-slack non-edge).
   - $\Delta(\overline{G[U]}) = 2$ (8 graphs): $\min R \le 11$ (killed for all $\Delta \ge 11$).
   - $\Delta(\overline{G[U]}) = 3$: $\min R \le 11$ (killed for all $\Delta \ge 11$).
   - $\Delta(\overline{G[U]}) = 4$, $r = |E(\overline{G[U]} - 4)| \ge 1$: $\min R \le 11$ (killed for all $\Delta \ge 11$).
   - $\Delta(\overline{G[U]}) = 4$, $r = 0$ ($G[U] = K_4 \sqcup \{4\}$, $m_G = 4, e \le 3$): pure $K_{3,3}$ gives $R \le 12$ with **unique** $\Delta = 11$ survivor $e = (0, 1, 1, 1, 0)$ up to $K_4$-symmetry (`4` labeled tuples). **3-line refinement (`D2B_AUDIT` §1.9(1)):** pick $a, b \in K_4$ with smallest $e_a = 0, e_b \le 1$, so $|S_4 \cap S_a| \ge \Delta - 4 \ge 2$ and $|S_4 \cap S_b| \ge \Delta - 5 \ge 1$ for all **$\Delta \ge 6$**; picking $y \in S_4 \cap S_b$, $x \in (S_4 \cap S_a) \setminus \{y\}$, and $w \in K_4 \setminus \{a, b\}$ yields $C_6 = 4 - x - a - w - b - y - 4$.
   $\implies$ **All $|U| = 5$ cases are refuted for all $\Delta \ge 11$.**

2. **Refining $|U| \le 3$ from $\Delta \ge 13$ to $\Delta \ge 10$ (`D2B_AUDIT` §1.9(2) — 3-line KST $K_{3,3}$-freeness):**
   In any $K_{3,3}$-free graph $F$ on $n$ vertices with $m$ edges, $\sum_{v \in V(F)} \binom{\deg_F(v)}{3} \le 2\binom{n}{3}$. Balancing degrees gives exact upper bounds $h(t)$ for $n = 2t + 1$:

   | $\|U\|$ | $t = 5 - \|U\|$ | $n = 2t + 1$ | $2\binom{n}{3}$ | KST bound $h(t)$ | Inequality $\|U\|\Delta + h(t) \le 5\Delta - 10$ | Refined $\Delta$ threshold |
   |---:|---:|---:|---:|---:|---|---:|
   | 3 | 2 | 5 | 20 | 10 | $3\Delta + 10 \le 5\Delta - 10$ | **10** |
   | 2 | 3 | 7 | 70 | 17 | $2\Delta + 17 \le 5\Delta - 10$ | **9** |
   | 1 | 4 | 9 | 168 | 26 | $\Delta + 26 \le 5\Delta - 10$ | **9** |
   | 0 | 5 | 11 | 330 | 36 | $36 \le 5\Delta - 10$ | **10** |

   *(Superadditivity of $h = (0, 3, 10, 17, 26, 36)$ holds across all integer partitions of $d \le 5$: e.g. $h(1)+h(1)=6 \le 10$, $h(2)+h(1)=13 \le 17$, $h(2)+h(2)=20 \le 26$, $h(3)+h(2)=27 \le 36$.)*

3. **Refining $|U| = 4$ from $\Delta \ge 13$ to $\Delta \ge 11$ (`D2B_AUDIT` §1.9(3)):**
   When $|U| = 4$, $d = 1$, so $H - U$ has at most one nontrivial component $C_0$ ($|V(C_0)| \in \{2, 3\}$, $|E(C_0)| \le 3$) and $I_0 := V(H) \setminus (U \cup V(C_0))$ is independent in $H$. (If $H - U$ has no nontrivial component, $C_0 = \emptyset$ immediately gives $|E(H)| \le 4\Delta \le 5\Delta - 10$ for $\Delta \ge 10$.) Including non-$H$ edges $r_x^{C_0} := |(N_G(x) \setminus N_H(x)) \cap V(C_0)|$ explicitly (see Lean Lemma **L32b `k3_u4_accounting`**), set $c_x := |N_G(x) \cap V(C_0)| = c_x^H + r_x^{C_0} \le 3$, $e_x := d_x^{\mathrm{slack}} + r_x^{C_0} + r_x^{I_0} + r_x^{\mathrm{out}}$, and $S_x^0 := N_G(x) \cap I_0$. Exact accounting gives:
   $$|E(H)| = 4\Delta - |E(G[U])| - m_{\mathrm{ex}} - e + |E(C_0)| \ge 5\Delta - 9 \iff |E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) \le 12 - \Delta,$$
   and unconditionally (even when $r_x^{C_0} > 0$),
   $$|N_H(x) \cap I_0| = \Delta - d_x - c_x - (e_x - r_x^{C_0}) \ge \Delta - d_x - c_x - e_x, \qquad |S_x^0| \le \Delta - d_x - c_x.$$
   For $\Delta \ge 11$, the budget is $\le 1$, so $|E(G[U])| + e \le 1$, and Step 5 applies verbatim on $I_0$:
   - *Subcase A ($|E(G[U])| = 0, e \le 1$):* Pick 3 vertices $u_1, u_2, u_3 \in U$ with $e_{u_i} = 0$ and $c_{u_1} \le c_{u_2} \le c_{u_3} \le 3$. Centering at $u_3$ gives $|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge \Delta - c_{u_3} - 2 \ge \Delta - 5 \ge 3$ for $\Delta \ge 8 \implies K_{3,3} \supseteq C_6$.
   - *Subcase B ($|E(G[U])| = 1, e = 0$):* Pick $u_1, u_2$ of degree $0$ and $u_3$ of degree $1$ in $G[U]$ (independent triple, $e_{u_i} = 0$). Centering at $u_3$ gives $|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge \min(\Delta - c_{u_3} - 3,\; \Delta - 7 + c_{u_3}) \ge \Delta - 7 \ge 3$ for $\Delta \ge 10 \implies K_{3,3} \supseteq C_6$.

**Combined Audited Baseline for $k = 3$:** $\max(11, 11, 10, 9, 9, 10) = \mathbf{\Delta_0(3) = 11}$.

---

### 2.6 Folded Corollary (Target Corollary 1B′): Extremal Uniqueness & Linear-Gap Stability for $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1$ (`unverified candidate`)

*(Folded from v1 Bolder Target Rank #2 per Critique Finding F11: both parts follow in ~10 lines directly from Steps 3–7!)*

Let $k \ge 3$, $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1 = \frac{7k^2 - 13k + 8}{2}$, and let $S \subseteq E(G)$ be a strong clique in a $C_{2k}$-free graph $G$ with $\Delta(G) \le \Delta$ and $H := G[S]$. Define the deficit $\delta := (2k - 1)(\Delta - k + 1) - |E(H)|$, and suppose
$$\delta \le \Delta - \Delta_0^{\mathrm{quad}}(k) - 1 \iff |E(H)| \ge (2k - 2)\Delta + \frac{3k^2 - 7k + 6}{2}.$$
1. **Step 3 kills $|U| \le 2k - 2$:** Writing $d := 2k - 1 - |U| \in [1, 2k - 1]$, $|E(H)| \le (2k - 1 - d)\Delta + d(2d + 1)$.
   - At $d = 1$: $(2k - 2)\Delta + 3 < (2k - 2)\Delta + \frac{3k^2 - 7k + 6}{2}$ unconditionally (since $\frac{3k^2 - 7k + 6}{2} \ge 6 > 3$ for all $k \ge 3$).
   - At $2 \le d \le 2k - 1$: setting $t := d - 1 \in [1, 2k - 2]$ and $C_k := \frac{3k^2 - 7k + 6}{2} \ge 6$, $|E(H)|$ contradicts the lower bound whenever $\Delta > 2t + 5 - \frac{C_k - 3}{t}$, which is strictly increasing in $t$ and peaks at $d = 2k - 1$ with value $\frac{13k^2 - 5k - 4}{4(k - 1)} < \frac{7k^2 - 13k + 8}{2} = \Delta_0^{\mathrm{quad}}(k) + 1$ for all $k \ge 3$.
   Hence $|U| = 2k - 1$ and $I := V(H) \setminus U$ is independent in $H$.
2. **Steps 4–7 force $m_G = 0$ ($G[U] = K_{2k - 1}$):** By Step 4's exact identity, $m_G - m_{\mathrm{ex}} - e = -\delta$, so $e \le m_G + \delta$. Suppose for contradiction that $m_G \ge 1$.
   - *Step 6B:* Replacing $e \le m_G - 1$ by $e \le m_G + \delta$ shifts the tree-telescoping lower bound by $-(\delta + 1)$, yielding
     $$\left|\bigcap_{v \in V(T)} S_v\right| \ge \Delta - \bigl(\Delta_0^{\mathrm{quad}}(k) - k\bigr) - (\delta + 1) = k + \bigl(\Delta - \Delta_0^{\mathrm{quad}}(k) - 1 - \delta\bigr) \ge k$$
     for any $k$-vertex tree $T \subseteq \overline{G[U]}$, still forming $K_{k, k} \supseteq C_{2k}$, contradiction!
   - *Step 7:* Every component of $\overline{G[U]}$ has size $\le k - 1$, so $m_G \le (k - 1)(k - 2)$ and $e \le (k - 1)(k - 2) + \delta$. For any non-edge $uv \notin E(G[U])$,
     $$|S_u \cap S_v| \ge \Delta - (3k - 5) - e \ge \Delta - \delta - (k^2 - 3) \ge \Delta_0^{\mathrm{quad}}(k) + 1 - (k^2 - 3) = \frac{5k^2 - 13k + 14}{2} \ge 10 \ge 1,$$
     closing $C_{2k}$ with Ore's Hamiltonian $u$-$v$ path in $G[U]$, contradiction!
3. **Structure of $H$ and exact uniqueness:** Thus $m_G = 0$, i.e., $G[U] = K_{2k - 1}$. No vertex $w \in I$ can have two distinct neighbors $u, v \in U$ in $G$ (else $w$ + a Hamiltonian $u$-$v$ path in $K_{2k - 1}$ forms $C_{2k}$), so every vertex of $I$ has degree $\le 1$ in $H$. Moreover, every $u \in U$ already has $2k - 2$ neighbors inside $G[U] = K_{2k - 1}$, so $|N_H(u) \cap I| \le |N_G(u) \cap I| \le \Delta - (2k - 2)$. Hence $H \subseteq H_{k, \Delta}$ (up to isolated vertices), proving the **sharp linear-gap stability** bound ($H \not\subseteq H_{k, \Delta} \implies |E(H)| \le (2k - 2)\Delta + \frac{3k^2 - 7k + 4}{2}$). At equality ($\delta = 0$), $m_G = 0 \implies m_{\mathrm{ex}} = e = 0$, forcing $H[U] = K_{2k - 1}$ and exactly $\Delta - (2k - 2)$ disjoint pendant leaves in $H$ on each $u \in U$, so **$H \cong H_{k, \Delta}$ uniquely**. $\blacksquare$

---

## 3. Pushing the Target Further: Closing $6 \le \Delta \le 10$ ($k = 3$) and $2k - 1 \le \Delta < \Delta_0(k)$ (General $k$)

*(Everything in this section beyond `D2_AUDIT` / `D2B_AUDIT` remains labeled **`unverified candidate`**: although Lemmas R1–R4 and the §3.1 refinements below were independently checked on paper and via bounded Python scripts in [LARGE_DELTA_OUTLINE_CRITIQUE.md §3](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md), none is Lean-verified yet.)*

### 3.1 Pushing $k = 3$ ($C_6$-Free) Below $\Delta_0(3) = 11$: Candidate Analytical Push to $\Delta_0(3) = 9$ and Anatomy of $6 \le \Delta \le 8$

Empirical and certified evidence for $C_6$-free graphs overwhelmingly supports $\omega'_2(G) \le 5\Delta - 10$ for **all $\Delta \ge 5$**: $\Delta = 4 \to 11$ (`RESULT_B4_v2`), $\Delta = 5 \to 15$ (`RESULT_D5_v2`), and heuristic + structured searches across $\Delta \in \{6, \dots, 14\}$ ([RESULTS.md](file:///workspace/research/STRC6/d2b_runs/RESULTS.md), [NEXT_STRC6.md §A.1](file:///workspace/research/STRC6/NEXT_STRC6.md#L53-L62)) peak at exactly $5\Delta - 10$ (hairy $K_5$).

#### A. Four Elementary Lemmas Pushing Audited $\Delta_0(3) = 11$ Down to Candidate $\Delta_0(3) = 9$ (`unverified candidate`)

Every single $|U| \in \{0, 1, 2, 3, 4, 5\}$ drops to $\Delta \le 9$ — and $|U| = 5$ is eliminated analytically for **all $\Delta \ge 6$**, while $|U| = 4$ reaches $\Delta \le 8$ (with $C_0 = K_3$ reaching $\Delta \le 7$) — via four short lemmas, cross-checked both in `/tmp/out1/` and independently in `LARGE_DELTA_OUTLINE_CRITIQUE.md §3.1`:

1. **Lemma R1 (`P3_weak`, drops pure Step 6 for $|U| = 5$ to $\Delta \ge 9$, with `M2_p3weak` to $\Delta \ge 7$, and with 3-tuple bridge closure to ALL $\Delta \ge 6$):**
   In §2.5, on a $P_3$ $a - c - b$ in $\overline{G[U]}$ ($ca, cb \notin E(G)$; $ab$ arbitrary), we required $|S_a \cap S_b \cap S_c| \ge 3$ to embed $K_{3, 3}$. In fact, **$K_{3, 3}$ is overkill**: to build a $C_6$, we only need
   $$|S_a \cap S_b \cap S_c| \ge \mathbf{1}, \qquad \min(|S_c \cap S_a|,\; |S_c \cap S_b|) \ge \mathbf{2}, \qquad \max(|S_c \cap S_a|,\; |S_c \cap S_b|) \ge \mathbf{3}.$$
   *3-line proof:* Pick $x_1 \in S_a \cap S_b \cap S_c$; assuming WLOG $|S_c \cap S_a| \le |S_c \cap S_b|$, pick $x_2 \in (S_c \cap S_a) \setminus \{x_1\}$ and $x_3 \in (S_c \cap S_b) \setminus \{x_1, x_2\}$. Then $a, b, c \in U$ and $x_1, x_2, x_3 \in I$ are 6 distinct vertices forming **$C_6 = a - x_1 - b - x_3 - c - x_2 - a$** (chords such as $ab$ are allowed). $\square$
   - *Impact on $|U| = 5$ (independently confirmed across all 34 canonical graphs and all feasible $e$-vectors under the safe bound $|S_c| \le \Delta - d_c$):*
     - **Pure `M1_p3weak`** (`P3_weak` + Ore/Ham-path): **0 survivors at $\Delta \ge 10$**, and at $\Delta = 9$ ONLY the 4 symmetric tuples of $K_4 \sqcup \{4\}$ with $e = (0, 1, 1, 1, 0)$ survive — already killed for **$\Delta \ge 6$** by $P_3$-in-$K_4$! Thus $|U| = 5$ is refuted for **all $\Delta \ge 9$** without adding any other pattern.
     - **Full `M2_p3weak`** (adding $P_3 + u$ in $G[U]$, $2K_2$ in $G[U]$, and greedy $C_6$ on a triangle in $\overline{G[U]}$ with sorted pairwise bounds $\ge (1, 2, 3)$): **0 survivors for ALL $\Delta \ge 7$**, and at **$\Delta = 6$ ONLY 3 tuples remain** across all 34 graphs (`g5`: $K_3 \sqcup 2K_1$ with $e=(2,2,2,0,0)$; `g9`: $P_3 \sqcup K_2$ with $e=(0,3,3,0,0)$; `g13`: $(K_4 - e) \sqcup K_1$ with $e=(0,0,0,0,4)$).
     - **Analytical closure of all 3 surviving $\Delta = 6$ tuples (`LARGE_DELTA_OUTLINE_CRITIQUE.md §3.1`, valid for arbitrary $r_x^I \ge 0$):**
       - *`g13` (`(K_4 - e) \sqcup K_1`, non-edge `23`, isolated `4`, $e = (0,0,0,0,4)$):* $S_i = N_i$ for $i \in \{0..3\}$; $P_3 + 4$ on `2-0-3`, `0-2-1`, `0-1-2` forces $S_4 \cap S_i = \{w\}$ for all $i \in \{0..3\}$. Picking $x \in N_4 \setminus \{w\}$ ($|N_4| = 2 \implies x \notin S_2 \cup S_3$) and distinct $y_1, y_2 \in (N_2 \cap N_3) \setminus \{w\}$ ($|N_2 \cap N_3| \ge 3$, $y_t \notin S_4$), strong-cliquehood between $4x, 2y_t \in E(H)$ forces $xy_1, xy_2 \in E(G)$, giving $C_6 = 2 - y_1 - x - y_2 - 3 - 0 - 2$.
       - *`g5` (`K_3 \sqcup 2K_1`, triangle $\{0,1,2\}$, isolated $\{3,4\}$, $e = (2,2,2,0,0)$):* $S_3 = N_3, S_4 = N_4$, $|N_3 \cap N_4| \ge 5$; $P_3 + u$ forces $S_3 \cap S_i = \{w_3\}$ and $S_4 \cap S_i = \{w_4\}$ for $i \in \{0,1,2\}$. If $w_3 \neq w_4$, pick $z \in (N_3 \cap N_4) \setminus \{w_3, w_4\}$ for $C_6 = 0 - w_3 - 3 - z - 4 - w_4 - 0$. Else $w_3 = w_4 =: w$; pick $x \in N_0 \setminus \{w\}$ ($|N_0| = 2$) and distinct $y_1, y_2 \in (N_3 \cap N_4) \setminus \{w\}$; strong-cliquehood between $0x, 3y_t \in E(H)$ forces $xy_1, xy_2 \in E(G)$, giving $C_6 = 3 - y_1 - x - y_2 - 4 - w - 3$.
       - *`g9` (`P_3 \sqcup K_2`, $P_3$ `3-0-4`, $K_2$ `1-2`, $e = (0,3,3,0,0)$):* $S_i = N_i$ for $i \in \{0,3,4\}$, $|N_3 \cap N_4| \ge 4$; $P_3 + i$ forces $S_1 \cap S_3 = S_1 \cap S_4 = \{w_1\}$ and $S_2 \cap S_3 = S_2 \cap S_4 = \{w_2\}$. Then `2K_2` on `(3-0, 2-1)` forces $S_0 \cap S_1 = S_2 \cap S_3 = \{w_2\}$, whence $w_2 \in S_1 \cap S_3 = \{w_1\}$ and $w_1 = w_2 =: w$; picking $x \in N_1 \setminus \{w\}$ ($|N_1| = 2$) and distinct $y_1, y_2 \in (N_3 \cap N_4) \setminus \{w\}$ forces $xy_1, xy_2 \in E(G)$ and $C_6 = 3 - y_1 - x - y_2 - 4 - w - 3$.
       Thus **$|U| = 5$ at $k = 3$ is 100% eliminated analytically for ALL $\Delta \ge 6$** (`unverified candidate`)!

2. **Lemma R2 ($K_3$-Killer for $|U| = 4, C_0 = K_3$ [sharpened to $\Delta \ge 7$], + exact $|E(C_0)| \le 2$ check $\implies$ ALL $|U| = 4$ killed for $\Delta \ge 8$):**
   Suppose $|U| = 4$ and $C_0 = \{p, q, r\}$ is a $K_3$ in $H - U$, with $I_0 := V(H) \setminus (U \cup C_0)$ independent in $H$. Set $U_{\ge 2} := \{u \in U : |N_H(u) \cap I_0| \ge 2\}$.
   - *Claim A ($c_u \ge 1$ on $U_{\ge 2}$):* If $u \in U_{\ge 2}$ had $N_G(u) \cap C_0 = \emptyset$, then strong-cliquehood between $uw \in E(H)$ ($w \in N_H(u) \cap I_0$) and all 3 edges of $C_0$ forces $|N_G(w) \cap C_0| \ge 2$; taking distinct $w_1, w_2 \in N_H(u) \cap I_0$, distinct $p' \in N_G(w_1) \cap C_0, q' \in N_G(w_2) \cap C_0$, and 3rd vertex $r' \in C_0$ gives $C_6 = u - w_1 - p' - r' - q' - w_2 - u$.
   - *Claim B ($c_u = 1$ rigidity):* If $u \in U_{\ge 2}$ has $N_G(u) \cap C_0 = \{p\}$, then every $w \in N_H(u) \cap I_0$ sees $q$ or $r$ (strong adjacency to $qr \in E(H)$). If some $w_1 \in N_H(u) \cap I_0$ sees *both* $q$ and $r$, picking any other $w_2 \in (N_H(u) \cap I_0) \setminus \{w_1\}$ (which sees some $t \in \{q, r\}$) and $t' \in \{q, r\} \setminus \{t\}$ gives $C_6 = u - w_1 - t' - p - t - w_2 - u$; similarly, if distinct $w_1, w_2 \in N_H(u) \cap I_0$ see $q$ and $r$ respectively, $u - w_1 - q - p - r - w_2 - u$ is a $C_6$. Hence there is a unique $q_u \in \{q, r\}$ with $N_G(w) \cap \{q, r\} = \{q_u\}$ for all $w \in N_H(u) \cap I_0$.
   - *Claim C ($U_{\ge 2}$ is a clique in $G[U]$):* If $u, v \in U_{\ge 2}$ had $uv \notin E(G)$, Step 5 on $I_0$ gives $\min(|A|, |B|) \le 1$, hence $S_u^0 \cap S_v^0 \neq \emptyset$. If $|(N_G(u) \cup N_G(v)) \cap C_0| \ge 2$, distinct $p' \in N_G(u) \cap C_0, q' \in N_G(v) \cap C_0$, 3rd vertex $r' \in C_0$, and $w \in S_u^0 \cap S_v^0$ form $C_6 = u - p' - r' - q' - v - w - u$. Otherwise $N_G(u) \cap C_0 = N_G(v) \cap C_0 = \{p\}$: WLOG $|A| \le 1$ gives $x \in (N_H(u) \cap I_0) \cap S_v^0$ and $y \in (N_H(v) \cap I_0) \setminus \{x\}$, uniformly forming $C_6 = u - x - v - y - q_v - p - u$ (whether $q_u = q_v$ or $q_u \neq q_v$).
   - *Claim D ($|U_{\ge 2}| \le 2$ and $|(N_G(u_1) \cup N_G(u_2)) \cap C_0| \ge 2$ for distinct $u_1, u_2 \in U_{\ge 2}$):* First, no two distinct $u_1, u_2 \in U_{\ge 2}$ (adjacent in $G$ by Claim C) can satisfy $N_G(u_1) \cap C_0 = N_G(u_2) \cap C_0 = \{p\}$: picking distinct $x \in N_H(u_1) \cap I_0$ and $y \in (N_H(u_2) \cap I_0) \setminus \{x\}$ yields either $C_6 = u_1 - p - u_2 - y - q_{u_1} - x - u_1$ (if $q_{u_1} = q_{u_2}$) or $C_6 = u_1 - x - q_{u_1} - q_{u_2} - y - u_2 - u_1$ (if $q_{u_1} \neq q_{u_2}$). Hence every pair $u_1, u_2 \in U_{\ge 2}$ has $|(N_G(u_1) \cup N_G(u_2)) \cap C_0| \ge 2$, yielding distinct $p' \in N_G(u_1) \cap C_0, q' \in N_G(u_2) \cap C_0$ and 3rd vertex $r' \in C_0$. If a third vertex $u_3 \in U_{\ge 2}$ existed (forming a triangle with $u_1, u_2$ by Claim C), $u_1 - p' - r' - q' - u_2 - u_3 - u_1$ is a $C_6$, so $|U_{\ge 2}| \le 2$. Moreover, when $|U_{\ge 2}| = 2$, no $w \in U \setminus U_{\ge 2}$ can see all 3 vertices of $C_0$ (else $C_6 = u_1 - u_2 - q' - w - r' - p' - u_1$), forcing $|N_H(w) \cap C_0| \le |N_G(w) \cap C_0| \le 2$!
   - *Edge count:* Partitioning $E(H)$ by edges touching $U_{\ge 2}$ ($\le |U_{\ge 2}|\Delta$) vs. edges in $(U \setminus U_{\ge 2}) \cup C_0$ plus $\le 1$ edge to $I_0$ per $u \in U \setminus U_{\ge 2}$ (and using $|N_H(w) \cap C_0| \le 2$ for the two $w \in U \setminus U_{\ge 2}$ when $|U_{\ge 2}| = 2$, tightening the raw $2\Delta + 12$ to $2\Delta + 10$!) gives:
     $$|E(H)| \le \max\!\Bigl(\underbrace{2\Delta + 1 + 4 + 2 + 3}_{|U_{\ge 2}|=2:\; 2\Delta + 10},\;\; \underbrace{\Delta + 3 + 9 + 3 + 3}_{|U_{\ge 2}|=1:\; \Delta + 18},\;\; \underbrace{6 + 12 + 4 + 3}_{|U_{\ge 2}|=0:\; 25}\Bigr) \le 5\Delta - 10 \qquad (\forall\, \Delta \ge \mathbf{7})!$$
   - *Remaining case $|E(C_0)| \le 2$:* Using the $r_x^{C_0}$-safe accounting of §2.5 / L32b, the budget becomes $|E(G[U])| + m_{\mathrm{ex}} + e + (2 - |E(C_0)|) \le 11 - \Delta$ (`0` at $\Delta = 11$, `1` at $\Delta = 10$ — already closed by `D2B_AUDIT` §1.9(3)! — `2` at $\Delta = 9$, `3` at $\Delta = 8$). Exhaustive check over all 11 canonical 4-vertex graphs $G[U]$, all $c$-vectors, and all feasible $e$-vectors (independently verified in `LARGE_DELTA_OUTLINE_CRITIQUE.md §3.1`) confirms **0 survivors for ALL $\Delta \ge 8$** (`1,518` canonical survivors at $\Delta = 7$) under `P3_weak` + `comp_tri` + `P3+u` + `2K2`!

3. **Lemma R3 (Hamiltonian-Connected 5-Vertex Component Lemma for $|U| = 3 \implies \Delta \ge 9$):**
   Suppose $H$ contains a 5-vertex subgraph $C_0 \in \{K_5,\; K_5 - e,\; K_5 - 2K_2\}$. Every such $C_0$ satisfies two elementary properties: (i) $C_0$ is **Hamiltonian-connected** (every pair of distinct vertices is joined by a $P_5$ in $C_0$), and (ii) **every 3-vertex subset of $C_0$ contains at least one edge of $C_0$** ($\alpha(C_0) \le 2$).
   - *5-line consequence:* No vertex $v \notin V(C_0)$ can have $\ge 2$ neighbors in $C_0$ (else $v$ closes a $C_6$ with the Hamiltonian path between those two neighbors). Therefore, for any edge $uw \in E(H)$ with $u, w \notin V(C_0)$, $|(N_G(u) \cup N_G(w)) \cap C_0| \le 1 + 1 = 2$, leaving $\ge 3$ vertices in $C_0 \setminus (N_G(u) \cup N_G(w))$ which span an edge $ab \in E(C_0) \subseteq E(H)$ at $L(G)$-distance $\ge 3$ from $uw$, contradicting strong-cliquehood!
   - Thus **$V(C_0)$ is a vertex cover of $H$ of size 5** with $G[V(C_0)] \in \{K_5, K_5 - e, K_5 - 2K_2\}$ and $S_u \cap S_v = \emptyset$ for every non-edge $uv$ of $G[V(C_0)]$. Applying Step 4 + Step 5 directly (since $m_G \le 2 \implies e \le 1$, so for $K_5 - e$ and $K_5 - 2K_2$ at least one non-edge has $e_u = e_v = 0$ and $|S_u \cap S_v| \ge \Delta - 4 \ge 1$ for $\Delta \ge 5$, contradicting $S_u \cap S_v = \emptyset$) immediately gives $|E(H)| \le 5\Delta - 10$ for **all $\Delta \ge 5$**!
   - Consequently, in $|U| = 3$ ($d = 2$), checking all partitions of $d = 2$ leaves $|E(H - U)| \le 8$ (only $K_5 - P_3$ and the four 7-edge 5-vertex graphs can survive with $7$–$8$ edges), giving $3\Delta + 8 \le 5\Delta - 10 \iff \mathbf{\Delta \ge 9}$!

4. **Lemma R4 (Elementary $n \le 11$ $C_6$-Free Bound + Multi-Component Superadditivity for $|U| = 0 \implies \Delta \ge 9$):**
   Let $F$ be any $C_6$-free graph on $n \le 11$ vertices (WLOG $n = 11$ by adding isolated vertices) with maximum degree $d = \Delta(F)$, witnessed by $v \in V(F)$; set $N := N_F(v)$ ($|N| = d$) and $R := V(F) \setminus (\{v\} \cup N)$ ($|R| = 10 - d$).
   - If $d \le 6$: $|E(F)| \le \lfloor 11 \cdot 6 / 2 \rfloor = 33$.
   - If $d \ge 7$:
     (a) $F[N]$ contains no $P_5$ (path on 5 vertices, 4 edges — else $v$ closes a $C_6$), whence $|E(F[N])| \le \lfloor 3d/2 \rfloor$. *(Self-contained 5-line Lean proof without general Erdős–Gallai: any connected $P_5$-free component on $m \ge 5$ vertices is $C_{\ge 4}$-free and cannot contain two triangles — vertex-disjoint or sharing a vertex/edge, since the butterfly contains $P_5$ — hence is a tree or unicyclic with $\le m < \frac{3}{2}m$ edges, while $m \le 4$ satisfies $\binom{m}{2} \le \frac{3}{2}m$.)*
     (b) For every pair $\{r_1, r_2\} \subseteq R$, $\{v, r_1, r_2\}$ has $\le 2$ common neighbors in $N$ ($K_{3,3}$-freeness), so $\sum_{w \in N} \binom{\deg_R(w)}{2} \le 2\binom{|R|}{2}$. Checking $d = 7, 8, 9, 10$ (independently verified in `LARGE_DELTA_OUTLINE_CRITIQUE.md §3.1`):
     - $d = 7$ ($|R| = 3$): $7 + 10 + 13 + 3 = \mathbf{33}$;
     - $d = 8$ ($|R| = 2$): $8 + 12 + 10 + 1 = \mathbf{31}$;
     - $d = 9$ ($|R| = 1$): $9 + 13 + 9 + 0 = \mathbf{31}$;
     - $d = 10$ ($|R| = 0$): $10 + 15 + 0 + 0 = \mathbf{25}$.
   - **Multi-component superadditivity check for $|U| = 0$ (Finding F3):** When $|U| = 0$, Tutte–Berge gives $\sum_{C \in \mathrm{comp}(H)} t_C \le 5$, which does *not* force $|V(H)| \le 11$ (e.g., $K_5 \sqcup K_7$ has $t_1 + t_2 = 5$ and $|V(H)| = 12$). Combining $|E(C)| \le 33$ for any single component with $t_C = 5$ ($|V(C)| \le 11$) with KST's $h(0..4) = (0, 3, 10, 17, 26)$ for $t_C \le 4$, the refined sequence $h' = (0, 3, 10, 17, 26, 33)$ remains superadditive over **all** partitions of $5$ (maximum nontrivial splits: $h(4) + h(1) = 29 \le 33$ and $h(3) + h(2) = 27 \le 33$, with $\sum t_C \le 4$ bounded by $h(4) = 26 \le 33$).
   - Thus $|E(H)| \le 33 \le 35 = 5(9) - 10$ for every $|U| = 0$ graph at **$\Delta \ge 9$**! Together with KST on $|U| = 1, 2$ ($\Delta \ge 9$), this yields **Candidate $\Delta_0(3) = 9$** (shrinking the finite $C_6$-free gap to ONLY **$\Delta \in \{6, 7, 8\}$**!).

#### B. Exactly What Fails in the Remaining $k = 3$ Gap ($\Delta \in \{6, 7, 8\}$ vs. Baseline $\{6..10\}$) and How to Close It

| $\Delta$ | $5\Delta - 10$ | Status by $\|U\|$ under Candidate R1–R4 + F12 Refinements | Exact Failure Point | Concrete New Idea to Close It |
|---:|---:|---|---|---|
| **9, 10** | 35, 40 | **CLOSED** under R1–R4 *(open under baseline $\Delta_0=11$)* | Baseline fails at $\|U\|=4$ ($\Delta=10$), $\|U\|=0,3,5$ ($\Delta=9$). | **Purely analytical:** verify and formalize Lemmas R1–R4 (no SAT needed!). |
| **8** | 30 | $\|U\| = 5$: **DONE**; $\|U\| = 4$: **DONE**; $\|U\| \in \{0, 1, 2, 3\}$: open | $\|U\| = 3$ needs $\|E(H - U)\| \le 6$ (5 graphs on 5 verts with $7$–$8$ edges remain: $K_5 - P_3$ and the four $7$-edge graphs); $\|U\| = 0,1,2$ need $\mathrm{ex}(n, C_6) \le 30, 22, 14$ for $n = 11, 9, 7$ (KST gives $36, 26, 17$). | **Purely analytical:** (i) exact small-$n$ Turán bounds $\mathrm{ex}(7, C_6) = 13 \le 14$, $\mathrm{ex}(9, C_6) \le 20 \le 22$, $\mathrm{ex}(11, C_6) \le 27 \le 30$ (plus multi-component superadditivity); (ii) extend Lemma R3 to $K_5 - P_3$ and the four 7-edge 5-vertex graphs (using strong-cliquehood to $C_0$, analog of R2). **$\Delta_0(3) = 8$ is realistically SAT-free!** |
| **7** | 25 | $\|U\| = 5$: **DONE** (`M2_p3weak`); $\|U\| = 4, C_0 = K_3$: **DONE** (`2Δ+10`); $\|U\| = 4, \|E(C_0)\| \le 2$ & $\|U\| \le 3$: open | (i) $\|U\| = 4, \|E(C_0)\| \le 2$ has `1,518` canonical (`9,460` labeled) surviving `(G[U], e, c)` tuples because $c_u \le 3$ is unconstrained for $C_0 = P_3$; (ii) $\|U\| = 3$ needs $\|E(H-U)\| \le 4$ (must analyze $K_4, K_4-e, C_4, K_3$ in $H-U$); (iii) $\|U\| = 2$ needs $\|E(H-U)\| \le 11$ (fails raw $\mathrm{ex}(7, C_6) = 13$ — strong-cliquehood needed!). | **Structural + targeted SAT:** (i) prove a **$P_3$-killer** bounding $c_u$ when $C_0 = P_3$; (ii) for $\|U\| \le 4$ (non-$K_3$) and $\|U\| \le 3$ at $\Delta = 7$, use **Tutte–Berge-restricted SAT** (vastly smaller than full `ReducedWitness`!). |
| **6** | 20 | $\|U\| = 5$: **DONE** analytically (`M2_p3weak` + 3-tuple bridge closure); $\|U\| \le 4$: open | (i) At $\|U\| = 4$, **$G_3^{(2)} = F_{3, 2, 6}$ achieves $19$ edges** (just $1$ below $20$!), so $\|U\| = 4$ sits razor-close to the extremal; (ii) $\|U\| \le 3$ needs $\|E(H-U)\| \le 2$ ($3\Delta + 2 = 20$), where raw Turán completely breaks down. | **Hybrid SAT + Reduction (`(e1)+(e2)` + `CubeTree` C&C) OR Tutte–Berge-guided SAT on $\|U\| \le 4$:** `RESULT_B4_v2` ($\Delta=4$) and `RESULT_D5_v2` ($\Delta=5$) already certified the base cases via `ReducedWitness + SAT + cake_lpr`. For $\Delta = 6$, [NEXT_STRC6.md §B](file:///workspace/research/STRC6/NEXT_STRC6.md#L114-L149) shows `(e1)+(e2)` cuts `r0 = 10..12` by 88% (`69 → 8` cells), leaving mid-`r0 = 8, 9` as the sole SAT challenge; with $\|U\| = 5$ already eliminated analytically, running Tutte–Berge-restricted SAT directly on $\|U\| \le 4$ is a strong alternative to test in `/tmp`. |

---

### 3.2 Pushing General $k \ge 3$ Toward the Full Repaired Conjecture ($\Delta \ge 2k - 1$)

We have already lowered the general-$k$ threshold by an entire order of magnitude, from the audited cubic baseline $\Delta_0^{\mathrm{crude}}(k) = 2k^3 - 5k + 2$ to the 6-line quadratic bound $\Delta_0^{\mathrm{quad}}(k) = \frac{7k^2 - 13k + 6}{2}$ (§2.4 — which is sharp for the single-tree telescoping inequality itself on $G[U] = K_{k-1} \sqcup kK_1$). Pushing further — first from $O(k^2)$ to **$O(k)$**, and ultimately to the **exact repaired threshold $\Delta \ge 2k - 1$** — runs into **three precise structural barriers**, each pointing to a concrete new mathematical mechanism:

1. **Barrier G1 — The Quadratic Constant in Step 3 ($|U| \le 2k - 2$):**
   - *Why Step 3 fails below $\Delta \approx 2k^2$:* Writing $|E(H)| \le |U|\Delta + |E(H - U)|$ throws away $-|E(H[U])|$. At $|U| = 2k - 2$, $(2k - 2)\Delta$ only saves $1 \cdot \Delta$ against $(2k - 1)\Delta$, which cannot absorb $-\binom{2k-1}{2} = -(2k-1)(k-1)$ until $\Delta \ge 2k^2 - 3k + 1$.
   - *What closes it down to $O(k)$:*
     - For **$|U| = 2k - 2$** ($d = 1$, $H - U$ has at most one $K_3$ or $K_2$ component $C_0$): **retain $-|E(G[U])|$** exactly as in Step 4! Then $|E(H)| > (2k-1)\Delta - \binom{2k-1}{2}$ forces $\Delta < \binom{2k-1}{2} + 3 - |E(G[U])| - m_{\mathrm{ex}} - e$. If $|E(G[U])| \ge \binom{2k-2}{2} - c k$, then $\binom{2k-1}{2} - |E(G[U])| = O(k)$ (killing the quadratic term immediately — note $G_k^{(t)} = F_{k, 2, \Delta}$ sits right here with $|E(G[U])| = \binom{2k-2}{2} - 1$!). If instead $|E(G[U])| \le \binom{2k-2}{2} - c k$, then $\overline{G[U]}$ has $\ge ck$ edges, triggering the $|U| = 2k - 1$ non-edge intersection machinery on $I_0$!
     - For **$|U| \le 2k - 3$** ($d \ge 2$): replace raw $\binom{2d+1}{2} = \Theta(d^2)$ by the **Bondy–Simonovits even-cycle Turán theorem** (1974), $\mathrm{ex}(n, C_{2k}) \le 100 k n^{1 + 1/k}$ (or Bukh–Jiang 2017, $\le 80\sqrt{k\log k}\, n^{1 + 1/k}$), on each component of $H - U$ of order $\le 2d + 1 \le 4k - 1$. In $d\Delta \ge \mathrm{ex}(2d + 1, C_{2k}) + \binom{2k - 1}{2}$, dividing by $d$ yields $\Delta \ge \frac{\mathrm{ex}(2d+1, C_{2k})}{d} + \frac{(2k-1)(k-1)}{d}$. Because $(4k)^{1/k} = O(1)$, the Turán ratio is $O(k)$ across all $d \ge 2$, and for linear $d \ge \varepsilon k$ the second term is also $O(k / \varepsilon)$, giving **$\Delta = O(k)$** throughout $d \ge \varepsilon k$. However, across the **entire sublinear regime $1 \le d \le \varepsilon k$** (all $1 \le d = o(k)$, e.g. $d = \sqrt{k} \implies \Delta = \Theta(k^{3/2})$ — **not** merely $d = O(1)$!), $\frac{(2k-1)(k-1)}{d} = \omega(k)$ remains the true bottleneck (Finding F4). Inside $1 \le d \le \varepsilon k$, retaining $-|E(G[U])|$ cancels $\binom{2k-1}{2} - \binom{2k-1-d}{2} \le 2dk$ whenever $m_G$ is small, while large $m_G$ must handle $H - U$ of order up to $2\varepsilon k + 1$ via generalized $C_0$-killers (extending Lemma R3) and $I_0$-intersections.

2. **Barrier G2 — The Three Quadratic Terms in Step 6 ($|U| = 2k - 1$):**
   - *Why Step 6 ($\Delta_0^{\mathrm{quad}}(k) = \frac{7}{2}k^2 - \frac{13}{2}k + 3$) fails below $\Theta(k^2)$:*
     (a) Summing Step 5's loss $(k - 2)$ along $k - 1$ edges of a tree $T \subseteq \overline{G[U]}$ costs $(k - 1)(k - 2) = \Theta(k^2)$;
     (b) The slack budget $e \le m_G - 1$ can reach $\binom{2k - 1}{2} - 1 \approx 2k^2$ when $G[U]$ is sparse;
     (c) On star-like $\overline{G[U]} \approx K_{1, 2k-2}$ ($G[U] \approx K_{2k-2} \sqcup \{v_0\}$), $D(T) \approx 2k^2$.
   - *Concrete structural trichotomy to reach $\Delta_0(k) = O(k)$ (`unverified candidate` strategy):*
     Instead of forcing a single $k$-fold common intersection $\bigcap_{v \in V(T)} S_v$ via a tree, split $\overline{G[U]}$ into three regimes:
     1. **High-defect / dense $\overline{G[U]}$ ($m_G \gtrsim k^2$):** Filter out the few vertices $B := \{v \in U : e_v > C_1 k\}$ (by Markov's inequality on $\sum e_v < m_G$, $|B| < m_G / (C_1 k)$, so $F := \overline{G[U]}[U \setminus B]$ retains $> \frac{1}{2} m_G$ edges when $C_1 \ge 4$). Whenever $F$ contains an **exact $k$-cycle $C_k$** $u_1 - u_2 - \dots - u_k - u_1$, we **never** need a $k$-fold intersection: we only need pairwise intersections $|S_{u_i} \cap S_{u_{i+1}}| \ge k$, which holds at **$\Delta = O(k)$**, and greedily pick distinct $x_1, \dots, x_k \in I$ to close $C_{2k} = u_1 - x_1 - u_2 - x_2 - \dots - u_k - x_k - u_1$! *(Finding F4 correction: Erdős–Gallai / Woodall only guarantee cycles of length **$\ge k$**, not exact $C_k$. Guaranteeing an exact $C_k$ requires **exact cycle-length Turán $\mathrm{ex}(n', C_k)$** — Bondy–Simonovits for even $k$, and Bondy–Bollobás pancyclicity / bipartite-vs-nonbipartite decomposition for odd $k$, where $|E(F)| > (n')^2/4$ rules out bipartite obstacles such as $\overline{K_{k-1} \sqcup K_k} = K_{k-1, k}$ and gives $C_\ell$ for $3 \le \ell \le \lfloor (n' + 3)/2 \rfloor$, still needing $n' \ge 2k - 3$ for $\ell = k$. Moreover, Regime 1 only fires when $m_G \gtrsim k^2$, handing the entire medium-density range $k \le m_G \lesssim k^2$ — including $G[U] = K_{k-1} \sqcup K_k$ — cleanly to Regime 3!)*
     2. **Star-like / sparse $\overline{G[U]}$ (e.g. $G[U] = K_{2k-2} \sqcup \{v_0\}$ or $G[U]$ having a $P_{2k-3}$ connecting two non-neighbors of $v_0$):** Generalize the $P_3$-in-$K_4$ cycle: pick $a, b$ joined by a $P_{2k-3}$ in $G[U - v_0]$ with $v_0 a, v_0 b \notin E(G)$ and $|S_{v_0} \cap S_a| \ge 2, |S_{v_0} \cap S_b| \ge 1$ $\implies C_{2k} = v_0 - x - a - \dots - b - y - v_0$. For $K_{2k-2} \sqcup \{v_0\}$, this ALREADY works for all **$\Delta \ge 3k - 3$** (linear in $k$, verified in `LARGE_DELTA_OUTLINE_CRITIQUE.md §3.2`)!
     3. **Intermediate $\overline{G[U]}$ ($k \le m_G \lesssim k^2$, or no exact $C_k$ in $F$, yet max component $\ge k$):** Here $G[U]$ is dense enough to seek a **Linear Cycle-or-Path-Cover Dichotomy** (see Section 6.4): either a Hamiltonian $u$-$v$ path in $G[U]$ for a non-edge $uv \in E(F)$ (closed by 1 vertex of $I$) or two vertex-disjoint paths covering $2k - 2$ vertices of $U$ whose bridging endpoint pairs are non-edges in $E(F)$ (generalizing `2K2`, `P3+u`, $K_{2k-2} \sqcup \{v_0\}$, and $K_{k-1} \sqcup K_k$ uniformly, closed by 2 vertices of $I$ at **$\Delta = O(k)$**)!

3. **Barrier G3 — Reaching the Exact Sharp Threshold $\Delta = 2k - 1$ (Stability Across the Phase Transition):**
   - Even after reaching $\Delta_0(k) = C k$, closing $2k - 1 \le \Delta < C k$ faces a **rich $(k - 1)$-family extremal phase transition** at $\Delta = 2k - 1$: ALL **$k - 1$ pairwise non-isomorphic families** $F_{k, 1, 2k-1}, F_{k, 2, 2k-1}, \dots, F_{k, k-1, 2k-1}$ (§1.4, Critique Finding F10) achieve the exact same value $(2k - 1)k$ (spanning $|U| = 2k - 1$ down to $|U| = k + 1$), and at $\Delta = 2k - 2$, $F_{k, k-1, 2k-2}$ beats the bound by $+(k - 2)$ (while $G_k = F_{k, 2, 2k-2}$ beats it by $+1$)!
   - Consequently, no crude asymptotic slack margin can close $\Delta = 2k - 1$: one needs a **sharp stability + local discharging / LP-flag argument** (for general $k$) or **per-$k$ structural + SAT base cases** (for small $k$, e.g., $k = 3$ at $\Delta = 6, 7$ and $k = 4$ at $\Delta = 7$).

---

## 4. Complete Numbered Table of Lemmas for Lean 4 Formalization

*Rule compliance note:* Mathlib availability for every non-trivial graph-theoretic prerequisite (including Tutte's theorem, Tutte–Berge, Ore's theorem, Erdős–Gallai, connected-component / matching / walk / line-graph APIs) is listed strictly as **"to be checked by the Lean planner"**. Lemmas already scoped in [cckp43/PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md) (`~1,890` LOC across 7 files) are explicitly tagged in the final column.

### 4.1 Part A — Corrected CCKP Lemma 4.3 Build (Step 1: $\mu(H) \le 2k - 1$)

| # | Lemma / Theorem Name | Exact Mathematical Statement | Depends On | Mathlib Availability | Est. Difficulty | In Planned Lemma 4.3 Build? |
|---:|---|---|---|---|---|---|
| **L1** | `strongAdj_iff_lineGraph_edist_le_two` | For $e_1, e_2 \in E(G)$, $\operatorname{StrongAdj}_G(e_1, e_2) \iff \operatorname{dist}_{L(G)}(e_1, e_2) \le 2$. | — | To be checked by the Lean planner | Easy (~55 LOC) | **Yes** (`Defs.lean`) |
| **L2** | `isMatchingSet_subgraph_equiv` | Bidirectional bridge between `IsMatchingSet G M` (pairwise disjoint `Finset (Sym2 V)`) and `G.Subgraph.IsMatching`. | — | To be checked by the Lean planner | Easy (~30 LOC) | **Yes** (`Defs.lean`) |
| **L3** | `mate_involution_and_strongAdj` | Total mate involution $v \mapsto v'$ on $V(M)$, subset stability (`mate_of_subset`), `V(M \ {xx'}) = V(M) \ {x, x'}`, and 4-way edge disjunction for disjoint edges of a strong-clique matching. | L1 | To be checked by the Lean planner | Easy (~55 LOC) | **Yes** (`Defs.lean`) |
| **L4** | `list_to_isCycle` & `glue_path_cycle` & `isCycle_exists_two_adj` | Every `Nodup`, `IsChain G.Adj` list of length $\ge 3$ with wrap-around edge yields a `Walk.IsCycle` of equal length; gluing disjoint path $P$ and tail $Q$ yields a cycle of length $|P| + |Q|$; every cycle vertex has $\ge 2$ distinct neighbors. | — | To be checked by the Lean planner | Easy–Med (~70 LOC) | **Yes** (`Defs.lean`) |
| **L5** | `redei_hamiltonian_path` | Every finite set $S$ with a semicomplete binary relation $R$ admits a repetition-free ordering $L$ with `L.IsChain R`. | — | To be checked by the Lean planner | Easy (~60 LOC) | **Yes** (`BipartitePath.lean`) |
| **L6** | `bipartite_matching_cycle` (CCKP Lem. 2.1 Pt. 1 + closing) | If $k \ge 3$, $M$ is a strong-clique matching, $W$ is a valid $x$-transversal of size $k$, and both $W, W'$ are independent, then $G$ contains $C_{2k}$. | L3, L4, L5 | To be checked by the Lean planner | Easy–Med (~110 LOC) | **Yes** (`BipartitePath.lean`) |
| **L7** | `isXMPath_end_mate_not_mem` & `specialA_structure` | For an $(x, M)$-path ending at $r$, $r' \notin V(P)$ and $rr' \neq xx'$; for $x$-special $M$, $|A_x(M)| = |M| - 1$ and $\{x, x'\}, A_x, A_x'$ partition $V(M)$. | L3 | To be checked by the Lean planner | Easy (~100 LOC) | **Yes** (`Special.lean`) |
| **L8** | `obs41_a` & `obs41_b` (Repair L4c) | For a strong-clique matching $M$ with $|M| \ge 3$ and $x \in V(M)$: (a) no length-$2$ $(x, M)$-path $\iff M$ is $x$-special; (b) if $x$-special, $(x, M)$-paths exist for every $\ell \in \{1, \dots, |M|\} \setminus \{2\}$. | L3, L7 | To be checked by the Lean planner | Medium (~140 LOC) | **Yes** (`Special.lean`) |
| **L9** | `special_card4_has_C6` & `special_card5_has_triangle` (Repair L4c) | A $z$-special matching of size $4$ contains $C_6$; a $w$-special matching of size $5$ contains a triangle on $3$ distinct edges of $M'$. | L4, L7 | To be checked by the Lean planner | Easy (~50 LOC) | **Yes** (`Special.lean`) |
| **L10** | `xmPath_prepend_nonM`, `xmPath_lift_from_mate`, `mate_has_nbr_of_isolated` (Repair L4a) | Prepending $xy$ lifts $(y, M \setminus \{xx'\})$-paths; if $v$ has no neighbor in $V(M \setminus \{vv'\})$, then $v'$ hits every edge of $M \setminus \{vv'\}$ and prepending $vv'$ lifts any $(v', M)$-path to a $(v, M)$-path. | L3, L7 | To be checked by the Lean planner | Easy–Med (~100 LOC) | **Yes** (`PathLemma.lean`) |
| **L11** | `lem_path1` & `xmPath_failure_cases` (CCKP Lem. 4.2 + 3-case Failure Cor.) | Strong induction on $\ell$: non-$x$-special $M$ with $x$-neighbor in $V(M \setminus \{xx'\})$ has $(x, M)$-paths of all lengths $1 \le \ell \le |M| - 1$. Failure for $1 \le L \le |M| - 1$ ($|M| \ge 3$) forces $(L = 1 \land v\text{ isolated}) \lor (L = 2 \land v\text{-special}) \lor (L = 3 \land v'\text{-special})$. | L8, L10 | To be checked by the Lean planner | Medium–Hard (~200 LOC) | **Yes** (`PathLemma.lean`) |
| **L12** | `claim44_P3` & `claim44_triangle` & `claim44_transversal_indep` (Repairs L1, L2, L4b) | For $k \ge 3, |M| = 2k$: any 4-edge fan $(x; y, z, w)$ with $P_3$ $y$-$z$-$w$, or any 3-edge triangle $(x, y, z)$, yields $C_{2k}$; hence every valid $x$-transversal $W$ is independent in $C_{2k}$-free $G$. | L4, L9, L11 | To be checked by the Lean planner | Medium–Hard (~260 LOC) | **Yes** (`Claims44_45.lean`) |
| **L13** | `claim45_P3_primes` & `claim45_transversal_no_P3` (Repair L2 `line 706`) | For $k \ge 3, |M| = 2k$: any 4-edge fan $(x; y, z, w)$ with $y'z', z'w' \in E(G)$ yields $C_{2k}$; hence $W'$ has no $P_3$ for any valid $x$-transversal $W$. | L4, L9, L11, L12 | To be checked by the Lean planner | Medium (~105 LOC) | **Yes** (`Claims44_45.lean`) |
| **L14** | `claim46_edge_primes` & `claim46_transversal_indep` (Repairs L2 `line 745`, L3) | For $k \ge 3, |M| = 2k$: any 4-edge fan $(x; y, z, w)$ with $y'z' \in E(G)$ yields $C_{2k}$; hence $W'$ is independent for every valid $x$-transversal $W$ with $|W| \ge 3$. | L4, L9, L11, L12, L13 | To be checked by the Lean planner | Hard (~230 LOC) | **Yes** (`Claim46_Main.lean`) |
| **L15** | `exists_large_transversal` (Repair L4d) | For $k \ge 3, |M| = 2k$, pigeonhole on one edge $e_0 \in M$ yields $x \in V(M)$ and a valid $x$-transversal $W$ with $|W| = k$. | L3 | To be checked by the Lean planner | Easy (~45 LOC) | **Yes** (`Claim46_Main.lean`) |
| **L16** | `cckp_lemma43`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`, `cckp_lemma43_fin`, `cckp_lemma43_subgraph` | Corrected CCKP Lemma 4.3: for $k \ge 3$ and $C_{2k}$-free $G$, every matching $M \subseteq C$ in a strong clique $C$ satisfies $|M| \le 2k - 1$ (pure Mathlib `lineGraph.edist ≤ 2`, `SimpleGraph (Fin N)`, and `Subgraph.IsMatching` forms). | L1, L2, L6, L12, L14, L15 | To be checked by the Lean planner | Easy (~105 LOC) | **Yes** (`Claim46_Main.lean`) |
| **L17** | `hairyK_tight`, `k2_counterexample`, `positive_nonvacuity_k3`, `subgraph_nonvacuity_k3` | Sharpness of $|M| \le 2k - 1$ for all $k \ge 3$, $k = 2$ counterexample on 8 vertices, and anti-vacuity checks `S1–S5`. | L4, L16 | To be checked by the Lean planner | Easy–Med (~210 LOC) | **Yes** (`Sanity.lean`) |

### 4.2 Part B — General-$k$ Large-$\Delta$ Proof Engine (Steps 2–7: Target Theorem 1B + Folded Corollary 1B′)

| # | Lemma / Theorem Name | Exact Mathematical Statement | Depends On | Mathlib Availability | Est. Difficulty | In Planned Lemma 4.3 Build? |
|---:|---|---|---|---|---|---|
| **L18** | `edgeInduced_subgraph_basic` | Given $S \subseteq E(G)$, define **`H : SimpleGraph V`** directly on the ambient vertex type $V$ via `H.Adj u v ↔ s(u, v) ∈ S` (Finding F7): `H ≤ G` holds definitionally, `H.edgeFinset = S`, $\deg_H(v) \le \deg_G(v) \le \Delta$, isolated vertices in $V \setminus V(H)$ have $t_C = 0$ (never entering a Tutte–Berge barrier), $r_x^{\mathrm{out}}$ absorbs into $r_x^I$ on $I = V \setminus U$, and matchings of $H$ correspond to matchings of $G$ inside $S$. | L2 | To be checked by the Lean planner | Easy (~70 LOC) | No |
| **L19** | `tutte_berge_formula` & `matchingNumber_le` | For any finite simple graph $H$, there exists $U \subseteq V$ such that $|U| + \sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)| / 2 \rfloor = \mu(H)$ — proved from Tutte's 1-factor theorem by splitting on deficiency $q := |V(H)| - 2\mu(H) \in \{0, 1\}$ ($U = \emptyset$) vs. $q \ge 2$ (adding **$q - 2$** universal apex vertices, Finding F2) — plus `matchingNumber_le` (~20 LOC) bridging L16 to $\mu(H) \le 2k - 1$. | L16, L18 *(for `matchingNumber_le`; `tutte_berge_formula` itself: —)* | To be checked by the Lean planner *(Tutte's 1-factor theorem / Tutte–Berge availability & API to be checked)* | Medium–Hard (~200–350 LOC) if Mathlib has Tutte; else **Hard (~600–1,000 LOC)** from scratch | No |
| **L20** | `component_edge_superadditive` | For $f(t) = t(2t+1) = \binom{2t+1}{2}$: $f(0) = 0$, $f$ is increasing and superadditive ($f(a) + f(b) \le f(a+b)$); hence $|E(H - U)| \le \binom{2d + 1}{2}$ where $d = 2k - 1 - |U| \ge \sum_C \lfloor |V(C)| / 2 \rfloor$. | L19 | To be checked by the Lean planner | Easy (~70 LOC) | No |
| **L21** | `step3_small_cover_bound` | If $|U| \le 2k - 2$, $k \ge 3$, and $\Delta \ge 2k^2 - 3k + 4$, then $|E(H)| \le |U|\Delta + \binom{2(2k-1-|U|)+1}{2} \le (2k-1)\Delta - \binom{2k-1}{2}$. | L18, L20 | To be checked by the Lean planner | Easy (~50 LOC) | No |
| **L22** | `step4_vertex_cover_accounting` | **Decoupled from L19 (Finding F5):** For **any** vertex cover $U \subseteq V$ of $H$ with $|U| = 2k - 1$ (so $I := V \setminus U$ is independent in $H$): $|E(H)| = (2k-1)\Delta - \binom{2k-1}{2} + m_G - m_{\mathrm{ex}} - e$; beating the bound forces $m_G \ge m_{\mathrm{ex}} + e + 1 \ge 1$; $|N_x| = \Delta - d_x - e_x$; $|N_x| \le |S_x| = |N_x| + r_x^I \le \Delta - d_x$ with $r_x^I \le e_x$ (with $e_x = d_x^{\mathrm{slack}} + r_x^I$ under ambient L18). | L18 | To be checked by the Lean planner | Easy–Med (~120 LOC) | No |
| **L23** | `step5_bipartite_C2k_common_nbrs` | **Parameterized over arbitrary $H$-independent $I_0 \subseteq V \setminus U$ (Finding F5):** For $k \ge 3$, $C_{2k}$-free $G$, $u \neq v \in U$ with $uv \notin E(G)$, $N_x^0 := N_H(x) \cap I_0$, $S_x^0 := N_G(x) \cap I_0$, $A := N_u^0 \setminus S_v^0$, $B := N_v^0 \setminus S_u^0$: $A \cap B = \emptyset$, $G[A, B]$ is complete bipartite, **explicitly exporting** $\min(|A|, |B|) \le k - 2$ and $|S_u^0 \cap S_v^0| \ge \min(|N_u^0|, |N_v^0|) - (k - 2)$ (in $\mathbb{Z}$). | L4, L18 | To be checked by the Lean planner | Medium (~120 LOC) | No |
| **L24** | `extract_k_prefix_of_large_comp` | **Simplified (Finding F9):** If a finite simple graph $F$ has a connected component $K$ of size $\ge k \ge 1$, inductively build a connected prefix list $v_1, \dots, v_k \in K$ with parent pointer $p(i) < i$ and $F.\mathrm{Adj}\; v_{p(i)}\; v_i$ for each $2 \le i \le k$ (no spanning-tree or leaf-pruning API needed!). | — | To be checked by the Lean planner | Easy (~40–60 LOC) | No |
| **L25** | `step6_quad_tree_intersection` *(and/or `step6_crude_tree_intersection`)* | Using L23's exported $\min(|A|, |B|) \le k - 2$ on $N_x \setminus N_y$ (in $\mathbb{Z}$): $|N_x \setminus N_y| \le e_y + \max(0, d_y - d_x) + (k - 2)$; telescoping over L24's connected prefix $v_1, \dots, v_k \subseteq \overline{G[U]}$ and double-counting $m_G - \sum_{i=1}^k \bar{d}_{v_i} \le \binom{k-1}{2} - (k - 1)$ yields $|\bigcap_{i=1}^k S_{v_i}| \ge k$ for all $\Delta \ge \frac{7k^2 - 13k + 6}{2}$ (cubic fallback: $\Delta \ge 2k^3 - 5k + 2$). | L22, L23, L24 | To be checked by the Lean planner | Medium (~130 LOC) | No |
| **L26** | `Kkk_contains_C2k` | If $X, Y \subseteq V(G)$ are disjoint with $|X| = |Y| = k \ge 3$ and $G$ is complete bipartite between $X$ and $Y$, then $G$ contains a `Walk.IsCycle` of length $2k$. | L4 | To be checked by the Lean planner | Easy (~40 LOC) | No |
| **L27** | `ore_hamiltonian_connected` | For any finite simple graph $F$ on $n \ge 3$ vertices: if $\deg_F(x) + \deg_F(y) \ge n + 1$ for all distinct non-adjacent $x, y$, then for every distinct $u, v \in V(F)$, $F$ has a Hamiltonian $u$-$v$ path (length $n - 1$; proved via $(n+1)$-closure & `List` subsegment reversal — Finding F8). | — | To be checked by the Lean planner | **Hard (~250–380 LOC)** | No |
| **L28** | `step7_close_C2k` & `c2kfree_large_delta_main` | If every component of $\overline{G[U]}$ has size $\le k - 1$, then $\delta(G[U]) \ge k$, L27 gives a Hamiltonian $u$-$v$ path for any non-edge $uv$ ($m_G \ge 1$), and $w \in S_u \cap S_v$ closes $C_{2k}$ via L4. Assembling L16 + L18–L27 proves Target Theorem 1B (pure Mathlib statement, for $\Delta \ge \Delta_0^{\mathrm{quad}}(k)$ or $\Delta_0^{\mathrm{crude}}(k)$). | L4, L16, L18–L23, L25, L26, L27 | To be checked by the Lean planner | Easy–Med (~100 LOC) | No |
| **L28b** | `c2kfree_large_delta_stability_unique` | **Folded Target Corollary 1B′ (§2.6, Finding F11, `unverified candidate`):** For $k \ge 3$ and $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1$: any strong clique $S$ with $|S| \ge (2k - 2)\Delta + \frac{3k^2 - 7k + 6}{2}$ satisfies $H \subseteq H_{k, \Delta}$ (sharp linear-gap stability), and equality $|S| = (2k - 1)(\Delta - k + 1)$ forces $H \cong H_{k, \Delta}$ uniquely. | L4, L16, L18–L27 | To be checked by the Lean planner | Easy (~80–110 LOC) | No |
| **L29** | `hairyK_general_sharpness` | For every $k \ge 3$ and $\Delta \ge 2k - 1$, $H_{k, \Delta}$ on $(2k-1)(\Delta - 2k + 3)$ vertices is $C_{2k}$-free, has **exact `maxDegree = Δ`** (Finding F9), and has a Mathlib strong clique of size $(2k-1)(\Delta - k + 1)$. | L1, L4 | To be checked by the Lean planner | Easy–Med (~100 LOC) | No *(extends L17)* |

### 4.3 Part C — $k = 3$ Audited Refinement to $\Delta_0(3) = 11$ (Target Theorem 1A)

| # | Lemma / Theorem Name | Exact Mathematical Statement | Depends On | Mathlib Availability | Est. Difficulty | In Planned Lemma 4.3 Build? |
|---:|---|---|---|---|---|---|
| **L30** | `k3_u5_34graph_bound` | For $k = 3, |U| = 5$, any $(G[U], e)$ with $m_G \ge 1, \sum e \le m_G - 1$ and $\Delta \ge 11$ either has a $P_3$ $a$-$c$-$b$ in $\overline{G[U]}$ with $R(c; a, b) \le \Delta$, or $\Delta(\overline{G[U]}) \le 1$ (explicit 4-edge Ham path in $K_5 - e, K_5 - 2K_2$ + $|S_u \cap S_v| \ge 1$), or is isomorphic to $(K_4 \sqcup \{4\}, e = (0,1,1,1,0))$ at $\Delta = 11$. **Committed to the 4-case algebraic hand proof (`D2B_AUDIT` §1.8, zero `decide` — Finding F6: raw `Fin 5` reflection spans `205,184` labeled tuples and blows `-M 3000`).** | L22, L23, L26 | To be checked by the Lean planner | Medium (~250–350 LOC, algebraic) | No |
| **L31** | `k3_u5_K4_isolated` | For $k = 3, |U| = 5$, $G[U] \cong K_4 \sqcup \{4\}$, $m_G = 4, e \le 3$, and $\Delta \ge 6$: $P_3$-in-$K_4$ cycle $4 - x - a - w - b - y - 4$ yields $C_6$. | L4, L22, L23 | To be checked by the Lean planner | Easy (~60 LOC) | No |
| **L32** | `k3_kst_K33_free` | In any $K_{3,3}$-free graph $F$ on $n$ vertices, $\sum_{v} \binom{\deg_F(v)}{3} \le 2\binom{n}{3}$; for **all $n \le 2t + 1$** ($t \in \{0, 1, 2, 3, 4, 5\}$, covering even-order components too — Finding F9), $|E(F)| \le h(t) \in \{0, 3, 10, 17, 26, 36\}$; superadditivity kills $|U| \le 3$ for $\Delta \ge 10$. | L19, L26 | To be checked by the Lean planner | Easy–Med (~120 LOC) | No |
| **L32b** | `k3_u4_accounting` | **NEW (Finding F5):** For $k = 3, |U| = 4, d = 1$: handles both $C_0 = \emptyset$ ($|E(H)| \le 4\Delta \le 5\Delta - 10$ for $\Delta \ge 10$) and nontrivial $C_0$ ($|V(C_0)| \in \{2, 3\}, |E(C_0)| \le 3$), with $I_0 := V \setminus (U \cup V(C_0))$ independent in $H$, proving $|E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) \le 12 - \Delta$ and the $r_x^{C_0}$-safe identities $|N_H(x) \cap I_0| = \Delta - d_x - c_x - (e_x - r_x^{C_0}) \ge \Delta - d_x - c_x - e_x$ and $|S_x^0| \le \Delta - d_x - c_x$. | L18, L19 | To be checked by the Lean planner | Easy–Med (~80 LOC) | No |
| **L33** | `k3_u4_delta11` | For $k = 3, |U| = 4, \Delta \ge 11$: via L32b, $|E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) \le 12 - \Delta \le 1$, and Subcases A ($|E(G[U])| = 0, e \le 1$) and B ($|E(G[U])| = 1, e = 0$) both force $K_{3,3} \supseteq C_6$ on $I_0$ using L23. | L18, L19, L23, L26, L32b | To be checked by the Lean planner | Easy–Med (~100 LOC) | No |
| **L34** | `c6free_delta11_main` | Final pure-Mathlib assembly of Target Theorem 1A: $C_6$-free, $\Delta(G) \le \Delta$, $\Delta \ge 11 \implies |C| \le 5\Delta - 10$ (note: for $k = 3$ standalone, L27 Ore is NOT even needed — only explicit 4-edge Hamiltonian paths in $K_5 - e$ and $K_5 - 2K_2$!). | L4, L16, L18–L20, L22–L23, L26, L30–L33 | To be checked by the Lean planner | Easy (~60 LOC) | No |

### 4.4 Part D — Optional Candidate Lemmas for $k = 3$ Push to $\Delta_0(3) = 9$ (§3.1, `unverified candidate`)

| # | Lemma / Theorem Name | Exact Mathematical Statement | Depends On | Mathlib Availability | Est. Difficulty | In Planned Lemma 4.3 Build? |
|---:|---|---|---|---|---|---|
| **L35** | `k3_P3_weak_C6` (Lemma R1) | If $a, b, c \in U$ distinct, $|S_a \cap S_b \cap S_c| \ge 1$, $\min(|S_c \cap S_a|, |S_c \cap S_b|) \ge 2$, $\max \ge 3$, then $G$ contains $C_6$; kills $|U| = 5$ for all $\Delta \ge 9$ (with L31 via algebraic classification), $\Delta \ge 7$ (with `M2_p3weak`), and all $\Delta \ge 6$ (adding the 3-tuple bridge closure). | L4, L22, L23 | To be checked by the Lean planner | Easy–Med (~50 LOC + algebraic check) | No |
| **L36** | `k3_u4_K3_killer` (Lemma R2 Pt. 1) | For $k = 3, |U| = 4, C_0 = K_3 \subseteq H - U$: $|U_{\ge 2}| \le 2$ and $|N_H(w) \cap C_0| \le 2$ for $w \in U \setminus U_{\ge 2}$ when $|U_{\ge 2}| = 2$, hence $|E(H)| \le \max(2\Delta + 10, \Delta + 18, 25) \le 5\Delta - 10$ for **all $\Delta \ge 7$** (Finding F12 sharpening). | L4, L23, L32b | To be checked by the Lean planner | Medium (~160 LOC) | No |
| **L37** | `k3_u4_nonK3_delta8` (Lemma R2 Pt. 2) | For $k = 3, |U| = 4, |E(C_0)| \le 2, \Delta \ge 8$: via L32b, $|E(G[U])| + e + (2 - |E(C_0)|) \le 11 - \Delta \le 3$ forces $C_6$ via L35 + `comp_tri` + `P3+u` + `2K2`. **Drop naive `Fin 4` kernel `decide` (`56,320` $P_3$ tuples / `61,191` total — Finding F6); use canonical 11-graph symmetry reduction + algebraic $c$-vector pruning (`< 1,000` checks) or direct algebraic proof.** | L4, L23, L32b, L35 | To be checked by the Lean planner | Medium (~180–260 LOC, symmetry-pruned or algebraic) | No |
| **L38** | `k3_ham_conn_5comp_cover` (Lemma R3) | Any 5-vertex subgraph $C_0 \in \{K_5, K_5 - e, K_5 - 2K_2\}$ of a $C_6$-free strong clique $H$ is a vertex cover of $H$ (applying decoupled L22 + L23 to $V(C_0)$), forcing $|E(H)| \le 5\Delta - 10$ for **all $\Delta \ge 5$** (Finding F12); combined with $d = 2$ partition accounting (L19), kills $|U| = 3$ for $\Delta \ge 9$. | L4, L19, L22, L23 | To be checked by the Lean planner | Easy–Med (~120 LOC) | No |
| **L39** | `p5free_edge_bound` & `k3_n11_c6free_le33` (Lemma R4) | Elementary connected-component proof that any $P_5$-free graph on $d$ vertices has $\le \lfloor 3d/2 \rfloor$ edges (~30 LOC, no general Erdős–Gallai needed); any $C_6$-free graph on $n \le 11$ vertices has $\le 33$ edges; **plus 10-line multi-component superadditivity check for $h' = (0, 3, 10, 17, 26, 33)$ over all partitions of $5$ (Finding F3)**, killing $|U| = 0$ at $\Delta \ge 9$. | L4, L19, L26, L32 | To be checked by the Lean planner | Medium (~130–180 LOC) | No |
| **L40** | `c6free_delta9_main` | Assembly of Candidate $\Delta_0(3) = 9$ for $C_6$-free graphs ($\omega'_2(G) \le 5\Delta - 10$ for all $\Delta \ge 9$). | L4, L16, L18–L20, L22–L23, L31–L32b, L35–L39 | To be checked by the Lean planner | Easy (~60 LOC) | No |

*Estimated incremental Lean LOC beyond the already-planned `cckp43/` build (`~1,925` LOC after L7 `~100` adjustment):*
- **$k = 3, \Delta_0(3) = 11$ (Milestone 1 — zero Ore needed!):** ~`1,000–1,350` LOC if Mathlib has Tutte's 1-factor theorem (else +~`400–650` LOC for L19 from scratch; L18–L23, L26, L30–L34 including L32b and algebraic L30).
- **General $k \ge 3, \Delta_0^{\mathrm{quad}}(k)$ + folded Corollary 1B′ (Milestone 2 — adds Ore + connected prefix + stability/uniqueness):** +~`650–850` LOC (L24, L25, L27–L29 including L28b).
- **$k = 3, \Delta_0(3) = 9$ upgrade (Milestone 1b):** +~`600–750` LOC (L35–L40).

---

## 5. Weak Points, Risk Register, and Tiny Computational Checks

Updated after independent audit ([LARGE_DELTA_OUTLINE_CRITIQUE.md §5.1](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md)) — tracking which risks were mathematically retired vs. which remain open engineering or research risks:

| # | Step / Component | Status & Why It Is / Was a Weak Point | Current Severity | Concrete Verification / Next Tiny Check (`< 60 s`, `run_low_d5.sh`) |
|---:|---|---|---|---|
| **W1** | **Step 6B quadratic bound ($\Delta_0^{\mathrm{quad}}(k) = \frac{7k^2 - 13k + 6}{2}$, §2.4)** | **Mathematically retired on paper/Python** (`LARGE_DELTA_OUTLINE_CRITIQUE.md §2.4`: verified line-by-line + `6,000` adversarial concrete finite-set/tree trials across $k = 3..6$ with `0` failures; also shown sharp for the Step 6B single-tree telescoping inequality on $G[U] = K_{k-1} \sqcup kK_1$). Still `unverified candidate` until Lean-verified. | **Low** *(Lean `ℤ`-cast discipline only)* | Perform all Step 6B subtractions in `ℤ` via `(· : ℤ)` casts of `Finset.card` in L25, eliminating `ℕ` underflow hazards completely. |
| **W2** | **Lemma R2 ($K_3$-killer for $|U| = 4$) & $r_x^{C_0}$ accounting (§2.5, §3.1)** | **Mathematically retired on paper/Python** (`LARGE_DELTA_OUTLINE_CRITIQUE.md §2.5, §3.1`): exact $r_x^{C_0}$-safe bounds $|N_H(x) \cap I_0| = \Delta - d_x - c_x - (e_x - r_x^{C_0}) \ge \Delta - d_x - c_x - e_x$ and $|S_x^0| \le \Delta - d_x - c_x$ hold unconditionally; exhaustive check confirms `0` survivors at $\Delta \ge 8$ for $|E(C_0)| \le 2$; $K_3$-killer sharpened to $\Delta \ge 7$ via $2\Delta + 10$. | **Low** *(Lean plumbing via L32b)* | Implement **L32b (`k3_u4_accounting`)** explicitly before L33/L36/L37 (Finding F5), covering both $C_0 = \emptyset$ and $r_x^{C_0} \ge 0$. |
| **W3** | **Lemma R4 ($n \le 11$, $|E(F)| \le 33$) & $\mathrm{ex}(d, P_5)$ (§3.1, L39)** | **Finding F3 fixed:** added the previously missing multi-component superadditivity check for $h' = (0, 3, 10, 17, 26, 33)$ over all partitions of $5$ (covering $|V(H)| > 11$ when $|U| = 0$). Also verified an elementary 5-line connected-component proof of $\mathrm{ex}(d, P_5) \le \lfloor 3d/2 \rfloor$ (connected $m \ge 5 \implies \le m$ edges, avoiding general Erdős–Gallai). | **Low** | Direct ~30-line Lean proof of `p5free_edge_bound` + 10-line superadditivity check in L39 (`Depends On: L4, L19, L26, L32`). |
| **W4** | **Tutte–Berge Lean formalization & Mathlib API (L19)** | **Finding F2 fixed:** corrected v1's broken $q$-apex reduction to split on deficiency $q = |V(H)| - 2\mu(H) \in \{0, 1\}$ ($U = \emptyset$) vs. $q \ge 2$ (adding **$q - 2$** universal apices). Remaining **engineering** risk: Mathlib's exact Tutte 1-factor theorem API has not yet been inspected; if absent, proving Tutte/Tutte–Berge from scratch is `Hard (~600–1,000 LOC)` rather than `~200–350 LOC`. | **Medium–High** *(engineering risk, not math)* | Lean planner inspects Mathlib's matching/Tutte modules first before writing any code (zero-compute read-only check). |
| **W5** | **Finite reflection vs. hand proof for L30 & L37** | **Finding F6 fixed:** raw `Fin 5` reflection for L30 spans **`205,184`** labeled `(G[U], e)` tuples ($\sum_{m=1}^{10} \binom{10}{m}\binom{m+4}{5} = 205{,}184$) and raw `Fin 4` reflection for L37 spans **`56,320`** $P_3$ tuples (`61,191` total across $|E(C_0)| \le 2$) — naive kernel `decide` will blow `-M 3000` heap/timeout. Resolved by committing L30 to the 4-case algebraic hand proof (`D2B_AUDIT` §1.8) and L37 to canonical 11-graph symmetry reduction + algebraic $c$-pruning (`< 1,000` checks) or direct algebraic proof. | **Low–Medium** | Before coding L37, run a `< 2 s` Python count verifying the symmetry-reduced + $c$-pruned predicate drops L37 below `< 1,000` arithmetic checks (or write the direct algebraic proof). |
| **W6** | **General-$k$ linear ($O(k)$) roadmap (§3.2 Barriers G1–G2, New Rank #1 S1)** | Strictly an unproved research target — updated per **Finding F4** with both concrete technical barriers: (a) Barrier G1's full sublinear bottleneck $1 \le d \le \varepsilon k$ (not just $d = O(1)$), and (b) Barrier G2's exact $C_k$ (exact Turán / Bondy–Bollobás, not Erdős–Gallai/Woodall) vs. 1-/2-path-cover dichotomy across the medium-density range $k \le m_G \lesssim k^2$. | **High** *(only affects §3.2 / S1, NOT Target Theorems 1A–1B)* | Execute the §6.4 `< 60 s` Python test over all `1,044` non-isomorphic 7-vertex graphs ($k = 4$) measuring the exact minimum $\Delta$ achieved by `(P1) + (P2) + (P3)` vs. Step 6B's $\Delta_0^{\mathrm{quad}}(4) = 33$. |
| **W7** | **3 surviving tuples of `M2_p3weak` at $k = 3, |U| = 5, \Delta = 6$ (§3.1)** | **Mathematically retired on paper** (`LARGE_DELTA_OUTLINE_CRITIQUE.md §3.1`): all three tuples (`g5, g9, g13`) are explicitly refuted by short $C_6$ constructions valid for arbitrary $r_x^I \ge 0$ (recorded in §3.1 Lemma R1), eliminating $|U| = 5$ at $k = 3$ for **all $\Delta \ge 6$** (`unverified candidate` until Lean-verified). | **Low** *(only affects $\Delta = 6$)* | Ready to translate directly into Lean if $\Delta = 6$ is pursued via Tutte–Berge-restricted SAT on $|U| \le 4$. |
| **W8** | **Paywalled VoRs (CCKP *JGT* 2021; CvBKP *Indag. Math.* 2020)** | Only arXiv/HAL preprints were read (`2003.10139v1`, `1903.06087v1`). Doesn't affect mathematical truth once Lean proves corrected Lemma 4.3 self-contained, but affects external attribution wording (whether CCKP fixed L1–L3 in *JGT* proofs). | **Low** *(attribution only)* | N/A (requires journal PDF access prior to external submission). |

*Scratch computational checks (supporting evidence only; NOT Lean verification):* Original `/tmp/out1/` checks and independent adversarial re-checks in `/tmp/out1cr/` ([LARGE_DELTA_OUTLINE_CRITIQUE.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md)) + [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md) (all via `run_low_d5.sh`) confirmed: W1 (`6,000` trials, `0` failures + sharpness on $K_{k-1} \sqcup kK_1$); W2 ($r_x^{C_0}$-safe identity + `0` survivors for $|E(C_0)| \le 2$ at $\Delta \ge 8$); W3 (connected $P_5$-free $m \ge 5 \implies \le m$ edges + exact DP `33, 31, 31, 25`); F6 exact tuple counts (`205,184` for L30; `56,320` $P_3$ / `61,191` total for L37); and F10 ($F_{k, k-1, 2k-2}$ full longest-cycle brute force for $k = 3..6$ and structure check at $k = 7$). All remain `unverified candidate` until Lean-verified.

---

## 6. BOLDER TARGETS (Re-Ranked per Critique §6.3)

Re-ranked by **Impact $\times$ Ambition $\times$ Feasibility** per [LARGE_DELTA_OUTLINE_CRITIQUE.md §6.2–6.4](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md). Every target below remains an **unproved candidate** (zero claims).
- *Disposition of v1 targets:* v1 Rank #2 (extremal uniqueness & linear-gap stability for $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1$) is **folded directly into Target Theorem 1B as Target Corollary 1B′** (§1.2, §2.6, L28b) because both parts follow in ~10 lines from §2 (with extension down to $\Delta \ge 2k$ subsumed into Rank #1 below). v1 Rank #4 ($\omega'_2 \le 2k^2 - 3k + 2$ at $\Delta = 2k - 2$) is **REMOVED — DISPROVED for every $k \ge 4$** by $F_{k, k-1, 2k-2}$ ([CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md), Finding F10) and replaced by Stronger Target S2 (Rank #3 below).

### Rank #1 — Stronger Target S1: Unified All-$k$ / All-$\ell$ Linear-Threshold Theorem ($\Delta_0 = Ck / C\ell$) + Exact Stability for $C_{2k}$-Free, $P_\ell$-Free, and $\{C_{\ell-1}, C_\ell, C_{\ell+1}\}$-Free

- **Precise Statement (`unverified candidate`):** Prove **simultaneously** — first for linear thresholds $\Delta \ge C k$ (resp. $C \ell$) with an explicit absolute constant $C$, and targeting the full repaired boundaries $\Delta \ge 2k - 1$ (resp. $\Delta \ge \ell - 3$) as North Star:
  1. *($C_{2k}$-Free, $k \ge 3$ — CvBKP Conj. 7 / CCKP Conj. 5 / CvB Thesis Conj. 4.1.8 first half):* For $\Delta \ge \Delta_0(k)$, $\omega'_2(G) \le (2k - 1)\Delta - \binom{2k - 1}{2}$, with unique extremal strong clique $H_{k, \Delta}$ (for $\Delta \ge 2k$) and sharp linear-gap stability $|S| \le (2k - 2)\Delta + O(k^2)$ whenever $H \not\subseteq H_{k, \Delta}$.
  2. *($P_\ell$-Free, $\ell \ge 5$ — CvB Thesis Conj. 4.1.8 second half):* For $\Delta \ge \Delta_0^{\mathrm{path}}(\ell)$, $\omega'_2(G) \le (\ell - 3)\Delta - \binom{\ell - 3}{2}$, with unique extremal strong clique $H_{\ell - 3}^{\mathrm{hairy}}$ and linear-gap stability.
  3. *($\{C_{\ell-1}, C_\ell, C_{\ell+1}\}$-Free, $\ell \ge 5$ — exact sharp tightening of CvBKP Thm. 8(iii) / Thm. 20(ii)):* For $\Delta \ge \Delta_0^{\mathrm{3cyc}}(\ell)$, $\omega'_2(G) \le (\ell - 2)\Delta - \binom{\ell - 2}{2}$ (tightening $(\ell - 2)(\Delta - 1) + 2$ to the exact sharp constant $-\binom{\ell - 2}{2}$).
- **Why Plausible (Data & Structural Shortcut — Finding F11):**
  - For **$P_\ell$-free** and **$\{C_{\ell-1}, C_\ell, C_{\ell+1}\}$-free**, **CvBKP Theorem 20(i)–(ii)** ([strongclique_subm.tex:582–642](file:///workspace/research/STRC6/sources/1903.06087/strongclique_subm.tex#L582-L642)) **ALREADY supplies a 15-line greedy path cover** $U = V(W_I)$ of size $\le \ell - 3$ (resp. $\le \ell - 2$) with at most one uncovered edge $x_1 y_I$! When $|U| = \ell - 3$ in the $P_\ell$-free case, if $x_1 y_I \in E(H)$ is present it closes a $C_{\ell - 1}$ on $V(W_I^*)$ that cannot touch any outside vertex (else $P_\ell$), forcing $|V(H)| = \ell - 1$ immediately; in the $\{C_{\ell-1}, C_\ell, C_{\ell+1}\}$-free case at $|U| = \ell - 2$, $x_1 y_I$ directly closes $C_\ell$! Thus **BOTH classes bypass CCKP Lemma 4.3 and Tutte–Berge completely** — plugging directly into Steps 4–7 yields an immediate **$O(\ell^2)$ tier** right now (e.g., for $P_\ell$-free: Step 6 forbids $K_{\lfloor \ell/2 \rfloor, \lceil \ell/2 \rceil} \supseteq P_\ell$, leaving $\delta(G[U]) \ge \frac{|U|-1}{2}$, so Dirac guarantees a Hamiltonian path or cycle in $G[U]$, which closes to $P_\ell$ via 3 vertices of $I$ using one common neighbor $w_2 \in S_u \cap S_v$!).
  - For **$C_{2k}$-free**, §2.4 already reduced $\Delta_0(k)$ from $O(k^3)$ to $O(k^2)$ (and folded uniqueness/stability for $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1$ in §2.6), and every known worst-case graph drops to linear once the right $C_{2k}$ pattern is used ($K_{2k-2} \sqcup \{v_0\}$ already falls at $\Delta \ge 3k - 3$).
- **Key Obstacle:** Breaking the $\Theta(k^2)$ barrier (proved sharp for single-tree Step 6B on $K_{k-1} \sqcup kK_1$) requires resolving both Finding F4 gaps: (i) the sublinear regime $1 \le d \le \varepsilon k$ inside Step 3 (Barrier G1), and (ii) the exact-$C_k$-or-path-cover dichotomy across $k \le m_G \lesssim k^2$ inside $|U| = 2k - 1$ (Barrier G2).
- **Concrete First Step:** See **§6.1** immediately below (Linear Cycle-or-Path-Cover Dichotomy + `< 60 s` `1,044`-graph $k = 4$ test, plus the 1-day $P_\ell$-free $O(\ell^2)$ bonus write-up).

### Rank #2 — Complete Exact $\omega'_2(G)$ for ALL $C_6$-Free Graphs Across EVERY $\Delta \ge 1$ *(v1 Rank #1)*

- **Precise Statement (`unverified candidate`):** For every finite simple $C_6$-free graph $G$ with $\Delta(G) \le \Delta$ ($\Delta \ge 1$),
  $$\omega'_2(G) \le \begin{cases} 1 & \Delta = 1, \\ 5 & \Delta = 2, \\ 8 & \Delta = 3, \\ 11 & \Delta = 4, \\ 5\Delta - 10 & \Delta \ge 5, \end{cases}$$
  sharp at every $\Delta \ge 1$ (attained by $K_2$, $C_5$, the $7$-vertex non-$2K_2$-free $K_{2,3}$-plus-ear witness, $G_3$, and hairy $K_5$ — with $G_3^{(1)} = F_{3, 2, 5}$ tying hairy $K_5$ at $\Delta = 5$ as an unverified local observation slated for Plan Item 4).
- **Why Plausible (Data):** Even closer than in v1: $\Delta \in \{1, 2, 3\}$ are trivial/tiny-exhaustive (`0.029 s`, [NEXT_STRC6.md §A.1](file:///workspace/research/STRC6/NEXT_STRC6.md#L48-L50)); $\Delta = 4$ (`RESULT_B4_v2`) and $\Delta = 5$ (`RESULT_D5_v2`) are machine-certified; $\Delta \ge 11$ is audited (`D2B_AUDIT`); §3.1 Lemmas R1–R4 reach **$\Delta \ge 9$**; and the critique + §3.1 now eliminate **$|U| = 5$ analytically for ALL $\Delta \ge 6$** and tighten the **$K_3$-killer to $\Delta \ge 7$**! Thus the *entire* infinite spectrum $\Delta \in \mathbb{N}_{\ge 1}$ collapses to $|U| \le 3$ at $\Delta = 8$ (realistically SAT-free!) plus $|U| \le 4$ (non-$K_3$) at $\Delta = 7$ and $|U| \le 4$ at $\Delta = 6$.
- **Key Obstacle:** Closing $\Delta = 6$ (where $G_3^{(2)} = F_{3, 2, 6}$ sits at $19$, just $1$ below $20$, and blind `ReducedWitness` SAT at `r0 = 8, 9` hits peak `cake_lpr` RSS) and $\Delta = 7$ (`1,518` canonical surviving tuples at $|U| = 4, |E(C_0)| \le 2$ without a $P_3$-killer).
- **Concrete First Step:** Attack the 5 remaining 5-vertex graphs at $|U| = 3$ + small-$n$ Turán $\mathrm{ex}(n, C_6)$ to reach $\Delta_0(3) = 8$ analytically; then run a tiny `/tmp` pilot testing **Tutte–Berge-restricted SAT on $|U| \le 4$** (exploiting $|U| = 5$ already done for $\Delta \ge 6$) vs. `(e1)+(e2) + CubeTree C&C` for $\Delta = 7$ and $\Delta = 6$.

### Rank #3 — Stronger Target S2: Universal Phase-Transition Theorem at $\Delta = 2k - 2$ ($2k^2 - 2k - 1$ via $F_{k, k-1, 2k-2}$) & Complete $(k - 1)$-Family Classification at $\Delta = 2k - 1$ *(Replaces Falsified v1 Rank #4 — Finding F10)*

- **Precise Statement (`unverified candidate`):** For every integer $k \ge 3$ and every finite simple $C_{2k}$-free (or $P_{2k + 2}$-free) graph $G$:
  1. *($\Delta = 2k - 2$ exact bound):* Determine whether $\Delta(G) \le 2k - 2$ implies
     $$\omega'_2(G) \le \mathbf{2k^2 - 2k - 1} = (2k - 1)(k - 1) + (k - 2),$$
     sharp via **$F_{k, k-1, 2k-2}$** ($A$ independent of size $k - 1$ complete to clique $W$ of size $2$ and independent $X$ of size $2k - 4$, plus $k - 2$ pendant leaves per vertex of $W$; $|V| = 5k - 7$, $|E| = \omega'_2 = 2k^2 - 2k - 1$, $C_{\ge 2k}$-free and $P_{2k + 2}$-free — see §1.4 and independent Python check in [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md), upgrading `RESULT_A_v2`'s $+1$ disproof to an unbounded $+\Omega(k)$ gap!).
  2. *($\Delta = 2k - 1$ phase-transition classification):* Prove $\Delta(G) \le 2k - 1 \implies \omega'_2(G) \le (2k - 1)k$ and determine whether the **$k - 1$ pairwise non-isomorphic families** $F_{k, 1, 2k-1}, F_{k, 2, 2k-1}, \dots, F_{k, k-1, 2k-1}$ (§1.4) exhaust all extremal strong-clique structures $H = G[S]$ at the phase transition.
- **Why Plausible (Data):** At $k = 3, \Delta = 4$, $2k^2 - 2k - 1 = 11$ matches certified `RESULT_B4_v2` (and $F_{3, 2, 4} = G_3$). At $k = 4, \Delta = 6$, [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md) + `check_F.out` independently confirm $F_{4, 3, 6}$ achieves $23 > 22 > 21$ (and $k = 5 \to 39$, $k = 6 \to 59$, $k = 7 \to 83$), while `1,200` random + structured searches at $k = 4, \Delta = 6$ (`LARGE_DELTA_OUTLINE_CRITIQUE.md §6.1`) peaked at exactly `23`.
- **Key Obstacle:** Proving the upper bound at $\Delta = 2k - 2$ (and ruling out an even denser construction for $k \ge 4$ with non-$2K_2$-free bridges) sits below the linear threshold where Tutte–Berge alone gives no slack.
- **Concrete First Step:** Formalize the full $(k - 1)$-member family $F_{k, a, \Delta}$ in Lean (Plan Item 4) certifying the $+(k - 2)$ disproof at $\Delta = 2k - 2$ and the $k - 1$ tied families at $\Delta = 2k - 1$; in parallel, run a tiny search at $k = 4, \Delta = 6$ and $k = 5, \Delta = 8$ probing whether any $C_{2k}$-free graph exceeds $2k^2 - 2k - 1$.

### Rank #4 — Stronger Target S3: General Bipartite $F$-Free Strong-Clique Dichotomy ($\nu^*(F)$ vs. $\omega'_2(G)$)

- **Precise Statement (`unverified candidate`):** For any fixed finite bipartite forbidden subgraph $F$ (beyond $C_{2k}$ and $P_\ell$ — e.g., $F = K_{s, t}$, theta graphs $\theta_{a, b, c}$, even subdivisions), determine the exact maximum strong-clique matching number $\nu^*(F)$ and classify when
  $$\omega'_2(G) \le \nu^*(F)\Delta - \binom{\nu^*(F)}{2}$$
  holds for all sufficiently large $\Delta$ whenever the hairy clique $H_{\nu^*(F), \Delta}$ is $F$-free.
- **Why Plausible (Data):** The Steps 2–7 Tutte–Berge + vertex-cover engine is completely modular in the matching-number bound $\mu(H) \le \nu^*(F)$ whenever $F$-freeness supplies a bipartite Step 5–6 obstruction. Strikingly, `LARGE_DELTA_OUTLINE_CRITIQUE.md §6.2` notes that **$K_{3, 3}$-free allows the $x_1$-special matching of size $6$**, giving $\nu^*(K_{3, 3}) \ge 6 > 5 = \nu^*(C_6)$ — a sharp structural separation between $K_{k, k}$-free and $C_{2k}$-free strong cliques!
- **Key Obstacle:** Determining exact $\nu^*(F)$ for each bipartite $F$ (requiring an analogue of CCKP Lemma 4.3 per class) and identifying when $K_{s, t}$-like constructions beat hairy $K_{\nu^*(F)}$ (analogous to $K_{k-2, \Delta}$ beating hairy $K_{k-1}$ for $K_k$-minor-free graphs in `1905.06031`).
- **Concrete First Step:** After Target S1's engine is mature, compute exact $\nu^*(K_{3, 3})$ and $\nu^*(\theta_{2, 2, 2})$ via tiny Python enumeration on $2m$-vertex strong-clique matchings (`m ≤ 8`).

### Rank #5 — Asymmetric Bipartite $C_{2k}$-Free Strong Cliques *(v1 Rank #5(1), Fixed Construction — Finding F11)*

- **Precise Statement (`unverified candidate`):** For every integer $k \ge 3$ and every bipartite $C_{2k}$-free graph $G = (A \sqcup B, E)$ with $\Delta_A := \max_{a \in A} \deg_G(a)$ and $\Delta_B := \max_{b \in B} \deg_G(b)$ satisfying $\Delta_A \ge \Delta_B \ge k$,
  $$\omega'_2(G) \le (k - 1)\Delta_A + \Delta_B - (k - 1),$$
  **sharp via $K_{k - 1, \Delta_A}$ (with $k - 1$ vertices in $A$ and $\Delta_A$ vertices in $B$) plus $\Delta_B - (k - 1)$ pendant edges attached at one vertex $b_0 \in B$** (each pendant going into a new degree-1 vertex of $A$, giving $\max_{a \in A} \deg = \Delta_A$, $\max_{b \in B} \deg = \Delta_B$, $C_{2k}$-free since the 2-core has only $k - 1$ vertices in $A$, all $(k - 1)\Delta_A + \Delta_B - (k - 1)$ edges in one strong clique — correcting v1's reversed construction!).
- **Why Plausible (Data):** CCKP's existing proof of Theorem 1.3 ([Main_2020_3_22.tex:389–452](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex#L389-L452), via König–Egerváry $\tau(H) \le k$) already handles every case except $Z \subseteq A$ with $\max_{a \in A} \deg_H(a) < \Delta_A$, which is straightforward for large $\Delta_A$.
- **Key Obstacle:** Low breakthrough ceiling relative to Ranks #1–#3; closing the remaining $Z \subseteq A, \max_{a \in A} \deg_H(a) < \Delta_A$ subcase uniformly down to $\Delta_A \ge \Delta_B \ge k$ is a neat short companion note.
- **Concrete First Step:** Write the 1-page adaptation of `Main_2020_3_22.tex:389–452` checking the exact $\Delta_B$ threshold where the $Z \subseteq A$ subcase closes.

### Rank #6 — Sharper Asymptotic $\chi'_s(G)$ Constant for $C_{2k}$-Free Graphs via Local Strong-Clique Sparsity *(v1 Rank #6, Deferred)*

- **Precise Statement (`unverified candidate`):** For fixed $k \ge 3$ and $C_{2k}$-free graphs $G$ of large maximum degree $\Delta$, determine whether the exact linear strong-clique bound $\omega'_2(G) \le (2k - 1)(\Delta - k + 1)$ (combined with local edge-neighborhood sparsity in $L(G)^2$) improves the asymptotic strong chromatic index constant below Bi–Bradshaw–Dhawan–Xu (2026)'s $\chi'_s(G) \le (1 + o(1))\Delta^2 / \ln \Delta$ (for $K_{t,t}$-free graphs) toward $\chi'_s(G) \le (c_k + o(1))\Delta^2 / \ln \Delta$ with $c_k < 1$ (note: high-girth random $\Delta$-regular graphs are $C_{2k}$-free and force $\chi'_s(G) = \Omega(\Delta^2 / \ln \Delta)$, so linear $\chi'_s = O_k(\Delta)$ is **false**!).
- **Why Plausible (Data):** $L(G)^2$ is $K_{(2k-1)\Delta - O(k^2)}$-free and $C_{2k}$-freeness restricts dense bipartite configurations inside $N_{L(G)^2}(e)$.
- **Key Obstacle:** Strong cliques only bound $\omega(L(G)^2) = O_k(\Delta)$, whereas lowering $c_k < 1$ requires bounding average edge density inside neighborhoods of $L(G)^2$ (probabilistic nibble / local-density tools orthogonal to this project's toolkit; defer).
- **Concrete First Step:** Compute the sharp local edge density $\max_e |E(L(G)^2[N(e)])|$ for $C_6$-free graphs of degree $\Delta$ and check what constant Molloy / Alon–Krivelevich–Sudakov / Hurley–Pirot yield.

---

### 6.1 Top-Ranked Target (Rank #1 / S1): Single Most Promising Concrete First Step & Tiny Test Computation *(Critique §6.4)*

- **Single Most Promising Concrete First Step:**
  Prove the **Linear Cycle-or-Path-Cover Dichotomy on $(2k - 1)$-vertex graphs $G[U]$** that breaks the $\Theta(k^2)$ single-tree bottleneck of Step 6B:
  > Given any $(2k - 1)$-vertex graph $G[U]$ with $m_G \ge 1$ and slack $\sum_{v \in U} e_v \le m_G - 1$, let $B := \{v \in U : e_v > 4k\}$ (by Markov's inequality, $|B| < \frac{m_G}{4k}$, so $F := \overline{G[U]}[U \setminus B]$ retains $|E(F)| > \frac{1}{2} m_G$ edges!). Prove that EITHER:
  > 1. $F$ contains an **exact $k$-cycle $C_k$** (immediately closed greedily by $k$ distinct vertices in $I$ once $\Delta \ge 8k$), OR
  > 2. $G[U]$ contains **one Hamiltonian $u$-$v$ path** (for a non-edge $uv \in E(F)$, closed by $1$ vertex of $I$) **or two vertex-disjoint paths covering $2k - 2$ vertices** whose two bridging endpoint pairs are non-edges in $E(F)$ (generalizing `P3+u`, `2K2`, $K_{2k-2} \sqcup \{v_0\}$, and $K_{k-1} \sqcup K_k$ uniformly, closed by $2$ vertices of $I$ once $\Delta \ge 8k$)!
  *(In parallel, as a 1-day quick win validating S1's $P_\ell$-free half, write the 1-page proof combining CvBKP's 15-line greedy path cover `strongclique_subm.tex:582–624` with Steps 4–7 to settle CvB Thesis Conj. 4.1.8 for $P_\ell$-free graphs at $\Delta = O(\ell^2)$.)*
- **Tiny Computation to Test It (`< 60 s`, `run_low_d5.sh 250`, scratch `/tmp/`):**
  Enumerate **all `1,044` non-isomorphic graphs $G[U]$ on $2k - 1 = 7$ vertices ($k = 4$)** with $m_G \ge 1$, and test every graph against an explicit structural + slack check:
  1. For each graph $G[U]$ (with $m_G \ge 1$), check directly whether $G[U]$ satisfies at least one of the three **purely structural linear-$k$ patterns** on $U$:
     - **(P1)** $\overline{G[U]}$ contains a $C_4$ (greedy 4-vertex $I$-closure);
     - **(P2)** $G[U]$ has a Hamiltonian $u$-$v$ path for some non-edge $uv$ (1-vertex $I$-closure);
     - **(P3)** $G[U]$ has two vertex-disjoint paths $(Q_1, Q_2)$ with $|V(Q_1)| + |V(Q_2)| = 6$ (types `5+1`, `4+2`, `3+3`) whose endpoints $(a_1, b_1)$ and $(a_2, b_2)$ form two non-edges $a_1 a_2, b_1 b_2 \notin E(G[U])$ (2-vertex $I$-closure).
  2. Next, add adversarial slack vectors $e$ (sampling/LP-maximizing the worst-case $\sum e_v \le m_G - 1$ over the `1,044` graphs) to measure the **exact minimum $\Delta$** at which `(P1) + (P2) + (P3)` refutes all `1,044` graphs (comparing directly against Step 6B's $\Delta_0^{\mathrm{quad}}(4) = 33$!).
  3. **Pass/fail signal:** If **0** (or only 1–3 explicit, easy-to-classify) of the `1,044` graphs survive `(P1)+(P2)+(P3)` at $\Delta \le 14$–$16$, the exact surviving graphs reveal the precise theorem statement of the general-$k$ Linear Dichotomy (e.g., whether 3-path covers or $P_4$-weak are ever needed for $k \ge 4$)!

---

## 7. PLAN OF ATTACK (Updated per Critique §5.2)

An ordered list of the **next 5 concrete work items** (mixing paper, tiny computation, Lean, and targeted SAT only where strictly needed), respecting box constraints and dependency order:

1. **Item 1 (Lean Build & Independent Verification — Already Planned): Execute `cckp43/PLAN.md` to certify Corrected CCKP Lemma 4.3 for ALL $k \ge 3$.**
   - *Type:* Lean 4 (`Hydrogen` build $\to$ fresh independent `Neon` verify).
   - *Scope:* Build the 7 self-contained modules (`~1,925` LOC after L7 `~100` adjustment) in `STRC6/cckp43/src/CCKP43/` directly from [CORRECTED_PROOF_v2.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md) and [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md), exporting `cckp_lemma43_mathlib`, `cckp_lemma43_fin`, and `cckp_lemma43_subgraph` with zero external TCB.
   - *Exit gate:* Fresh `VERIFY.md` `PASS` (all 20 theorems type-checked in `AuditTypes.lean`, `S1–S5`, `T1–T6`, axioms $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$).

2. **Item 2 (Focused Analytical & Tiny-Compute Push — Can Run in Parallel with Item 1): Push $k = 3$ to $\Delta_0(3) = 8$, Test the §6.1 Linear Dichotomy at $k = 4$, and Draft the 1-Page $P_\ell$-Free $O(\ell^2)$ Bonus.**
   - *Type:* Paper + tiny Python (`< 2 min` via `run_low_d5.sh 250` in `/tmp/`).
   - *Context:* Independent paper/Python audit of $\Delta_0^{\mathrm{quad}}(k)$, Lemmas R1–R4 (including the sharpened $K_3$-killer at $\Delta \ge 7$ and $|U| = 5$ closure at $\Delta \ge 6$), Target Corollary 1B′ (uniqueness & linear-gap stability), and the disproof of v1 Rank #4 via $F_{k, k-1, 2k-2}$ is already complete ([LARGE_DELTA_OUTLINE_CRITIQUE.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md), [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md)).
   - *Scope:* Redirect Item 2's effort to three high-leverage analytical/probe tasks:
     (a) Close **$\Delta_0(3) = 8$ analytically** (extend Lemma R3 to $K_5 - P_3$ and the four 7-edge 5-vertex graphs at $|U| = 3$, plus exact small-$n$ Turán $\mathrm{ex}(7, C_6) = 13$, $\mathrm{ex}(9, C_6) \le 20$, $\mathrm{ex}(11, C_6) \le 27$ with multi-component superadditivity);
     (b) Execute the §6.1 `< 60 s` Python test over all **`1,044` non-isomorphic 7-vertex graphs ($k = 4$)** measuring the exact minimum $\Delta$ achieved by `(P1) + (P2) + (P3)` vs. $\Delta_0^{\mathrm{quad}}(4) = 33$ (driving Bolder Target Rank #1 / S1);
     (c) Write the 1-page proof combining CvBKP Thm. 20(i)'s 15-line greedy path cover with Steps 4–7 to settle CvB Thesis Conj. 4.1.8 for **$P_\ell$-free graphs at $\Delta = O(\ell^2)$** (zero Lemma 4.3, zero Tutte–Berge!).
   - *Exit gate:* Audited write-up deciding cleanly whether Item 3 targets $\Delta_0(3) = 11$, $9$, or $8$, plus pass/fail readout on the $k = 4$ Linear Dichotomy and $P_\ell$-free bonus.

3. **Item 3 (Lean Planner & Build — Direction #1 Core): Formalize Tutte–Berge + Steps 2–7 for BOTH $k = 3$ ($\Delta \ge \Delta_0(3)$) AND General $k \ge 3$ ($\Delta \ge \Delta_0^{\mathrm{quad}}(k)$) + Sharpness, Uniqueness & Linear-Gap Stability (and Optional $P_\ell$-Free Half).**
   - *Type:* Lean 4 (`Neon` plan checking Mathlib Tutte/matching API $\to$ `Hydrogen` build $\to$ fresh `Neon` verify).
   - *Scope:* Inspect Mathlib's Tutte 1-factor theorem / matching / connected-component API first (resolving W4). Strictly apply all v2 Lean-table specifications before coding: **F2** ($(q - 2)$-apex reduction + `matchingNumber_le` in L19), **F5** (decoupled L22, $I_0$-parameterized L23, new **L32b `k3_u4_accounting`**), **F6** (4-case algebraic hand proof for L30; symmetry-reduced + $c$-pruned or algebraic L37, zero naive kernel `decide`), **F3/F7–F9** (ambient `H : SimpleGraph V` in L18, multi-component superadditivity in L39, greedy prefix list in L24, exact `maxDegree = Δ` in L29). Import verified `CCKP43` and export pure-Mathlib theorems for:
     - $C_6$-free, $\Delta \ge 11$ (or $9 / 8$) $\implies \omega'_2(G) \le 5\Delta - 10$;
     - $C_{2k}$-free ($k \ge 3$), $\Delta \ge \frac{7k^2 - 13k + 6}{2} \implies \omega'_2(G) \le (2k - 1)(\Delta - k + 1)$;
     - **Folded Target Corollary 1B′ (`L28b`):** sharp linear-gap stability ($H \subseteq H_{k, \Delta}$ for $|S| \ge (2k - 2)\Delta + \frac{3k^2 - 7k + 6}{2}$) and exact uniqueness $H \cong H_{k, \Delta}$ for all $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1$;
     - Sharpness `hairyK_general_sharpness` (L29, exact `maxDegree = Δ`);
     - *(Optional parallel bonus)* Formalize the $P_\ell$-free $O(\ell^2)$ half of CvB Thesis Conj. 4.1.8 via CvBKP's 15-line path cover (zero Lemma 4.3 or Tutte–Berge dependency!).
   - *Exit gate:* Independent `VERIFY.md` `PASS`, zero external TCB, zero SAT/LRAT, pure Mathlib statements.

4. **Item 4 (Lightweight Companion Formalization — Completes Small $\Delta \le 5$ & Certifies Full $F_{k, a, \Delta}$ Family): Certify $C_6$-Free $\Delta \in \{1, 2, 3\}$ Exact Bounds ($\max \omega'_2 = 1, 5, 8$) and the Entire $(k - 1)$-Member Family $F_{k, a, \Delta}$ ($1 \le a \le k - 1$).**
   - *Type:* Lean 4 (pure kernel, zero external SAT/LRAT; ~`400–650` LOC).
   - *Scope:* Certify $\Delta \le 2 \implies \omega'_2 \le 5$ ($C_5$), $\Delta \le 3 \implies \omega'_2 \le 8$ (plus the 7-vertex non-$2K_2$-free witness proving strict separation $8 > 7$), and the **entire $(k - 1)$-member $C_{\ge 2k}$-free, $P_{2k+2}$-free family $F_{k, a, \Delta}$** ($1 \le a \le k - 1$, $\Delta \ge 2k - 2$, Finding F10): simultaneously certifying (i) the **unbounded $+(k - 2)$ disproof** $F_{k, k-1, 2k-2}$ achieving $2k^2 - 2k - 1$ at $\Delta = 2k - 2$ (for both $C_{2k}$-free and $P_{2k+2}$-free!), and (ii) all **$k - 1$ pairwise non-isomorphic extremal strong-clique families** tying hairy $K_{2k-1}$ at $(2k - 1)k$ when $\Delta = 2k - 1$ (including $G_3^{(1)} = F_{3, 2, 5}$ at $k = 3, \Delta = 5$)! Together with `RESULT_B4_v2`, `RESULT_D5_v2`, and Item 3, this settles **every $\Delta \in \{1, 2, 3, 4, 5\} \cup [\Delta_0(3), \infty)$**!
   - *Exit gate:* Independent `VERIFY.md` `PASS` + targeted prior-work check on $\Delta = 3 \implies \max \omega'_2 = 8$ and $F_{k, k-1, 2k-2}$.

5. **Item 5 (Closing the Final $C_6$-Free Finite Gap $\Delta \in \{6, 7\}$ [or $\{6, 7, 8\}$] — Targeted Tutte–Berge-Restricted SAT Pilot):**
   - *Type:* Paper + tiny SAT/CEGAR pilot in `/tmp` (strictly respecting `W=29` and `nextwatch`, ONLY after Items 2–3 fix the exact $\Delta_0(3)$!).
   - *Context:* Because $|U| = 5$ at $k = 3$ is already eliminated analytically for **all $\Delta \ge 6$** (§3.1 Lemma R1) and $C_0 = K_3$ at $|U| = 4$ is already eliminated for **all $\Delta \ge 7$** (§3.1 Lemma R2), the SAT pilot can skip $|U| = 5$ entirely!
   - *Scope:*
     (a) Design and run a tiny `< 15 min` `/tmp` pilot comparing **Tutte–Berge-restricted SAT on $|U| \le 4$** (non-$K_3$ at $\Delta = 7$; all $|U| \le 4$ at $\Delta = 6$) vs. the `(e1) + (e2) + CubeTree C&C` `ReducedWitness` pilot from [NEXT_STRC6.md §B.3](file:///workspace/research/STRC6/NEXT_STRC6.md#L140-L149);
     (b) Apply hard Go/No-Go RSS/time gates before committing to any full certified batch — if GO, complete the **entire $C_6$-free theorem for ALL $\Delta \ge 1$** (Bolder Target Rank #2)!

