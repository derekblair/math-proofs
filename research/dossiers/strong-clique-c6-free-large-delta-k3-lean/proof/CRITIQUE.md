# Adversarial Critique: $k = 3$, $\Delta \ge 11$ Large-$\Delta$ Proof (`PROOF_1A.md`) and Lean 4 Plan (`PLAN.md`)

- **Date:** 2026-11-29 (PST)
- **Reviewer:** Fresh independent adversarial critique session (`LDCRIT`)
- **Audited Artifacts:**
  - `/workspace/research/STRC6/ld3/PROOF_1A.md` (sha256 checked below)
  - `/workspace/research/STRC6/ld3/PLAN.md` (sha256 checked below)
- **Reference Context Checked:** `LARGE_DELTA_OUTLINE_v2.md`, `LARGE_DELTA_OUTLINE_CRITIQUE.md`, `LARGE_DELTA_OUTLINE_v2_CHECK.md`, `D2B_AUDIT.md` (§1.8–1.9), verified `CCKP43` (`STRC6/cckp43/src/CCKP43/*.lean`), and pinned Mathlib (`/workspace/conjectures/formal-conjectures/.lake/packages/mathlib`).
- **Status:** COMPLETE.

---

## 0. Audit Progress Log

- [x] Read `PROOF_1A.md` (535 lines) and `PLAN.md` (876 lines) in full.
- [x] Cross-check input hashes and background references (`D2B_AUDIT.md`, `LARGE_DELTA_OUTLINE*`, `CCKP43`).
- [x] Line-by-line mathematical audit of `PROOF_1A.md` (§1–§8) + adversarial Python verification in `/tmp/ldcrit/`.
- [x] Sharpness and small-$\Delta$ sanity verification ($H_{3,\Delta}$, $G_3$, $F_{3,2,4}$, $F_{3,2,5}$).
- [x] Line-by-line Lean plan & Mathlib/CCKP43 API verification of `PLAN.md` (§1–§7).
- [x] Final findings summary (`BLOCKING` / `MAJOR` / `MINOR`), concrete fixes, and verdict.

---

## 1. Input Checksums & Background Cross-Check

Verified locally (`sha256sum -c` inside `/workspace/research/STRC6/ld3/`):
- `PROOF_1A.md`: `OK` (`30d84c3bbb5075c3251b35afabf8da5dff1c732b74394d0513db929521b04261`)
- `PLAN.md`: `OK` (`79c2cdaa3f8d555a0c78de53cd249908113ec85e8a91c606cec492777c5d455b`)

Verified prerequisites:
- `CCKP43` (PR #188) at `/workspace/research/STRC6/cckp43/src/CCKP43/*.lean` is independently verified (`cckp43/VERIFY.md`: 7/7 modules clean, axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`). All cited declarations (`StrongAdj`, `IsStrongCliqueSet`, `IsMatchingSet`, `strongAdj_iff_lineGraph_edist_le_two`, `isMatchingSet_of_subgraph_isMatching`, `MVerts`, `exists_subgraph_isMatching_of_isMatchingSet`, `list_to_isCycle`, `isCycle_exists_two_adj`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`) exist at the exact file and line numbers listed in `PLAN.md §3.2`.
- `LARGE_DELTA_OUTLINE_CRITIQUE.md` findings **F2** (`(q-2)`-apex Tutte–Berge), **F5** ($r_x^{C_0}$-safe $|U|=4$ accounting + arbitrary-$I_0$ Step 5 + decoupled Step 4), **F6** (dropping unfeasible 205,184-tuple `Fin 5` kernel `decide`), and **F7** (ambient spanning subgraph $H$ on $V$) are all substantively addressed in `PROOF_1A.md` and `PLAN.md`.

---

## 2. Line-by-Line Mathematical Audit of `PROOF_1A.md` (§1–§8)

Independent Python brute-force & adversarial test suite: `/tmp/ldcrit/verify_proof1a.py` (executed with `ulimit -v 512000; timeout 180 nice -n 19 python3`, runtime ~3 s, 0 failures).

### 2.1 Section 1: Definitions, Statement, and Sharpness (§1.1–§1.3, lines 20–74)
- **Definitions (§1.1):** All definitions match Mathlib (`SimpleGraph.maxDegree`, `Walk.IsCycle` length 6 with chords allowed, `lineGraph.edist ≤ 2` via verified `CCKP43.strongAdj_iff_lineGraph_edist_le_two`, ambient spanning subgraph $H = (V, S)$ on $V$, `IsMatchingSet` ↔ `Subgraph.IsMatching`, odd components $o(F-U)$ and $t_C = \lfloor |V(C)|/2 \rfloor$).
- **Empty graph edge case ($V = \emptyset$):** Handled cleanly both directly ($|S| = 0 \le 45 \le 5\Delta - 10$) and through the main proof ($q = 0 \implies U = \emptyset \implies |U| = 0$, Theorem 5.5).
- **Sharpness & Small-$\Delta$ Sanity (§1.3 + Brief Item 2):**
  - **Hairy $K_5$ ($H_{3, \Delta}$):** Verified for $\Delta \in \{4, 5, 6, 10, 11, 12, 15, 20\}$: $|V| = 5(\Delta - 3)$, exact $\Delta(H_{3, \Delta}) = \Delta$, all $|E| = 5\Delta - 10$ edges form a single strong clique (`H_{3,11}`: 40 vertices, 45 edges), and only the 5 core vertices have degree $\ge 2$, forcing every simple cycle to have length $\le 5 < 6$ ($C_6$-free; also checked by exact cycle DFS for $\Delta \le 6$).
  - **Small-$\Delta$ Counterexamples $G_3$ / $F_{3,2,4}$ at $\Delta = 4$:** Independently built and verified both explicit $G_3$ ($K_4 - uv$ plus two twins on $\{u,v\}$ and leaves on the other two vertices) and $F_{3,2,4}$: $|V| = 8$, exact $\Delta = 4$, exhaustive cycle DFS confirms $C_6, C_7, C_8$-free (longest cycle is $C_5$), and all $11$ edges form a single strong clique, strictly exceeding $5\Delta - 10 = 10$ by $+1$. Also checked $F_{3,2,5}$ at $\Delta = 5$ ($|V|=11$, $\Delta=5$, $C_6$-free, strong clique of size $15 = 5(5) - 10$, tying $H_{3,5}$). Completely consistent with the $\Delta \ge 11$ hypothesis.
  - **Minor observation [M-P1]:** `PROOF_1A.md §1.3` covers $H_{3,\Delta}$ cleanly but does not mention $G_3 / F_3$ at $\Delta = 4$ (non-blocking; purely informational since `PROOF_1A.md` proves $\Delta \ge 11$).

### 2.2 Section 2: Step 1 — Matching Number Bound $\mu(H) \le 5$ (lines 77–83)
- **Audit:** **SOUND.** Every matching $M \subseteq E(H) = S$ is a matching of $G$ contained in the strong clique $S$, so verified `CCKP43.cckp_lemma43_card_le` at $k = 3$ directly gives $|M| \le 5$, hence $\mu(H) \le 5$ (the set of matchings is nonempty since $\emptyset$ is a matching).

### 2.3 Section 3: Step 2 — Tutte–Berge Derived from `SimpleGraph.tutte` (lines 86–163)
- **Prop. 3.1 & Lemma 3.2 (§3.1):** Partition of $W \setminus U$ into connected components gives $|W| = |U| + 2\sum t_C + o(F - U)$ and parity $o(F-U) \equiv |U| \pmod 2$ when $2 \mid |W|$. Partitioning any matching $M$ into $M_U$ (injects into $U$) and $M_C$ ($2|M_C| \le |V(C)| \implies |M_C| \le t_C$) gives $|M| \le |U| + \sum t_C$ and $2|M| + o(H-U) \le |V| + |U|$. **SOUND.**
- **Theorem 3.3 (§3.2, $(q-2)$-apex reduction):** Checked all three exhaustive cases of $q := |V| - 2\mu(H) \ge 0$:
  - $q = 0$: 1-factor covers every component internally, so $o(H - \emptyset) = 0$; works including $V = \emptyset$.
  - $q = 1$: odd $|V| \implies o(H) \ge 1$; Lemma 3.2 gives $o(H) \le 1$; hence $o(H) = 1$, equality at $U = \emptyset$.
  - $q \ge 2$: $H' = H \vee K_{q-2}$ (works verbatim at $q = 2$ where $A = \emptyset$!). Checked: (1) $|V'| = 2(|V| - \mu(H) - 1)$ even (no $\mathbb{N}$ underflow since $|V| \ge 2\mu(H) + 2 > \mu(H) + 1$); (2) no 1-factor — even if $M'$ uses apex-to-apex edges $M'_A$, $|M'_{VA}| \le |A| = q - 2$ still forces $2|M'_V| \ge |V| - (q - 2) = 2\mu(H) + 2$, contradiction; (3) `SimpleGraph.tutte` gives $S' \subseteq V'$ with $o(H' - S') > |S'|$, parity bumps this to $o(H' - S') \ge |S'| + 2 \ge 2$; any $a_0 \in A \setminus S'$ makes $H' - S'$ connected ($\le 1$ odd component $< 2$), forcing $A \subseteq S'$; (4) $U = S' \cap V$ yields $H' - S' \cong H - U$ and $o(H - U) \ge |U| + q$, matching Lemma 3.2.
- **Exhaustive Python check:** All `1,100` labeled simple graphs on $n \in \{0,1,2,3,4,5\}$ plus `200` random graphs on $n = 6$ (covering $q \in \{0..6\}$, empty graph, isolated vertices, disconnected graphs): `0` failures in Prop. 3.1, Lemma 3.2, no-1-factor, parity jump, $A \subseteq S'$ for EVERY Tutte violator, and exact Tutte–Berge equality for extracted $U$. **SOUND.**

### 2.4 Section 4: Common Structural Tools (lines 166–222)
- **Lemma 4.1 (`K33_contains_C6`):** 6 distinct vertices $(x_1, y_1, x_2, y_2, x_3, y_3)$, all 6 edges present. **SOUND.**
- **Lemma 4.2 (`P3_weak_C6`):** Picks $x_1 \in S_a \cap S_b \cap S_c$, $x_2 \in (S_c \cap S_b) \setminus \{x_1\}$, $x_3 \in (S_c \cap S_a) \setminus \{x_1, x_2\}$; cycle $(a, x_1, b, x_2, c, x_3, a)$ has 6 pairwise distinct vertices (since $a,b,c \in U$ distinct, $x_1,x_2,x_3 \in I = V \setminus U$ distinct) and all 6 edges in $G$. **SOUND.**
- **Lemma 4.3 (Step 5 on arbitrary $I_0$):** Verified $A = N_u^0 \setminus S_v^0, B = N_v^0 \setminus S_u^0$ are disjoint (via $N_x^0 \subseteq S_x^0$), disjoint from $\{u,v\} \subseteq U$, and complete bipartite in $G$ (subtracting $S_v^0, S_u^0$ properly absorbs all non-$H$ $G$-edges between $U$ and $I_0$). Note: $H$-independence of $I_0$ is not even needed in the proof (`PLAN.md:447` correctly drops it). $|A|, |B| \ge 2$ gives $C_6 = (u, a_1, b_1, v, b_2, a_2, u)$; hence $\min(|A|, |B|) \le 1$ and $\min(|N_u^0|, |N_v^0|) \le |S_u^0 \cap S_v^0| + 1$. **SOUND.**
- **Prop. 4.4:** Inclusion-exclusion on $S_c \cap S_a$ and $S_c \cap S_b$ inside $S_c$. **SOUND.**

### 2.5 Section 5: Cases $|U| \in \{0, 1, 2, 3\}$ (lines 225–306)
- **Lemma 5.1 (KST double counting):** Looplessness ensures $N_F(T) \cap T = \emptyset$, so $|N_F(T)| \ge 3$ triggers Lemma 4.1. Double counting gives $\sum_v \binom{\deg_F(v)}{3} \le 2\binom{n}{3}$. Works at $n = 0$. **SOUND.**
- **Prop. 5.2 (tangent lines):** $10x \le \binom{x}{3} + 40$ (equality at $x=5,6$; step $\binom{x}{2} \ge 15 \ge 10$ for $x \ge 6$) and $15x \le \binom{x}{3} + 70$ (equality at $x=6,7$; step $\binom{x}{2} \ge 21 \ge 15$ for $x \ge 7$). Checked for $x \in [0, 500]$. **SOUND.**
- **Lemma 5.3 & 5.4 & Theorem 5.5:** Exact values $h = (0, 3, 10, 17, 26, 36)$ (`⌊350/20⌋=17`, `⌊528/20⌋=26`, `⌊1100/30⌋=36`), monotone and superadditive on $a + b \le 5$ (all 6 nontrivial pairs verified). Thresholds $|U|=0,1,2,3$ give $\Delta \ge 10, 9, 9, 10$ respectively, all $\le 11$. **SOUND.**

### 2.6 Section 6: Case $|U| = 4$ (lines 309–381)
- **Subcase 4.0 ($\sum t_C = 0$):** $|E(H - U)| = 0 \implies |E(H)| \le 4\Delta \le 5\Delta - 10$ for $\Delta \ge 10$. **SOUND.**
- **Subcase 4.1 ($\sum t_C = 1$), Lemma 6.1 ($r_x^{C_0}$-safe accounting):**
  - Re-derived every identity by hand: $r_x^{C_0}$ appears in both $c_x$ and $e_x$, making $|N_x^0| + d_x + c_x + e_x = \Delta + r_x^{C_0} \ge \Delta$ (safe lower bound on $|N_x^0|$!), while $\deg_H(x) + d_x^{\mathrm{ex}} + e_x = \Delta$ is exact with no double-counting, yielding $|E(H)| + |E(G[U])| + m_{\mathrm{ex}} + e = 4\Delta + |E(C_0)|$.
  - Under $|E(H)| + 9 \ge 5\Delta$, $|E(C_0)| \le 3$, and $\Delta \ge 11$: $|E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) \le 12 - \Delta \le 1$, forcing $|E(G[U])| + e \le 1$ (note $|E(C_0)| \le 1$ is vacuously impossible since $3 - |E(C_0)| \ge 2 > 1$).
  - Checked on `5,000` random concrete graphs with arbitrary $r_x^{C_0}, r_x^{I_0}, E(G[U])\setminus E(H[U]), E(G[I_0]), E_G(C_0, I_0)$: `0` failures.
- **Lemma 6.2 & Theorem 6.3:** Both Subcase 4.1A ($|E(G[U])|=0, e \le 1 \implies |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge \Delta - 5 \ge 6 \ge 3$ for $\Delta \ge 11$) and Subcase 4.1B ($|E(G[U])|=1, e=0 \implies \max(1+c_3, c_1) + \max(1+c_3, c_2) \le c_3 + 6$ verified for all $4^3 = 64$ triples $\implies |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge \Delta - 7 \ge 4 \ge 3$ for $\Delta \ge 11$) cleanly force $K_{3,3} \supseteq C_6$. **SOUND.**

### 2.7 Section 7: Case $|U| = 5$ — Uniform Algebraic Proof (lines 384–512)
- **Lemma 7.1 (Step 4 accounting):** Re-derived by hand and checked on `5,000` random concrete graphs with arbitrary non-$H$ edges: $|S_x| + d_x \le \Delta$, $|N_x| + d_x + e_x = \Delta$, $|E(H)| + 10 + m_{\mathrm{ex}} + e = 5\Delta + m_G$, hence $m_G \ge 1$ and $e + 1 \le m_G$. **SOUND.**
- **Lemma 7.2 (Case 7A, $\Delta(\overline{G[U]}) \le 1$):** $2m_G \le 5 \implies m_G \le 2, e \le 1$. Non-edge $uv$ gives complete edges to $W = U \setminus \{u,v\}$ ($|W|=3$); $\le 1$ non-edge in $W$ gives path $p_1-p_2-p_3$; Step 5 gives $|S_u \cap S_v| \ge \Delta - 5 \ge 1$ ($\Delta \ge 6$), closing $C_6 = (u, p_1, p_2, p_3, v, z, u)$. **SOUND.**
- **Lemma 7.3 (`P3_weak_C6` trigger):** Checked all 3 bounds under $M_a + M_b + 3 \le \Delta + d_c$, $d_c \le 2$, $f(a) \le f(b)$, $\Delta \ge 7$:
  1. $|S_a \cap S_b \cap S_c| \ge 1$ directly from $\Delta + d_c \le |S_a \cap S_b \cap S_c| + M_a + M_b + 2$.
  2. $|S_c \cap S_b| \ge 2$ via $d_c \le f(c) \le M_a \implies M_b + 3 \le \Delta$.
  3. $|S_c \cap S_a| \ge 3$ via $2M_a + 3 \le \Delta + 2 \implies 2M_a + 1 \le \Delta$; at $\Delta \ge 7$, $2(M_a + 4) \le \Delta + 7 \le 2\Delta \implies M_a + 4 \le \Delta$. **SOUND.**
- **Lemma 7.4 (Neighborhood double-counting on $\overline{G[U]}$):** Re-derived $\sum_{x \in N} \bar{d}_x + |E_{\mathrm{out}}| = m_G + |E_{\mathrm{in}}| \ge m_G$ and verified $\sum_{x \in N} f(x) + e_c + 1 \le 4\bar{d}_c + \binom{4 - \bar{d}_c}{2}$ holds for ALL $c \in U$ (including $\bar{d}_c \in \{0,1\}$). **SOUND.**
- **Theorem 7.5 (Uniform Case 7B refutation):**
  - Checked every case of Subcase 7B.1 ($|B|=1$, $\bar{d}_c \in \{2,3,4\}$) and Subcase 7B.2 ($|B| \ge 2$: $m_G \le \binom{|B|}{2} + (5 - |B|) \le 2|B|$ for $|B| \in \{2,3,4,5\}$, forcing $|B|e_c \le m_G - 1 < 2|B| \implies e_c \le 1$, then all 9 `(dbar_c, f(c) ordering)` branches).
  - **Exhaustive Python verification across ALL `205,184` labeled `(G[U], e)` tuples** (`Case 7A: 100`, `7B.1: 1,510`, `7B.2: 203,574`), testing EVERY minimizer $c \in B$:
    - `0` failures in Lemma 7.2, Lemma 7.4, Subcase 7B.1, Subcase 7B.2, or Lemma 7.3 at $\Delta = 11$.
    - Actual observed $\max(M_a + M_b - d_c) = 7 \le 8$ (attained at $K_4 \sqcup \{4\}$, $e = (0,0,1,1,1)$, $c = 0$, $(M_a, M_b) = (3, 4)$), so this uniform choice even gives $\Delta \ge 10$!
    - Adversarial check confirmed choosing a non-minimizer $c \in B$ violates $M_a + M_b \le d_c + 8$ in `31,560` instances, showing minimality of $e_c$ over $B$ is genuinely load-bearing.
- **Section 8 Assembly:** Exhaustive split on $|U| \in \{0,1,2,3,4,5\}$. **PROOF_1A.md IS 100% MATHEMATICALLY SOUND (0 mathematical gaps).**

---

## 3. Audit of `PLAN.md` (In Progress — Incremental Findings)

### 3.1 Verified Mathlib & `CCKP43` Citations (`PLAN.md §3.1–§3.2`)
- **All 30+ Mathlib API rows in `PLAN.md §3.1`** (`Tutte.lean`, `Matching.lean`, `Connectivity/Finite.lean`, `Connectivity/Connected.lean`, `Subgraph.lean`, `Finite.lean`, `DegreeSum.lean`, `Maps.lean`, `Paths.lean`, `LineGraph.lean`, `Metric.lean`, `DoubleCounting.lean`, `Powerset.lean`, `Card.lean`, `Max.lean`, `Choose/Basic.lean`, `Fintype/Sum.lean`, `Set/Card.lean`) were checked directly against `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib/`: **every cited declaration exists at the exact cited `file:line`**.
- **All 7 `CCKP43` rows in `PLAN.md §3.2`** exist at the exact cited `file:line` in `/workspace/research/STRC6/cckp43/src/CCKP43/`.
- **Initial Plan Bugs Found (more module checks in progress):**
  1. **[MAJOR — Hygiene/Import Contradiction on `interval_cases`]** `PLAN.md` specifies `interval_cases` in `KST.lean` (`line 501`), `CaseU5_Algebra.lean` (`lines 736, 755`), and `§5` (`lines 839–840`), **yet `Mathlib.Tactic.IntervalCases` is NOT imported (directly or transitively) by ANY of the 10 modules** (verified via full transitive import trace in `/tmp/ldcrit/check_plan_mathlib.py`), AND the static hygiene gate regex at `PLAN.md:867` (`import Mathlib\.Tactic`) **forbids** importing `Mathlib.Tactic.IntervalCases`!
  2. **[MAJOR — Nonexistent Mathlib Lemma `Finset.sum_eq_one_iff`]** `PLAN.md:552` (`CaseU4.lean`) cites `Finset.sum_eq_one_iff` to extract the unique component `c₀` from `compHalfSum H U = 1`, **but `Finset.sum_eq_one_iff` does not exist in pinned Mathlib** (only `Finsupp.sum_eq_one_iff` in `Algebra/BigOperators/Finsupp/Basic.lean:309` exists).
  3. **[MAJOR — `DecidableRel` / `Fintype (G.neighborSet v)` Diamond & Doc/Signature Mismatch in `Main.lean` + Modules 5–8]** `PLAN.md:72` and Risk R1 (`line 851`) claim downstream modules take *"the instance-free hypothesis `hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ`"* — which is doubly inaccurate: (a) Modules 5–8 actually write `hdeg : ∀ v : V, G.degree v ≤ Δ`, and (b) NEITHER `G.degree v` nor `(G.neighborFinset v).card` is instance-free (both take `[Fintype (G.neighborSet v)]`, derived from `DecidableRel G.Adj`). Because `Main.lean`'s `c6free_strongClique_le` has a local `[DecidableRel G.Adj]` parameter in scope alongside `open scoped Classical`, `G.degree v` inside `c6free_strongClique_le` elaborates with the local `DecidableRel`, which is NOT definitionally equal to the `Classical.decRel` instance expected by `case_U_le_3`/`case_U_eq_4`/`case_U_eq_5`.
  4. **[MINOR — `c.toSimpleGraph` Reintroduces Risk R4's `[SetLike]` Double-Coercion]** `PLAN.md:291–292` carefully avoids `c`'s `[SetLike]` coercion in `compHalfSum`, yet `PLAN.md:330` (`card_edgeFinset_delGraph_eq_sum_components`) uses `c.toSimpleGraph.edgeFinset.card` whose vertex type is `↥c` (not `c.supp`), unnecessarily hitting Risk R4 (`Matching.lean:310`) and creating a `Fintype ↥c` vs `c.supp.ncard` conversion step in `KST.lean`.

### 3.2 Module-by-Module Audit: Modules 1–6 (`PLAN.md:199–607`)
- **Module 1 (`Defs.lean`, lines 199–272):**
  - Signatures (`IsC6Free`, `isC6Free_of_le`, `isC6Free_of_embedding`, `edgeInducedGraph`, `matchingNumber`, `exists_isPerfectMatching_iff_two_mul_matchingNumber`, `matchingNumber_le_five`) are faithful to `PROOF_1A.md §1–§2` and cleanly bridge `CCKP43` (`Claim46_Main.lean:654`, `Defs.lean:116,135,144`).
  - **[MINOR — `SimpleGraph.loopless` Field Application Bug]** `PLAN.md:226` writes `loopless := ⟨fun u h => G.loopless u (G.mem_edgeSet.mp (hS _ h))⟩`, which does not typecheck in Lean `v4.33.1` / Mathlib `0df444a3` because `SimpleGraph.loopless : Std.Irrefl Adj` (`Basic.lean:99`) is a structure, not a function. Must be `G.loopless.irrefl u (G.mem_edgeSet.mp (hS _ h))` (matching `CCKP43/Special.lean:206`).
  - Note on `exists_isPerfectMatching_iff_two_mul_matchingNumber` (`line 264`): `CCKP43.exists_subgraph_isMatching_of_isMatchingSet` (`CCKP43/Defs.lean:144`) returns `S.IsMatching ∧ S.edgeSet = M` without exposing `S.verts = MVerts M`, which is fine — `S.IsSpanning` still follows in 3 lines from `MVerts M = Finset.univ` via `S.edge_vert`.
- **Module 2 (`TutteBergeEasy.lean`, lines 276–334):**
  - `delGraph H U` matches Mathlib's `SimpleGraph.IsTutteViolator` (`Tutte.lean:37`) definitionally; `card_verts_eq_tutteBerge_decomp` and `matchingNumber_le_tutteBerge` are subtraction-free and faithful to `PROOF_1A.md §3.1`.
  - Redundant import: `Mathlib.Combinatorics.SimpleGraph.Tutte` at `line 278` is unused in `TutteBergeEasy.lean` (only needed in `TutteBerge.lean`).
  - `card_edgeFinset_delGraph_eq_sum_components` (`line 330`): replace `c.toSimpleGraph.edgeFinset.card` with `((delGraph H U).induce c.supp).edgeFinset.card` to avoid Risk R4's `[SetLike]` double-coercion `↥c` (noted above).
- **Module 3 (`TutteBerge.lean`, lines 338–402):**
  - Faithful to `PROOF_1A.md §3.2` (`apexJoin`, `apexJoin_no_perfectMatching`, `tutteViolator_apexJoin_apices_subset`, `delGraph_apexJoin_iso`, `oddCompCard_congr_iso`, `tutte_berge_exists`).
  - **[MINOR — `apexJoin` `symm`/`loopless` Proof Sketch]** `PLAN.md:355–356` writes `simp_all [H.symm, ne_comm]` and `simp_all [H.loopless]`, which will not simplify `Std.Symm` / `Std.Irrefl` records directly; use `H.adj_comm` (or `H.symm.symm`) and `H.loopless.irrefl`.
  - **[MINOR — Missing `delGraph H ∅ ≃g H` Bridge in `q = 0` Sketch]** `PLAN.md:391–393` applies `ConnectedComponent.even_card_of_isPerfectMatching` to `H` (on vertex type `V`) and concludes `oddCompCard H ∅ = 0` (which is on vertex type `((⊤ : H.Subgraph).deleteVerts ∅).verts`); add the 5-line trivial iso `delGraph_empty_iso : delGraph H ∅ ≃g H` + `oddCompCard_congr_iso` (or `Subgraph.coeDeleteVertsIso`).
- **Module 4 (`CommonC6.lean`, lines 406–466):**
  - All 6 declarations (`K33_contains_C6`, `P3_weak_C6`, `step5_bipartite_C6_common_nbrs`, `card_inter_tri_bound`, `card_edgeFinset_add_induce_eq`, `card_edgeFinset_le_sum_deg_add_del`) are type-sound and faithful to `PROOF_1A.md §4`.
  - **[MINOR — Mermaid DAG Missing Edge `TBEasy --> Common`]** The Mermaid DAG (`PLAN.md:88–122`) omits the edge `TBEasy --> Common`, even though Module 4 (`line 408`) imports `LD3.TutteBergeEasy` (for `delGraph` in `card_edgeFinset_add_induce_eq`). The dependency graph remains strictly acyclic in the stated build order `1 → 10`.
- **Module 5 (`KST.lean`, lines 470–524):**
  - All declarations (`kst_choose3_bound`, tangent lines, `hKST`, `c6free_card_edges_le_hKST`, `hKST_superadditive`, `hKST_mono`, `delGraph_edges_le_hKST`, `case_U_le_3`) are faithful to `PROOF_1A.md §5`.
  - Affected by the `interval_cases` hygiene/import bug (`line 501`) and `hdeg` `DecidableRel` note (`line 518`).
- **Module 6 (`CaseU4.lean`, lines 528–607):**
  - All 5 conclusions of `k3_u4_accounting` (`lines 558–580`), `u4_triple_inter_bound` (`lines 582–592`), and `case_U_eq_4` (`lines 595–605`) were verified line-by-line against `PROOF_1A.md §6`: exact match, subtraction-free, all `r_x^{C₀}` terms handled properly.
  - Affected by nonexistent `Finset.sum_eq_one_iff` (`line 552`, replace with 6-line helper) and `hdeg` `DecidableRel` note (`lines 559, 596`).

### 3.3 Module-by-Module Audit: Modules 7–10 (`PLAN.md:611–827`)
- **Module 7 (`CaseU5_Accounting.lean`, lines 611–690):**
  - All 5 declarations (`complDegIn`, `degIn_add_complDegIn`, `step4_u5_accounting`, `case_U5_compl_maxdeg_le_one`, `u5_p3weak_trigger`) are type-sound, subtraction-free, and faithful to `PROOF_1A.md §7.1–§7.3`.
  - Confirmed `complDegIn G U c` is definitionally equal to `(U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card` (`N.card` in Module 8).
- **Module 8 (`CaseU5_Algebra.lean`, lines 693–765):**
  - All 5 declarations (`exists_two_min_image`, `u5_compl_nbr_sum_bound`, `u5_subcase_B_card_one`, `u5_subcase_B_card_ge_two`, `case_U_eq_5`) are faithful to `PROOF_1A.md §7.3`. Risk R7's ordered-pair double-counting proof for `u5_compl_nbr_sum_bound` was checked subtraction-free and works cleanly (~35–70 LOC, avoiding `Sym2` edges).
  - **[MAJOR — Missing Cross-Module Dependency for `delGraph_edges_zero_of_compHalfSum_zero`]** `case_U_eq_5` (`lines 758–763`) takes `hTB : compHalfSum H U = 0` and must invoke `step4_u5_accounting` (`CaseU5_Accounting.lean:635`), which takes `hdel0 : (delGraph H U).edgeFinset.card = 0`. However, `delGraph_edges_zero_of_compHalfSum_zero` is placed in **`CaseU4.lean` (`line 540`)**, which `CaseU5_Algebra.lean` does **not** import (`line 695`; sibling DAG branch).
  - Also affected by the `interval_cases` hygiene/import bug (`lines 736, 755`).
- **Module 9 (`Main.lean`, lines 14–73, 769–782):**
  - All three headline theorem statements (`c6free_strongClique_le`, `c6free_strongClique_le_maxDegree`, `c6free_strongClique_le_fin`) are **100% pure Mathlib** (`SimpleGraph`, `Fintype`, `maxDegree`, `Walk.IsCycle`, `Walk.length`, `edgeSet`, `lineGraph.edist`, `Finset`, `Sym2`), exact, and non-vacuous.
  - Affected by the `DecidableRel` diamond between local `[DecidableRel G.Adj]` and `Classical.decRel` expected by Modules 5–8 (see `MAJOR-4` below); also `lines 780–781` pass `rfl` where hypotheses `h4 : U.card = 4` / `h5 : U.card = 5` should be passed (unless `rcases` with `rfl`, which does not work on `U.card`).
- **Module 10 (`Sanity.lean`, lines 785–827):**
  - **[MAJOR — Missing `DecidableRel (hairyK5Delta Δ).Adj` Instance]** `PLAN.md:791–816` neither opens `Classical` before `hairyK5Delta_sharp` / `hairyK5Delta11_concrete` nor declares a `DecidableRel (hairyK5Delta Δ).Adj` instance; hence `(hairyK5Delta Δ).maxDegree` (`Finite.lean:473`, which requires `[DecidableRel G.Adj]`) will not elaborate.
  - Minor polish on S4 (`lines 822–826`): `star3` is referenced without declaration, `P_3` (`q = 1`) is promised in the docstring but omitted from the code block, and `∃ U, U.card + compHalfSum star3 U = 1` does not force calling `tutte_berge_exists` unless paired with `matchingNumber star3 = 1`.

### 3.4 Audit of Module Size, Memory Budget, DAG, and Finite Checks (`PLAN.md §2, §5–§7`)
- **Transitive import footprint (checked via `/tmp/ldcrit/check_plan_mathlib.py`):** `LD3.Main` imports `1,636` transitive Mathlib modules — only **4 modules more** than verified `CCKP43.Claim46_Main` (`1,632` modules, which peaked at `226 MB` `peak_anon_shmem` at 735 LOC; `Claims44_45.lean` at 838 LOC peaked at `260 MB`). `Mathlib.Tactic.NormNum` is transitively imported; `Mathlib.Tactic.IntervalCases` is **not**.
- **LOC realism:** Every module sits comfortably below the `~600` LOC cap, though 4 medium modules (`TutteBergeEasy`, `TutteBerge`, `CaseU4`, `CaseU5_Algebra`) are slightly more realistically `250–450` LOC rather than `240–380` LOC (still `< 350 MB` peak anon memory and `< 10 s` compile time).
- **Finite case checks (`PLAN.md §5`):** Replacing the `205,184`-tuple `|U| = 5` reflection with the uniform algebraic proof in `CaseU5_Algebra.lean` eliminates all large kernel `decide` calls. Remaining tiny `ℕ` checks (`x ≤ 7` in KST tangent lines, 4 values of `|B|`, 3 values of `|N|`) are instant via `decide`/`omega`/`rcases`.
- **DAG:** Strictly acyclic in topological build order `1 → 10` once the two DAG fixes (`TBEasy --> Common` in the Mermaid chart and moving `delGraph_edges_zero_of_compHalfSum_zero` to `TutteBergeEasy.lean`) are applied.

---

## 4. Consolidated Findings Register (BLOCKING / MAJOR / MINOR) with Concrete Fixes

- **BLOCKING:** `0` (both `PROOF_1A.md`'s mathematics and `PLAN.md`'s architecture, Mathlib APIs, pure-Mathlib target statements, and memory/LOC envelope are sound).
- **MAJOR:** `5` (all in `PLAN.md` — concrete Lean compilation, hygiene-gate, or cross-module dependency errors if built verbatim).
- **MINOR:** `6` (5 in `PLAN.md`, 1 informational note in `PROOF_1A.md`).

### BLOCKING Findings
*None.*

### MAJOR Findings

1. **`[MAJOR-1]` Contradiction between `interval_cases` and imports / static hygiene gate (`PLAN.md:501, 736, 755, 839–840, 867`)**
   - **Problem:** `KST.lean` (`line 501`), `CaseU5_Algebra.lean` (`lines 736, 755`), and `§5` (`lines 839–840`) rely on `interval_cases`, but `Mathlib.Tactic.IntervalCases` is NOT imported (directly or transitively) by any module in `PLAN.md`, AND `PLAN.md:867`'s static hygiene regex (`import Mathlib\.Tactic`) forbids importing `Mathlib.Tactic.IntervalCases`.
   - **Concrete Fix:** Do **not** use `interval_cases` anywhere in `LD3` (preserving exact parity with `CCKP43`'s hygiene gate). Replace every planned `interval_cases` with a 1-line `omega` disjunction + `rcases` (e.g., `rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl` in `KST.lean`, `rcases (show N.card = 2 ∨ N.card = 3 ∨ N.card = 4 by omega) with hN2 | hN3 | hN4` in `CaseU5_Algebra.lean`, and `match x with | 0 | 1 | ... | 7 => decide | n + 8 => ...` in the KST tangent lines).

2. **`[MAJOR-2]` Missing cross-module dependency for `delGraph_edges_zero_of_compHalfSum_zero` (`PLAN.md:540, 695, 758–763`)**
   - **Problem:** `CaseU5_Algebra.lean`'s `case_U_eq_5` (`line 762`) receives `hTB : compHalfSum H U = 0` and must supply `hdel0 : (delGraph H U).edgeFinset.card = 0` to `step4_u5_accounting` (`CaseU5_Accounting.lean:635`). Yet `delGraph_edges_zero_of_compHalfSum_zero` is defined in `CaseU4.lean` (`line 540`), which neither `CaseU5_Accounting.lean` nor `CaseU5_Algebra.lean` imports.
   - **Concrete Fix:** Move `delGraph_edges_zero_of_compHalfSum_zero` (~12 LOC) from `CaseU4.lean` up into **`TutteBergeEasy.lean`** (right after `card_edgeFinset_delGraph_eq_sum_components`), making it available to both `CaseU4.lean` and `CaseU5_Algebra.lean` while keeping `CaseU4` and `CaseU5_*` parallel in the DAG.

3. **`[MAJOR-3]` Nonexistent Mathlib lemma `Finset.sum_eq_one_iff` (`PLAN.md:552`)**
   - **Problem:** `CaseU4.lean`'s proof sketch for `exists_unique_comp_of_compHalfSum_one` cites `Finset.sum_eq_one_iff`, which does not exist in pinned Mathlib (`0df444a3` only has `Finsupp.sum_eq_one_iff` at `Algebra/BigOperators/Finsupp/Basic.lean:309`).
   - **Concrete Fix:** Replace the citation with a 6-line private lemma `finset_sum_eq_one_exists {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ} (h : ∑ x ∈ s, f x = 1) : ∃ x₀ ∈ s, f x₀ = 1 ∧ ∀ x ∈ s, x ≠ x₀ → f x = 0` (contradiction via `Finset.sum_eq_zero` to pick `x₀ ∈ s` with `1 ≤ f x₀`, then `Finset.add_sum_erase`, `omega`, and `Finset.sum_eq_zero_iff`).

4. **`[MAJOR-4]` `DecidableRel` / `Fintype (G.neighborSet v)` diamond in `Main.lean` & doc/signature mismatch (`PLAN.md:26–40, 72, 518, 559, 596, 632, 759, 775, 851`)**
   - **Problem:** `PLAN.md:72` and Risk R1 (`line 851`) describe `(G.neighborFinset v).card ≤ Δ` as "instance-free", whereas (a) Modules 5–8 actually write `G.degree v ≤ Δ`, and (b) neither `G.degree v` nor `(G.neighborFinset v).card` is instance-free (both take `[Fintype (G.neighborSet v)]`, derived from `DecidableRel G.Adj`). In `Main.lean`, `c6free_strongClique_le` has a local `[DecidableRel G.Adj]` in scope, which takes higher priority than `Classical.propDecidable`, so `G.degree v` inside `c6free_strongClique_le` uses the local instance and will not unify definitionally with the `Classical`-elaborated `hdeg : ∀ v, G.degree v ≤ Δ` expected by `case_U_le_3`, `case_U_eq_4`, and `case_U_eq_5`.
   - **Concrete Fix:** In `Main.lean`, keep the three public headline theorems **outside** `open scoped Classical` (ensuring zero classical leakage into their types). Place the internal assembly inside a `section ClassicalAssembly; open scoped Classical` helper `private theorem c6free_strongClique_le_classical {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ} (hΔ : 11 ≤ Δ) (hdeg : ∀ v : V, Nat.card (G.neighborSet v) ≤ Δ) ...` (taking **no** `[DecidableRel G.Adj]`; inside it, convert `Nat.card (G.neighborSet v) ≤ Δ` to the Classical `G.degree v ≤ Δ` via `SimpleGraph.card_neighborSet_eq_degree` + `Nat.card_eq_fintype_card`). In `c6free_strongClique_le`, extract `∀ v, Nat.card (G.neighborSet v) ≤ Δ` from `hdeg : G.maxDegree ≤ Δ` via `SimpleGraph.degree_le_maxDegree`, `card_neighborSet_eq_degree`, and `Nat.card_eq_fintype_card`, then delegate to `c6free_strongClique_le_classical`. Update `PLAN.md:72, 851` to match.

5. **`[MAJOR-5]` Missing `DecidableRel (hairyK5Delta Δ).Adj` instance in `Sanity.lean` (`PLAN.md:791–816`)**
   - **Problem:** `Sanity.lean` opens neither `Classical` nor a computable `DecidableRel (hairyK5Delta Δ).Adj` instance before `hairyK5Delta_sharp` and `hairyK5Delta11_concrete`, so `(hairyK5Delta Δ).maxDegree` (`Finite.lean:473`) fails typeclass synthesis.
   - **Concrete Fix:** Define `hairyK5DeltaAdj (Δ : ℕ) (u v : Fin (5 * (Δ - 3))) : Bool` using arithmetic comparisons on `u.1, v.1`, define `(hairyK5Delta Δ).Adj u v := hairyK5DeltaAdj Δ u v = true`, and add `instance (Δ : ℕ) : DecidableRel (hairyK5Delta Δ).Adj := fun u v => inferInstanceAs (Decidable (hairyK5DeltaAdj Δ u v = true))`. This makes `(hairyK5Delta Δ).maxDegree` elaborate computably without `Classical` and lets `AuditTypes.lean` inspect `hairyK5Delta_sharp` without `open scoped Classical`.

### MINOR Findings

1. **`[MINOR-1]` `Std.Irrefl` / `Std.Symm` record access in `Defs.lean` & `TutteBerge.lean` (`PLAN.md:226, 355–356`):**
   - `G.loopless u ...` (`line 226`) fails because `SimpleGraph.loopless : Std.Irrefl Adj`; change to `G.loopless.irrefl u (G.mem_edgeSet.mp (hS _ h))`. Likewise in `apexJoin` (`lines 355–356`), replace `simp_all [H.symm, ne_comm]` / `simp_all [H.loopless]` with `H.adj_comm` (or `H.symm.symm`) and `H.loopless.irrefl`.
2. **`[MINOR-2]` Avoid `[SetLike]` double-coercion `c.toSimpleGraph` in `TutteBergeEasy.lean` (`PLAN.md:330`):**
   - Change `c.toSimpleGraph.edgeFinset.card` to `((delGraph H U).induce c.supp).edgeFinset.card` so `KST.lean` and `CaseU4.lean` never touch the `↥c` double coercion (`Matching.lean:310`, Risk R4) and directly equate `Fintype.card c.supp = c.supp.ncard`.
3. **`[MINOR-3]` Missing `delGraph_empty_iso` bridge in `TutteBerge.lean` `q = 0` sketch (`PLAN.md:391–393`):**
   - `ConnectedComponent.even_card_of_isPerfectMatching` proves `H.oddComponents.ncard = 0` on vertex type `V`, whereas `oddCompCard H ∅` is on `((⊤ : H.Subgraph).deleteVerts ∅).verts`. Add a 5-line `delGraph_empty_iso : delGraph H ∅ ≃g H` and apply `oddCompCard_congr_iso`.
4. **`[MINOR-4]` Plan consistency nits (`PLAN.md:88–122, 278, 780–781`):**
   - Add the missing `TBEasy --> Common` edge to the Mermaid DAG (`§2.2`); remove the unused `Mathlib.Combinatorics.SimpleGraph.Tutte` import from `TutteBergeEasy.lean` (`line 278`); replace `rfl` with `h4` / `h5` in `Main.lean` lines `780–781`.
5. **`[MINOR-5]` `Sanity.lean` S4 completeness & small-$\Delta$ counterexample (`PLAN.md:822–826`, `PROOF_1A.md §1.3`):**
   - Declare `star3` explicitly, prove `matchingNumber star3 = 1` (and add the promised `P₃` `q = 1` witness) so S4 genuinely invokes `tutte_berge_exists`. Optionally add a `Fin 8` `G₃` (`Δ = 4`, `C₆`-free, `|S| = 11 > 5*4 - 10 = 10`) sanity theorem in `Sanity.lean` (and a 2-line remark in `PROOF_1A.md §1.3`) documenting sharpness of the $\Delta$ threshold.
6. **`[MINOR-6]` LOC estimates for 4 medium modules (`PLAN.md:126–138`):**
   - Expect `TutteBergeEasy`, `TutteBerge`, `CaseU4`, and `CaseU5_Algebra` to land around `250–450` LOC each (slightly above `PLAN.md`'s `240–380`, still well below the `600` LOC cap and `< 350 MB` peak RAM).

---

Verdict: READY-AFTER-FIXES
