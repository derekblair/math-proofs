# Adversarial Review of `STRC6/cckp43/CORRECTED_PROOF.md`

- **Reviewed Document:** [CORRECTED_PROOF.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md) (783 lines)
- **Primary Source Checked Against:** [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex) (`lem:matching:path` lines 284–311; Section 4 lines 553–802)
- **Formalization Plan Checked Against:** [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md) (627 lines)
- **Method & Independence Discipline:** Fresh, independent adversarial paper-only audit (no Lean, no SAT, no external tools beyond two tiny Python verification scripts in `/tmp/cpr/` run via `run_low_d5.sh 100`). **Sections 1–3 below were written completely and committed to this file BEFORE reading `D2_AUDIT.md` or `D2B_AUDIT.md`**, as required by [BRIEF_CPR.md](file:///workspace/research/STRC6/BRIEF_CPR.md).

---

## 1. Statement Exactness, Hypothesis Minimality, $k = 2$ Counterexample, and Sharpness

### 1.1 Exactness and Fidelity of Definitions and Statements (`CORRECTED_PROOF.md:12–60`)

All core graph-theoretic definitions in §1.1 (`lines 16–44`) are mathematically exact, internally consistent, and faithful to both [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex) and Mathlib (`SimpleGraph`, `SimpleGraph.lineGraph`, `SimpleGraph.edist`, `SimpleGraph.Walk.IsCycle`):

- **Simple graph & cycles (`lines 16, 26`):** Chords are permitted in $C_{2k}$, matching CCKP `line 83` ("subgraph isomorphic to $F$") and Mathlib `Walk.IsCycle`. Simple paths are restricted to length $\ell \ge 1$; no step in the proof ever invokes a length-$0$ path (lengths used are $\ell \ge 1$ in $(x,M)$-paths, $2t-1 \ge 1$ in Lemma 2.2, $2k-2 \ge 4$ in Corollary 2.3, $2k-4 \ge 2$ in Claims 4.4(a)–(b), and $2k-5 \ge 1$ in Claims 4.5–4.6).
- **Strong adjacency and strong clique (`lines 18–21`):** $\operatorname{StrongAdj}_G(e_1, e_2)$ matches $\operatorname{dist}_{L(G)}(e_1, e_2) \le 2$ on $E(G)$, proved completely in Proposition 1.1 (`lines 152–163`).
- **Ordinary matching (`lines 22–25`):** Correctly distinguishes an ordinary matching (pairwise vertex-disjoint edges, i.e., pairwise distance $\ge 2$ in $L(G)$ for distinct edges) from an induced matching (distance $\ge 3$ in $L(G)$).
- **$(x, M)$-path (`lines 27–30`):** Conditions (P1)–(P3) match `Main_2020_3_22.tex:556–558` verbatim.
- **$x$-special matching (`lines 31–39`):** Coordinate-free conditions (S1)–(S4) are genuinely equivalent to CCKP's indexed definition (`Main_2020_3_22.tex:562–564`) for every $m \ge 1$ (checked all 9 edge-class types across $\{x_1, x_1'\} \sqcup A_x \sqcup A_x'$, including degenerate $m = 1, 2$).
- **Valid $x$-transversal (`lines 40–44`):** Restricting (T1) to $V(M \setminus \{xx'\}) \cap N_G(x)$ cleanly repairs Defect **L1** (`Main_2020_3_22.tex:641–643`), guaranteeing $\{x, x'\}$, $W$, and $W'$ are pairwise disjoint for every valid $x$-transversal $W$.
- **Positive and Contrapositive Theorem Statements (`lines 48–53`):** Both forms are exact and logically equivalent (the contrapositive reduces to the positive form by choosing any $2k$-element subset $M_0 \subseteq M$ when $|M| \ge 2k$).

### 1.2 Minimality and Sufficiency of Hypotheses (`lines 55–59`)

Every retained hypothesis is strictly necessary, and every omitted hypothesis is genuinely unnecessary:

| Hypothesis | Status | Independent Adversarial Verification |
|---|---|---|
| $k \ge 3$ | **Necessary & sufficient** | $k \le 1$ is vacuous/false (no $C_0, C_2$ in simple graphs); $k = 2$ is **false** (§1.3 below); $k \ge 3$ is proved in Steps 1–15. |
| Simple graph (no loops/parallel edges) | **Necessary** | Loops break $|V(M)| = 2|M|$ and $v' \neq v$; parallel edges are not distinct 2-element sets. |
| $M$ is an ordinary matching | **Necessary** | Star $K_{1,2k}$ is $C_{2k}$-free with $2k$ strongly adjacent edges (pairwise distance $1$ in $L(G)$). |
| $M$ is a strong clique | **Necessary** | Induced matching $2k\,K_2$ is $C_{2k}$-free with a matching of size $2k$. |
| $|M| = 2k$ (bound $|M| \le 2k - 1$) | **Necessary & tight** | Hairy $K_{2k-1}$ (§1.4 below) is $C_{2k}$-free with a strong-clique matching of size $2k - 1$ for every $k \ge 3$. |
| $M$ finite (but $V(G)$ arbitrary) | **Sufficient** | Only $V(M)$ (size $4k$) is inspected; finiteness of $V(G)$ is never used. |
| $\Delta(G)$, connectivity, maximality of $C$ or $M$, $E(H)$-minimality | **Omitted (unneeded)** | Never used in any step; $G[V(M)]$ automatically has diameter $\le 3$ inside a single component. |

### 1.3 Audit of the $k = 2$ Counterexample (`lines 65–82`)

The 8-vertex graph $G_0$ (`lines 69–72`, the $x_1$-special matching of size $4$ with 10 edges) is **verified valid** both by hand and by exhaustive BFS/cycle enumeration (`/tmp/cpr/adversarial_check.py`):
- $M_0 = \{01, 23, 45, 67\}$ is a matching of size $4 = 2 \cdot 2$.
- Every pair of edges in $M_0$ has $\operatorname{dist}_{L(G_0)}(e_1, e_2) \le 2$ (verified directly via line-graph BFS).
- Exhaustive cycle enumeration on $G_0$ confirms its exact cycle-length spectrum is $\{3, 5, 6\}$ — in particular, **zero $C_4$'s**.
- The human proof in `lines 77–80` (Case A: $x_1 \in V(C)$ fails because $N_{G_0}(x_i) \setminus \{x_1\} = \{x_i'\}$ are pairwise disjoint; Case B: $x_1 \notin V(C)$ leaves degree-1 leaves $x_2, x_3, x_4$ and only 3 vertices $\{x_2', x_3', x_4'\}$) is completely watertight.

### 1.4 Audit of the Sharpness Example for All $k \ge 3$ (`lines 84–96`)

The hairy $K_{2k-1}$ graph $H_k$ on $4k - 2$ vertices (`lines 88–94`) is **verified valid** for every $k \ge 3$:
- $M_k = \{a_i b_i : 1 \le i \le 2k - 1\}$ is a matching of size $2k - 1$, and $a_i a_j \in E(H_k)$ bridges $a_i b_i$ and $a_j b_j$ (so $M_k$, and in fact all of $E(H_k)$, is a strong clique).
- Every $b_i \in B$ has degree $1$, whereas every vertex on a simple cycle has at least $2$ distinct neighbors on the cycle; hence any cycle lies inside $A$ and has length $\le |A| = 2k - 1 < 2k$.
- Exhaustive cycle search in `/tmp/cpr/adversarial_check.py` independently confirmed $H_3$ ($10$ vertices) has no $C_6$ and $H_4$ ($14$ vertices) has no $C_8$, with all matching pairs at line-graph distance $2$.
- The parenthetical remark at `line 96` (attaching $\Delta - (2k - 2) \ge 1$ leaves to each vertex of $K_{2k-1}$ gives strong clique size $\binom{2k-1}{2} + (2k-1)(\Delta - (2k-2)) = (2k-1)\Delta - \binom{2k-1}{2}$ and matching number $2k-1$) is algebraically and combinatorially correct.

---

## 2. Line-by-Line Adversarial Audit of Steps 1–15 and Auxiliary Results

### 2.1 Audit of Auxiliary Foundations (Steps 1–5, `lines 148–293`)

- **Step 1 — Propositions 1.1, 1.2, 1.3 (`lines 150–178`):**
  - *Prop. 1.1:* Both directions ($\operatorname{StrongAdj}_G(e_1, e_2) \iff \operatorname{dist}_{L(G)}(e_1, e_2) \le 2$) handle every case ($e_1 = e_2$, $a = b$, $f \in \{e_1, e_2\}$, and $f \notin \{e_1, e_2\}$; walks of length $d \in \{0, 1, 2\}$ including backtracking length-2 walks when $e_1 = e_2$). Sound.
  - *Prop. 1.2:* All five properties of the mate involution and subset heredity are sound.
  - *Prop. 1.3 (Cycle Gluing):* Requires $\ell \ge 1$ and $t \ge 1$, giving cycle length $(\ell + 1) + t \ge 3$ with verified vertex distinctness ($P$ simple, $Q$ distinct, $V(P) \cap V(Q) = \emptyset$) and wrap-around adjacency. Sound.
- **Step 2 — Rédei's Theorem, Lemma 2.2, Corollary 2.3 (`lines 181–215`):**
  - *Theorem 2.1:* Citation (L. Rédei, *Acta Litt. Sci. Szeged* 7 (1934), 39–43) is accurate, and the inductive proof for arbitrary semicomplete relations (not only asymmetric tournaments) is complete and handles all three insertion positions ($I = \emptyset$, $i_0 = 1$, $i_0 \ge 2$).
  - *Lemma 2.2 & Corollary 2.3:* Proves $W \cap W' = \emptyset$ and $x \notin W \cup W'$ from (T1)–(T2), semicompleteness of $R(u, v) :\iff u'v \in E(G)$ from Prop. 1.2(5) and independence of $W, W'$, drops $u_k'$ to get a path of length $2k - 2 \ge 4$, and glues $Q = (x)$ via Prop. 1.3 to obtain a $C_{2k}$. Accurately notes CCKP Lemma 2.1 Part 2 (`Main_2020_3_22.tex:288–290, 303–311`) is never used. Sound.
- **Step 3 — Propositions 3.1 & 3.2 (`lines 218–239`):**
  - *Prop. 3.1:* $r' \notin V(P)$ and $r \notin \{x, x'\}$ follow cleanly from (P1)–(P3) and simplicity of $P$ (for all $\ell \ge 1$, including $\ell = 1$). Sound.
  - *Prop. 3.2:* Bijection $A_x \to M \setminus \{xx'\}$, disjoint partition $\{x, x'\} \sqcup A_x \sqcup A_x' = V(M)$, and equivalence with CCKP `lines 562–564` are all valid. *(See Minor finding **M5** regarding a 1-line compression at `lines 234, 237` when deducing $u' \notin A_x$ from (S2) for an arbitrary $u \in A_x$.)*
- **Step 4 — Observation 4.1(a)–(b) (`lines 242–278` — Repair L4c):**
  - *Obs. 4.1(a):* Both directions are completely proved; the dependency order `(S1) → (S3) → (S2) → (S4)` is strictly non-circular, and the necessity of $m \ge 3$ in Step 3 (`line 254`, $m = 2$ counterexample) was verified explicitly in `/tmp/cpr/adversarial_check.py`. Independently verified exhaustively on all $20{,}250$ pairs $(G, x)$ across all $3{,}375$ strong-clique matchings at $m = 3$. Sound.
  - *Obs. 4.1(b):* Explicit construction for $\ell = 1$ ($x u_2$) and $3 \le \ell \le m$ ($x u_2 u_2' u_3' \dots u_\ell'$) checks vertex distinctness, edges, last edge $\notin M$ ($u_{\ell-1}', u_\ell' \in A_x'$ with $A_x \cap A_x' = \emptyset$), and (P3). Sound.
- **Step 5 — Special Matchings of Sizes 4 and 5 (`lines 281–293` — Repair L4c):**
  - *Lemma 5.1 ($|M'| = 4 \implies C_6$):* Explicit cycle $z a a' b' c' c z$ on 6 distinct vertices. Sound.
  - *Lemma 5.2 ($|M'| = 5 \implies$ 3-edge triangle):* Picks $a, b, c \in A_w(M')$ ($|A_w| = 4 \ge 3$); mates $a', b', c'$ form a triangle on 3 distinct edges of $M'$. Sound.

### 2.2 Audit of Path Existence and Failure Dichotomy (Steps 6–8, `lines 295–405`)

- **Step 6 — Lemmas 6.1, 6.2, 6.3 (`lines 297–330` — Repair L4a):**
  - *Lemma 6.1 (`xmPath_prepend_nonM`):* All conditions checked, including $v_{\ell-1} v_\ell \notin M$ ($\ell \ge 1$) and (P3) ($x' \notin V(Q)$). Sound.
  - *Lemma 6.2 (`xmPath_lift_from_mate`):* Proves $v \notin V(Q)$ cleanly by ruling out both $\ell = 1$ (contradicts (P2)) and $\ell \ge 2$ (contradicts $v$ having no neighbor in $V(M \setminus \{vv'\})$), then checks all $(v, M)$-path conditions for $v Q$. Correctly notes strong-cliquehood is not needed in Lemma 6.2 itself. Sound.
  - *Lemma 6.3:* Per-edge and existential forms both sound.
- **Step 7 — Lemma 7.1 (`lem_path1`, `lines 332–385`):**
  - Correctly uses **strong induction on $\ell \ge 1$** (simultaneously over all $M$ of size $m \ge \ell + 1$ and $x \in V(M)$), which is genuinely needed because Case 2 invokes IH at $\ell - 2$.
  - Base cases $\ell = 1$ and $\ell = 2$ ($m \ge 3$, via Obs. 4.1(a)) are valid.
  - Inductive step $\ell \ge 3$ ($m \ge 4$, $|M'| = m - 1 \ge 3$): all range bounds ($2 \le \ell - 1 \le |M'| - 1$ in Case 1; $1 \le \ell - 2 \le |M'| - 2 < |M'| - 1$ in Case 2; forcing $\ell = 3$ in Case 1 and $\ell = 4, m \ge 5, |M'| \ge 4, |A_{y'}(M')| \ge 3$ in Case 2) are exact.
  - All **8 explicit paths** (4 length-3 paths in Case 1, `lines 360–363`; 4 length-4 paths in Case 2, `lines 377–380`) were checked by hand AND symbolically verified in `/tmp/cpr/adversarial_check.py`, AND all 16 Case-1 bridge combinations and 64 Case-2 bridge combinations were tested constructively in `/tmp/cpr/rare_branches.py`: every single path satisfies (P1)–(P3), simplicity, and exact length. Sound.
- **Step 8 — Corollary 8.1 (`xmPath_failure_cases`, `lines 388–405` — Repair L4a):**
  - Mutual exclusivity ($L \in \{1, 2, 3\}$) and exhaustiveness (Subcase A via Lemma 7.1 + Obs. 4.1(b); Subcase B splitting $L = 1$ vs. $L \ge 2$ via Lemmas 6.3(2), 6.2, 7.1, Obs. 4.1(b)) are airtight. Exhaustively verified at $m = 3$ on all $20{,}250$ pairs. Sound.

### 2.3 Audit of Claims 4.4–4.6 and Main Assembly (Steps 9–15, `lines 407–707`)

We checked every single step for hidden choices, unjustified symmetries, missing cases, path-length off-by-ones, cycle vs. closed walk errors, vertex-disjointness, $x$ vs. $x'$ confusions, and dependency DAG acyclicity:

- **Step 9 — Claim 4.4(a) (`lines 415–456`):**
  - $|M'| = 2k - 3 \ge 3$, $L = 2k - 4$ satisfies $2 \le L = |M'| - 1$.
  - Branch 9.1: Prop. 3.1 gives $r' \notin V(P)$ and $rr' \in M' \setminus \{ww'\}$, so $\{x, x', y, y', z, z', r'\} \cap V(P) = \emptyset$. All 4 closing tails of length $3$ yield simple cycles of length $(2k - 4) + 1 + 3 = 2k$.
  - Branch 9.2: Parity of $L = 2k - 4$ rules out Cor. 8.1(i) and (iii), forcing $k = 3$, $|M'| = 3$, $M'$ $w$-special. All 4 explicit $C_6$'s (`lines 450–453`) have 6 pairwise distinct vertices and verified edges. Sound.
- **Step 10 — Claim 4.4(b) & Universal Cor. 4.4 (`lines 459–509` — Repairs L2 `line 686` & L4b):**
  - Sub-step 10.1 (`claim44_part2_forces_adj`): Rules out $ra', r'a, r'a'$ via 3 closing tails of length $3$ (cycle length $(2k-4)+1+3 = 2k$), unconditionally forcing $ra \in E(G)$. Invoked explicitly on $(a, b) = (x, y)$ and $(a, b) = (y, x)$ — completely justifying CCKP `line 686`'s "By symmetry".
  - Feeds $(x, r, y, z)$ directly into Lemma 9.1 (all 4 edges distinct; $xr, xy, xz, ry, yz \in E(G)$), bypassing $W(x)$ entirely and eliminating Defect **L2** at `line 686`.
  - Branch 10.2: $|M'| = 2k - 2 \ge 4$, $2 \le L = 2k - 4 = |M'| - 2 < |M'| - 1$; parity forces $k = 3$, $|M'| = 4$, $M'$ $z$-special $\implies C_6$ by Lemma 5.1.
  - Corollary 10.3 follows cleanly in 3 lines from (T1)–(T2) and Lemma 10.2. Sound.
- **Step 11 — Claim 4.5 & Universal Cor. 4.5 (`lines 512–562` — Repair L2 `line 706`):**
  - $k = 3$: explicit $C_6 = x y y' z' w' w x$ on 6 distinct vertices.
  - $k \ge 4$: Lemma 10.2 directly excludes both $yw$ (triangle $(x, y, w)$) and $y'w'$ (triangle $(y', z', w')$), eliminating Defect **L2** at `line 706` cleanly. Symmetry swap $y \leftrightarrow w$ preserves every hypothesis of Lemma 11.2 and maps $wy' \in E(G)$ into Sub-step 11.1 (`claim45_aux`).
  - Sub-step 11.1: $|M'| = 2k - 3 \ge 5$, $3 \le L = 2k - 5 = |M'| - 2 < |M'| - 1$. All 4 closing tails of length $4$ yield simple cycles of length $(2k - 5) + 1 + 4 = 2k$. Branch 11.2: $L \ge 3$ forces Cor. 8.1(iii), i.e., $k = 4$, $|M'| = 5$, $M'$ $(w')'$-special $= w$-special $\implies$ Lemma 5.2 + Lemma 10.2 $\implies C_8$. (Non-circular: Lemma 10.2 does not depend on Step 11.) Sound.
- **Step 12 — Claim 4.6 Subcases 1 & 2 (`lines 565–638` — Repairs L3 `line 748`, L4a, L4c, L4d `line 784`):**
  - Correctly uses $|M'| = 2k - 3 \ge 3$ before branching (fixing Defect **L3** at `Main_2020_3_22.tex:748`).
  - *Lemma 12.1 (Subcase 1, $wz' \in E(G)$):* $k = 3$ gives explicit $C_6 = x y w' w z' z x$; $k \ge 4$ gives $|M'| \ge 5$, $3 \le L = 2k - 5 \le |M'| - 2$, 4 valid closing tails of length $4$ (Branch 12.1a), and $k = 4, |M'| = 5$, $x'$-special $\implies$ Lemma 5.2 + Lemma 10.2 (Branch 12.1b). Sound.
  - *Lemma 12.2 (Subcase 2, $w'z \in E(G)$, uniform for ALL $k \ge 3$):* $1 \le L = 2k - 5 = |M'| - 2 < |M'| - 1$ holds for every $k \ge 3$ (at $k = 3$, $L = 1$, $|M'| = 3$, Prop. 3.1 and Prop. 1.3 both apply at $\ell = 1$). All 4 closing tails in Branch 12.2a are valid for all $k \ge 3$. In Branch 12.2b, oddness of $2k - 5$ rules out Cor. 8.1(ii):
    - Subcase 12.2b(i) ($k = 3, L = 1$, $x$ isolated in $M' \setminus \{xx'\}$): directly selects $a' \in e_a, b' \in e_b$ via Lemma 6.3(1) (cleanly eliminating `line 784`'s informal $W(x')$ notation), checks $ya, yb \in E \implies C_6 = y a a' x' b' b y$, and otherwise picks a single $c \in \{a, b\}$ with $yc \notin E$ (avoiding any hand-wavy symmetry) to produce 3 valid explicit $C_6$'s (`lines 631–633`).
    - Subcase 12.2b(iii) ($k = 4, L = 3$, $|M'| = 5$, $x'$-special): Lemma 5.2 + Lemma 10.2 $\implies C_8$ (valid simplification over CCKP `line 789`). Sound.
- **Step 13 — Claim 4.6 & Universal Cor. 4.6 (`lines 641–670` — Repair L2 `line 745`):**
  - Rules out $\{y, z, w\}$ edges (Lemma 10.2), $w'y'$ and $w'z'$ (Lemma 11.2 on $(x, w, y, z)$ and $(x, y, z, w)$), and $wy' \land wz'$ (Lemma 10.2 on triangle $(z', y', w)$, cleanly fixing Defect **L2** at `line 745`). Symmetry swap $(y, y') \leftrightarrow (z, z')$ preserves every hypothesis and forces $wy' \notin E(G) \implies yw' \in E(G)$, dispatching exhaustively to Lemma 12.1 ($wz' \in E$) or Lemma 12.2 ($wz' \notin E \implies w'z \in E$).
  - Corollary 13.2 explicitly requires $|W| \ge 3$ to extract $w \in W \setminus \{y, z\}$. Sound.
- **Step 14 — Existence of a Valid Transversal of Size $k$ (`lines 672–691` — Repair L4d):**
  - 6-line pigeonhole on a single edge $e_0 = x_0 x_0' \in M$ ($|S_0| + |S_1| \ge 2k - 1 \implies \max(|S_0|, |S_1|) \ge k$), passing to a $k$-element subset $T \subseteq S_x$ and choosing one $x$-neighbor per edge. Injectivity of $f$ and (T1)–(T2) are rigorously verified. Sound.
- **Step 15 — Final Assembly (`lines 694–707`):**
  - Positive Form chains Lemmas 14.1 $\to$ Cor. 10.3 $\to$ Cor. 13.2 ($|W| = k \ge 3$) $\to$ Cor. 2.3.
  - Contrapositive Form passes to a $2k$-subset $M_0 \subseteq M \subseteq C$. *(See Minor finding **M5** on `line 706`'s citation of Prop. 1.2(5) before noting strong-clique heredity from $C$ to $M$.)*
  - Dependency DAG is strictly acyclic across all 15 steps.

### 2.4 Audit of Section 3 Preprint-Defect Diagnosis (`lines 100–145`)

- **L1 (`lines 104–107`):** Exact match to `Main_2020_3_22.tex:641–643` ($x' \in V(M) \cap N_G(x)$ forces $x' \in W(x)$ and $x \in W'(x)$).
- **L2 (`lines 109–134`):**
  - The 12-vertex counterexample (`lines 115–121`) was verified directly: 22 edges, valid strong clique (checked via line-graph BFS), unique $W(0) = \{2, 4, 6\}$, $W(3) = \{4, 7\}$ is maximum valid and independent, refuting literal `line 706`. *(See Minor finding **M2** noting `line 706` is under $m \ge 4$ and how the example lifts trivially to $k = 4$, plus the subtlety distinguishing `line 686` from `lines 706, 745`.)*
  - **Caught minor error at `line 113` (Finding M1):** Line 113 claims Claim 4.6 (`line 745`) fails *"if $z'y \in E(G)$ or $z'w' \in E(G)$"*. However, `Main_2020_3_22.tex:744` already proved $w'z' \notin E(G)$ (`since W'(x) has no P_3`), so $z'w' \in E(G)$ cannot occur there — only $z'y \in E(G)$ triggers the L2 failure at `line 745`. (Verified via a concrete 12-vertex L2 counterexample to `line 745` in `/tmp/cpr/rare_branches.py` with $w'y', w'z' \notin E$, $z'y \in E$, and $W(z') = \{y, w\}$ independent.)
- **L3 (`lines 135–138`) & L4a–d (`lines 140–145`):** Every line citation in `Main_2020_3_22.tex` (`607, 665, 686, 688, 723, 732–733, 748, 765, 780, 784, 789`) was verified exact.

### 2.5 Independent Constructive & Symbolic Stress Testing (`/tmp/cpr/`)

Two small Python scripts (`/tmp/cpr/adversarial_check.py` and `/tmp/cpr/rare_branches.py`, executed via `/workspace/research/STRC6/run_low_d5.sh 100`, `< 5 s` total) independently verified:
1. All **8 explicit paths** in Lemma 7.1 and all **30 explicit $C_6$ / glued-path $C_{2k}$ constructions** across Steps 5 and 9–12 (verifying distinctness, disjointness from $V(P)$, exact length, and that ONLY the stated hypotheses of each lemma/branch are used).
2. Exhaustive verification of Obs. 4.1(a)–(b), Lemma 7.1, and Cor. 8.1 across all **$20{,}250$** $(G, x)$ pairs at $m = 3$, plus the $m = 2$ remark (`line 254`), the $k = 2$ counterexample $G_0$, $H_3$ and $H_4$, and both the `line 706` and `line 745` L2 counterexamples.
3. Full **constructive execution of the proof algorithm itself** (Steps 1–15) on $2{,}500$ adversarial strong-clique matchings at $k = 3$ ($|M| = 6$), $2{,}500$ at $k = 4$ ($|M| = 8$), $500$ at $k = 5$ ($|M| = 10$), plus targeted graphs engineered to trigger every rare branch (all 16 Case-1 and 64 Case-2 bridge combinations of Lemma 7.1, and all $k = 4$ size-5 special fallbacks in Claims 4.5, 4.6(1), 4.6(2)). **Zero failures**: every single run returned a valid simple $C_{2k}$.

---

## 3. Proof-to-Lean Mapping Table vs. `PLAN.md` and Classified Findings

### 3.1 Audit of §7.1–7.2 Against `PLAN.md`

We checked every module (`Defs.lean` through `Sanity.lean`) and every declaration listed in `CORRECTED_PROOF.md §7.1–7.2` against [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md) (and spot-checked pinned Mathlib `Matching.lean`, `LineGraph.lean`, `Paths.lean` read-only):

- **Core mathematical alignment:** There are **zero mathematical conflicts** between `CORRECTED_PROOF.md` and `PLAN.md`. Every Mathlib definition (`Subgraph.IsMatching`, `lineGraph`, `Walk.IsCycle`, `IsCycle.getVert_injOn'`, `list_to_isCycle`, `glue_path_cycle`), every coordinate-free definition (`IsXMPath`, `IsXSpecial`, `IsTransversal`), every range inequality in the 5 calls to `xmPath_failure_cases`, and every explicit path/cycle list matches between the two documents.
- **Verification of `D1–D7` (`CORRECTED_PROOF.md:749–755`):** All seven notes flagged by `CORRECTED_PROOF.md` are accurate and genuinely useful to the Lean builder (`D3` unused `hS` in `xmPath_lift_from_mate`, `D4` per-edge form of `mate_has_nbr_of_isolated`, `D5` mandatory `3 ≤ W.card` on `claim46_transversal_indep`, `D6` garbled prose in `PLAN.md:489`, `D7` missing `subgraph_nonvacuity_k3` in `PLAN.md` Module 7 & §5).
- **Additional mapping/specification issues missed by §7.1–7.2:** Caught three minor issues (**M3**, **M4**, **M6** below): two overclaimed `"Exact match"` rows in §7.1 for Lean-only helpers not proved in the referenced prose sections (`Subgraph.IsMatching` bridges at `line 716`; `isCycle_exists_two_adj` at `line 719`), a miscount (`28` vs. actual `30`) in §8.2 (`line 781`, alongside `PLAN.md:49`'s `16 + 14` split), and `PLAN.md:608–613`'s inaccurate cross-reference to `§1.3` for prose-only theorem signatures + `Classical` instance sensitivity on `cckp_lemma43_subgraph`.

### 3.2 Classified Findings (`BLOCKING` / `MAJOR` / `MINOR`)

- **BLOCKING findings:** **0**
- **MAJOR findings:** **0**
- **MINOR findings:** **6**

1. **[MINOR] M1 — Overbroad L2 failure condition at Claim 4.6 (`line 745`)**
   - **Location:** [CORRECTED_PROOF.md:113](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md#L113) (referencing [Main_2020_3_22.tex:744–745](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex#L744-L745)).
   - **Issue:** Line 113 states that `Main_2020_3_22.tex:745` *"Fails identically if $z'y \in E(G)$ or $z'w' \in E(G)$ and the pre-chosen $W(z')$ selects $y$ or $w'$."* However, `Main_2020_3_22.tex:744` immediately precedes `line 745` and has already established $w'y', w'z' \notin E(G)$ (from Claim 4.5, no $P_3$ in $W'(x)$). Thus $z'w' \in E(G)$ cannot occur at `line 745`; only $z'y \in E(G)$ (where $W(z')$ selects $y$ instead of $y'$) breaks `line 745`.
   - **Concrete fix:** Replace `line 113` with: *"Fails if $z'y \in E(G)$ and the pre-chosen $W(z')$ selects $y$ instead of $y'$, missing the edge $y'w$ (note $z'w' \notin E(G)$ is already excluded at `line 744`)."*

2. **[MINOR] M2 — $k = 3$ vs. $m \ge 4$ context on the `line 706` L2 counterexample (and nuance on `line 686`)**
   - **Location:** [CORRECTED_PROOF.md:111, 115–121](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md#L111-L121) (referencing [Main_2020_3_22.tex:684–686, 704–706](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex#L684-L706)).
   - **Issue:** (a) The 12-vertex counterexample at `lines 115–121` has $k = 3$ ($|M| = 6$), whereas in the preprint `line 706` is only entered after `line 704` disposes of $m = 3$ (`so assume that m ≥ 4`). While the 12-vertex graph validly refutes the standalone deduction "$y'z', z'w', y'w' \in E \implies W(y')$ not independent", a reader may note it sits at $m = 3$ rather than $m \ge 4$. (b) At `line 111`, it is worth noting that unlike `lines 706` and `745`, the `line 686` failure only arises because `line 684` literally gated the $r'xyz$ cycle on `If rx ∉ E(G)` — in a $C_{2k}$-free graph, $r'x \notin E(G)$ holds unconditionally from $P + r'xy$, which would force $r \in W(x)$ for any maximum valid $W(x)$.
   - **Concrete fix:** Add one parenthetical sentence at the end of `line 121`: *"This 12-vertex example lifts trivially to any $k \ge 4$ (entering the $m \ge 4$ branch of `line 706`) by adding $2k - 6$ extra matching edges bridged to $\{1, 2, 4, 6, 9, 11\}$ and to each other, leaving $N_G(3)$ unchanged."* Optionally add a 1-sentence clarification at `line 111` noting the unconditional $r'xyz$ cycle.

3. **[MINOR] M3 — Two overclaimed `"Exact match"` rows in §7.1 for Lean helpers not proved in the referenced prose sections**
   - **Location:** [CORRECTED_PROOF.md:716, 719](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md#L716-L719) (vs. `lines 18–24`, `77`, `94`, `150–178`, `705`).
   - **Issue:** (a) `line 716` maps `isMatchingSet_of_subgraph_isMatching` and `exists_subgraph_isMatching_of_isMatchingSet` ("subgraph bridges") to `§1.1(1–3)` as `Exact match`, though `§1.1(1–3)` never mentions `SimpleGraph.Subgraph.IsMatching` or proves the equivalence with `IsMatchingSet`. (b) `line 719` maps `isCycle_exists_two_adj` to `Step 1 (Prop. 1.3)` as `Exact match`, though Step 1 never states or proves that every vertex on a simple cycle has two distinct neighbors (used inline in §2.1 `line 77` and §2.2 `line 94`).
   - **Concrete fix:** Either add a 2-line Proposition 1.4 (`isCycle_exists_two_adj`: every vertex on a cycle $v_0 \dots v_{n-1} v_0$ with $n \ge 3$ has distinct neighbors $v_{(i-1) \bmod n}$ and $v_{(i+1) \bmod n}$) in Step 1, and in `line 716` / §7.2 mark the two `Subgraph.IsMatching` bridges as Lean-API wrappers (matching `PLAN.md:97–107, 238`) rather than `"Exact match"` to §1.1(1–3).

4. **[MINOR] M4 — Undercount of verified explicit cycles / glued tails in §8.2 (`28` vs. actual `30`)**
   - **Location:** [CORRECTED_PROOF.md:781](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md#L781) (and note regarding [PLAN.md:49](file:///workspace/research/STRC6/cckp43/PLAN.md#L49)).
   - **Issue:** Line 781 reports *"all 28 explicit cycles/glued tails across Steps 5 and 9–12"*. Counting all constructions across Steps 5 and 9–12 yields **30**: **19** glued-path closing tails (4 in Step 9.1 + 3 in Step 10.1 + 4 in Step 11.1 + 4 in Step 12.1a + 4 in Step 12.2a) and **11** explicit $C_6$'s (1 in Step 5 Lemma 5.1 + 4 in Step 9.2 + 1 in Step 11.2 $k = 3$ + 1 in Step 12.1 $k = 3$ + 4 in Step 12.2b(i)). (Separately, `PLAN.md:49` mis-splits the same 30 cases as `16 glued cases + 14 explicit C_6 cases`.)
   - **Concrete fix:** Change `28` to `30 (19 glued tails + 11 explicit C_6's)` at `line 781` (and re-run or verify the check script covers all 30 — already verified independently in `/tmp/cpr/adversarial_check.py`).

5. **[MINOR] M5 — Two tiny 1-line proof compressions (Prop. 3.2 and Step 15 Corollary)**
   - **Location:** [CORRECTED_PROOF.md:234, 237](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md#L234-L237) and [CORRECTED_PROOF.md:706](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md#L706).
   - **Issue:** (a) In Prop. 3.2(1) (`line 234`) and 3.2(3) (`line 237`), deducing $u' \notin A_x$ for an arbitrary $u \in A_x$ from (S2) omits the 1-line argument that for $e = uu' \in M_x$, the witness $w \in \{u, u'\}$ with $xw \in E(G) \land xw' \notin E(G)$ cannot be $u'$ (else $xu = xw' \notin E(G)$), forcing $w = u$ and hence $xu' \notin E(G)$. (b) At `line 706`, citing *"Proposition 1.2(3) and 1.2(5) (since $M_0 \subseteq M \subseteq C$)"* applies Prop. 1.2(5) (stated for subsets of a matching that is already a strong clique) without first noting that $M \subseteq C$ inherits strong-cliquehood directly from $C$ (`line 24`).
   - **Concrete fix:** Insert the 1-sentence witness uniqueness step at `line 234`, and at `line 706` write *"by strong-clique heredity (`§1.1(3)`) and Proposition 1.2(3)"*.

6. **[MINOR] M6 — Additional `PLAN.md` verifier-spec nuance missing from §7.2**
   - **Location:** [CORRECTED_PROOF.md:745–756](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md#L745-L756) (vs. [PLAN.md:172–181, 608–613](file:///workspace/research/STRC6/cckp43/PLAN.md#L172-L181)).
   - **Issue:** Alongside `D1–D7`, §7.2 misses two small Lean-build/verifier notes in `PLAN.md`: (a) `PLAN.md:608–613` instructs `AuditTypes.lean` to assert *"the exact types in §1.3"* for 19 theorems, whereas `§1.3` only writes Lean signatures for `Defs.lean` and the 5 main theorems (`obs41_a`..`redei_hamiltonian_path` appear in `§2.3`, and `claim44_transversal_indep`, `claim45_transversal_no_P3`, `claim46_transversal_indep`, plus `Sanity.lean` theorems are prose-described); (b) `cckp_lemma43_subgraph` (`PLAN.md:181`) writes `(C.filter fun e => e ∈ S.edgeSet).card`, whose implicit `DecidablePred` instance comes from `open scoped Classical` — both `Claim46_Main.lean` and `AuditTypes.lean` must use the same `open scoped Classical` instance so types match definitionally.
   - **Concrete fix:** Add Note **D8** in §7.2 flagging the `§1.3` vs. `§2.3` cross-reference and the `open scoped Classical` instance requirement on `cckp_lemma43_subgraph` for `AuditTypes.lean`.

---

## 4. Comparison with `D2_AUDIT.md` and `D2B_AUDIT.md` (Consulted Strictly After Sections 1–3)

**Independence Confirmation:** [D2_AUDIT.md](file:///workspace/research/STRC6/D2_AUDIT.md) and [D2B_AUDIT.md](file:///workspace/research/STRC6/D2B_AUDIT.md) were opened and read **only after** Sections 1–3 above were completely researched, verified via `/tmp/cpr/`, and written to this file.

### 4.1 Coverage Check Against Every Defect in `D2_AUDIT.md` and `D2B_AUDIT.md`

Every single defect, gap, and condition regarding CCKP Lemma 4.3 (`lem:matching`) identified by `D2_AUDIT.md` (§1.3, `lines 130–185`; Conditions 1 & 4, `lines 296–303`) and `D2B_AUDIT.md` (§1.1, `lines 41–81`; §2.1(6), `lines 336–338`; §4.1–4.2, `lines 408–422`) is **completely addressed and repaired** in `CORRECTED_PROOF.md`:

| Preprint Issue (`D2_AUDIT` / `D2B_AUDIT`) | Status in `CORRECTED_PROOF.md` | Comparison Notes |
|---|---|---|
| **L1** (`tex:641–643`, $x' \notin W(x)$) | **Repaired completely** (§1.1(8) `IsTransversal`) | Exact match to both audits' fix. |
| **L2** (`tex:642, 686, 706, 745`, fixed-choice $W(v)$) | **Repaired completely** (transversal-free Steps 9–13 + universal Cors. 10.3, 11.3, 13.2) | Strictly cleaner for Lean formalization than `D2_AUDIT:171` / `D2B_AUDIT:72`'s transversal-extension route: eliminates every need to extend a partial transversal inside Claims 4.4–4.6. |
| **L3** (`tex:748`, $|M'| = 2m - 3 \ge 5 \to \ge 3$) | **Repaired completely** (Step 12, `line 571`) | Exact match; $k = 3$ handled explicitly in Subcase 1 and uniformly via Cor. 8.1(i) in Subcase 2. |
| **L4a** (`tex:607, 665, 688, 723, 765, 780`, mate-lifting) | **Repaired completely** (Lemma 6.2 + Cor. 8.1) | Exact match to `D2_AUDIT:145–147` helper and `D2B_AUDIT:61–67` Failure Corollary. |
| **L4b** (`tex:686` "by symmetry") | **Repaired completely** (Sub-step 10.1 invoked on $(x,y)$ and $(y,x)$) | Exact match to `D2_AUDIT:179` and `D2B_AUDIT:74`. |
| **L4c** (`obs:special`, size-4 $\implies C_6$, size-5 $\implies$ triangle) | **Repaired completely** (Steps 4–5) | Exact match; uniform use of Lemma 5.2 + Claim 4.4(b) across Steps 11, 12.1, 12.2b(iii) matches `D2B_AUDIT:75–78`. |
| **L4d** (`tex:732–733` $|W(x)| \ge m$; `tex:784` informal $W(x')$) | **Repaired completely** (Step 14 pigeonhole on one edge $e_0$; Step 12.2b(i) direct edge selection) | Improves on both audits by avoiding global maximization of $|W(x)|$ and avoiding $W(x')$ entirely at `tex:784`. |
| **Publication caveat** (`D2_AUDIT:303`, paywalled JGT 2021) | **Respected** (`line 5`, `line 102`) | Strictly cites arXiv `2003.10139v1` and gives a 100% self-contained proof. |

### 4.2 Convergence and New Catches Relative to `D2_AUDIT.md` and `D2B_AUDIT.md`

1. **Error propagated from `D2_AUDIT.md:169` into `CORRECTED_PROOF.md:113` (Finding M1):** Reading `D2_AUDIT.md` confirms the exact origin of our independent finding **M1**: `D2_AUDIT.md:169` wrote *"Fails identically if $z'y \in E(G)$ or $z'w' \in E(G)$ and fixed $W(z')$ picks $y$ or $w'$,"* and `CORRECTED_PROOF.md:113` adopted that wording verbatim — missing that `Main_2020_3_22.tex:744` had already excluded $w'z' \in E(G)$. Removing `or z'w' ∈ E(G)` fixes this minor factual slip.
2. **Independent convergence with `D2B_AUDIT.md:420–422` on `line 686` (Finding M2):** Our independent observation in **M2(b)** — that `Main_2020_3_22.tex:686` only breaks because `line 684` literally gated the $r'xyz$ cycle on `If rx ∉ E(G)`, whereas checking $rx', r'x, r'x'$ unconditionally forces $r'x \notin E(G)$ and places $r \in W(x)$ even for a fixed maximum $W(x)$ — converges identically with `D2B_AUDIT.md §4.2(1)` (`lines 420–422`). Neither prior audit noted that the 12-vertex `line 706` counterexample (`D2_AUDIT.md:170`) sits at $k = 3$ whereas `line 706` is entered under $m \ge 4$ (our **M2(a)** gives the 1-sentence lift to all $k \ge 4$).
3. **Citation accuracy cross-check against `D2_AUDIT.md` and `D2B_AUDIT.md`:** Every line citation to `D2_AUDIT.md` and `D2B_AUDIT.md` in `CORRECTED_PROOF.md` (`lines 82, 102, 111, 115, 767–773`) was verified exact, with one tiny pointer imprecision at [CORRECTED_PROOF.md:779](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md#L779): the exhaustive $20{,}250$-pair check at $m = 3$ is reported at `D2_AUDIT.md:140, 150` (§1.3), whereas the cited range `D2_AUDIT.md:186–212` (§1.4) reports the `544/4,096`, `0/10,000`, and `0/1,000` checks (a trivial citation polish that can be fixed alongside M4).
4. **Net Assessment:** Across all three independent audits (`D2_AUDIT.md`, `D2B_AUDIT.md`, and this review), the mathematical proof in `CORRECTED_PROOF.md` stands completely intact with **0 BLOCKING** and **0 MAJOR** defects — every step of the corrected CCKP Lemma 4.3 for all $k \ge 3$ is valid and aligns cleanly with `PLAN.md`. The **6 MINOR** findings (M1–M6: one factual slip in the L2 diagnosis at `line 113`, one count slip `28` vs. `30` at `line 781`, two overclaimed `"Exact match"` rows in §7.1 at `lines 716, 719`, plus three minor expository/spec notes) are localized text refinements requiring no mathematical changes.

Verdict: PASS-WITH-CHANGES