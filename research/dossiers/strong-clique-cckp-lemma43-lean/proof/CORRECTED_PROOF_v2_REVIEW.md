# Independent Adversarial Review (#2) of `CORRECTED_PROOF_v2.md`

- **Target Document:** [CORRECTED_PROOF_v2.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md) (799 lines, sha256 `7c04db5cd7d0340f8a35da8d8977152b0042f742c68c98146d1a19775b9f6581`)
- **Primary Sources Audited Against:**
  - [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex) (`lem:matching:path` lines 284–311; Section 4 / `lem:matching` lines 553–802; sha256 `924c74bbc01e11a9835c5ad7ca42567fc627a67d683ff884b5119348357e29e7`)
  - [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md) (sha256 `8bd77e1817c57dacd56154f8fe45640966b27bf4499f307258893efa761a228c`)
- **Blinding Protocol:** Sections 1–3 below are authored strictly **before** reading `CORRECTED_PROOF_REVIEW.md`, `D2_AUDIT.md`, or `D2B_AUDIT.md`. Those three files are consulted only afterwards for Section 4 (comparison and verification of M1–M6 fixes and regressions).
- **Review Stance:** Adversarial — every definition, hypothesis, case split, vertex-disjointness claim, path length, cycle closing, symmetry claim, and Lean mapping is assumed suspect until verified directly from first principles (and checked with small explicit graphs where helpful).

---

## 1. Statement Exactness, Minimality, Sharpness, and Auxiliary Results

### 1.1 Definitions and Theorem Statement (§1.1–§1.2, lines 24–70)
- **Definitions (§1.1, lines 26–54):** All eight definitions (`StrongAdj`, strong clique, ordinary matching vs. induced matching, $V(M)$ and mate involution $v'$, simple path $P_{\ell+1}$ and non-induced cycle $C_n$ for $n \ge 3$, $(x, M)$-path, coordinate-free $x$-special matching (S1)–(S4), and L1-corrected valid $x$-transversal (T1)–(T2)) are mathematically exact and faithful to [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex#L556-L565).
  - Checked: For $n \ge 3$, a sequence of $n$ pairwise distinct vertices with cyclic adjacencies automatically has $n$ distinct edges (since $\{v_i, v_{i+1}\} = \{v_j, v_{j+1}\}$ with $i \neq j$ forces $2 \equiv 0 \pmod n$), matching `SimpleGraph.Walk.IsCycle` and CCKP's subgraph-isomorphic $C_n$ (`Main_2020_3_22.tex:83`).
  - Checked: In (S1)–(S4), CCKP's indexed definition (`Main_2020_3_22.tex:562–564`) is slightly loose on index ordering (`i < j` vs `i ≠ j` in undirected edges), and v2 line 49 tightens it cleanly without changing the graph class. All $\binom{2m}{2}$ vertex pairs in $V(M) = \{x, x'\} \sqcup A_x \sqcup A_x'$ are uniquely forced by (S1)–(S4) for all $m \ge 1$.
  - Checked: (T1)–(T2) guarantees pairwise disjointness of $\{x, x'\}$, $W$, and $W'$ (if $u = v'$ for $u, v \in W$, then $uu' = vv'$ forces $u = v$, contradicting $v \neq v'$).
- **Theorem & Corollary Statements (§1.2, lines 58–69):**
  - Positive form (`lines 58–59`): $k \ge 3$, simple graph $G$, finite matching $M$ that is a strong clique, $|M| = 2k \implies G$ contains $C_{2k}$. Exact match with `Main_2020_3_22.tex:635–638` (with symbol collision $m \to k$ resolved and unnecessary finiteness of $V(G)$ dropped).
  - Contrapositive form (`lines 61–63`): $k \ge 3$, $C_{2k}$-free $G$, finite strong clique $C$, matching $M \subseteq C \implies |M| \le 2k - 1$. Exact consequence (finiteness of $M$ follows from $M \subseteq C$).
  - Omitted hypotheses (`lines 65–69`): Verified that $\Delta(G)$, connectivity, maximality of $C$ or $M$, $E(H)$-minimality, and finiteness of $V(G)$ are never used anywhere in Steps 1–15. Also verified the remark at `line 67` that $G[V(M)]$ has diameter $\le 3$ (when $M \neq \emptyset$).
  - Minor bibliographic check: `line 9` cites Theorem 1.5 of `Main_2020_3_22.tex`; verified `\label{thm:general}` (`line 246`) is indeed Theorem 1.5 (the `conjecture` environment uses a separate counter from `theorem`).

### 1.2 Hypothesis Minimality and Sharpness (§2.1–§2.2, lines 73–107)
- **$k \ge 3$ is minimal (§2.1, lines 75–92):**
  - For $k \in \{0, 1\}$, no simple graph has a $C_{2k}$, while size-$2k$ strong-clique matchings exist ($M = \emptyset$ at $k = 0$; $P_4$ with $M = \{01, 23\}$ at $k = 1$).
  - For $k = 2$, v2's 8-vertex $x_1$-special matching $G_0$ (10 edges, $|M_0| = 4$) is verified by hand: $M_0$ is a matching and strong clique, $\deg(x_1') = 1$, and Case A ($x_1 \in V(C)$: $N(x_i) \setminus \{x_1\} = \{x_i'\}$ are pairwise disjoint for $i \in \{2,3,4\}$) plus Case B ($x_1 \notin V(C)$: $x_2,x_3,x_4$ drop to degree $1$, leaving only $3$ vertices $\{x_2',x_3',x_4'\}$) rigorously proves $G_0$ is $C_4$-free.
- **Bound $|M| \le 2k - 1$ is sharp for every $k \ge 3$ (§2.2, lines 94–106):**
  - Hairy $K_{2k-1}$ ($H_k$ on $4k - 2$ vertices) has matching $M_k$ of size $2k - 1$, is a strong clique via core clique $A$, and is $C_{2k}$-free because every leaf in $B$ has degree $1$ whereas cycle vertices have degree $\ge 2$ (Prop. 1.4), leaving $|V(C)| \le |A| = 2k - 1 < 2k$.
  - Verified the remark at `line 106`: attaching $\Delta - (2k - 2) \ge 1$ pendant leaves to each vertex of $K_{2k-1}$ gives maximum degree $\Delta$, strong clique size $\binom{2k-1}{2} + (2k-1)(\Delta - (2k-2)) = (2k-1)\Delta - \binom{2k-1}{2}$, and matching number $2k - 1$.

### 1.3 Audit of Preprint Defect Analysis (§3, lines 110–155, checked against `Main_2020_3_22.tex` only)
- **L1 (`lines 114–117`):** Verified directly against `Main_2020_3_22.tex:641–643` and all five cited breakdown sites (`652, 656, 704, 748, 784, 800`).
- **L2 (`lines 119–144`):**
  - `line 686` (`v2:121`): Checked the parenthetical claim — in a $C_{2k}$-free graph, gluing $(r', x, y)$ to $P$ unconditionally yields a $C_{2k}$ if $r'x \in E(G)$ (regardless of whether $rx \in E(G)$), so $r'x \notin E(G)$ always holds, and together with $rx \in E(G)$ would force $r \in W(x)$ for any maximum valid $W(x)$. Thus `line 686` fails literally only because `line 684` gates that case on $rx \notin E(G)$. Accurate!
  - `line 706` (`v2:122, 125–131`): Verified the 12-vertex, 22-edge counterexample by hand (strong clique on all 15 edge pairs, unique $W(0) = \{2, 4, 6\}$ independent, $W'(0) = \{3, 5, 7\}$ a triangle, $N_G(3) \setminus \{2, 3\} = \{4, 5, 7\}$, so $W(3) = \{4, 7\}$ is a valid maximum $3$-transversal that is independent, refuting literal `line 706`; also verified $C_6 = 0\text{-}2\text{-}3\text{-}5\text{-}7\text{-}6\text{-}0$). Verified the $k \ge 4$ lift at `line 131`: adding $2k - 6$ extra matching edges with designated endpoints mutually adjacent and adjacent to $\{1, 2, 4, 6, 9, 11\}$ preserves strong-cliquehood, leaves $W(0) = \{2, 4, 6\}$ and $N_G(3) \setminus \{2, 3\} = \{4, 5, 7\}$ unchanged, and enters the $m \ge 4$ branch of `line 706`.
  - `line 745` (`v2:123`): Verified against `Main_2020_3_22.tex:744–745` that $z'w' \notin E(G)$ is already excluded at `line 744`, so $w \in W(z')$ is forced and the literal failure condition is indeed $z'y \in E(G)$ only.
- **L3 (`lines 145–148`) & L4a–d (`lines 150–155`):** All line citations to `Main_2020_3_22.tex` (`575–584, 607, 665, 686, 688, 692, 723, 725, 732–733, 748, 751, 765, 767, 780–789`) verified verbatim.

### 1.4 Auxiliary Results Audit (Steps 1–8, lines 160–418)
- **Step 1 — Propositions 1.1–1.4 (`lines 160–191`):** All four proofs verified line by line (including $f \in \{e_1, e_2\}$ subcases in Prop. 1.1, edge-case $\ell = t = 1$ in Prop. 1.3, and $2 \not\equiv 0 \pmod n$ for $n \ge 3$ in Prop. 1.4). **Sound.**
- **Step 2 — Rédei's Theorem (Thm. 2.1), Lemma 2.2, Corollary 2.3 (`lines 195–228`):**
  - Thm. 2.1 induction handles $t = 0, 1$ and $t \ge 2$ ($I = \emptyset$, $\min I = 1$, $\min I \ge 2$) cleanly; semicompleteness does not need antisymmetry.
  - Lemma 2.2 proves $W \cap W' = \emptyset$ directly from matching + at-most-one-endpoint + looplessness, proves semicompleteness of $R(u, v) \iff u'v \in E(G)$, and checks all $2t$ vertices distinct and consecutive edges valid (including $t = 1$).
  - Cor. 2.3 verifies $x \notin W \cup W'$ and closes the truncated $(2k - 2)$-edge path with $Q = (x)$ via Prop. 1.3 to a $C_{2k}$. **Sound.**
- **Step 3 — Propositions 3.1–3.2 (`lines 232–253`):**
  - Prop. 3.1 rigorously derives $r' \notin V(P)$ and $r \notin \{x, x'\}$ from (P1)–(P3) and simplicity.
  - Prop. 3.2(1) explicitly proves $u \in A_x \implies xu' \notin E(G)$ from (S2) by ruling out $w = u'$ (witness uniqueness), then proves bijectivity of $u \mapsto uu'$, the partition $\{x, x'\} \sqcup A_x \sqcup A_x' = V(M)$, and both directions of equivalence with CCKP's indexed definition. **Sound.**
- **Step 4 — Observation 4.1(a)–(b) (`lines 256–292`):**
  - Obs. 4.1(a) ($\Rightarrow$) verifies (S1) $\to$ (S3) $\to$ (S2) (correctly identifying where $m \ge 3$ is needed, with a valid $m = 2$ counterexample at `line 268`) $\to$ (S4); ($\Leftarrow$) splits $a = x'$ vs. $a \in A_x$.
  - Obs. 4.1(b) handles $\ell = 1$ and $3 \le \ell \le m$ via $x u_2 u_2' u_3' \dots u_\ell'$, checking length, distinctness, edges, non-matching last edge ($A_x \cap A_x' = \emptyset$), and (P3). **Sound.**
- **Step 5 — Lemmas 5.1–5.2 (`lines 295–306`):**
  - Lemma 5.1 (`|M'| = 4`, $z$-special $\implies C_6 = z a a' b' c' c z$): all 6 vertices distinct, all 6 edges verified.
  - Lemma 5.2 (`|M'| = 5`, $w$-special $\implies$ triangle $a'b'c'$ on 3 distinct edges): $|A_w(M')| = 4 \ge 3$, (S4) gives triangle. **Sound.**
- **Step 6 — Lemmas 6.1–6.3 (`lines 311–343`):**
  - Lemma 6.1 (`xmPath_prepend_nonM`): verified $x, x' \notin V(Q)$, non-matching last edge ($\ell \ge 1$), and (P3).
  - Lemma 6.2 (`xmPath_lift_from_mate`, L4a): carefully stress-tested $v \notin V(Q)$ (if $v \in V(Q)$, (P3) + simplicity forces $v_1 = v$; $\ell = 1$ violates (P2); $\ell \ge 2$ gives $v_2 \in V(M \setminus \{vv'\})$ with $vv_2 \in E$, contradiction) and all $(v, M)$-path conditions on $v Q$. Confirmed strong-cliquehood is genuinely unneeded here.
  - Lemma 6.3 (`mate_has_nbr_of_isolated`): both per-edge and existential forms verified. **Sound.**
- **Step 7 — Lemma 7.1 (`lem_path1`, CCKP Lemma 4.2, `lines 346–399`):**
  - Strong induction on $\ell \ge 1$ properly quantifies over all valid $(M, x)$ with $m \ge \ell + 1$; base cases $\ell = 1, 2$ and recursive bounds at $\ell - 1$ and $\ell - 2$ verified.
  - All 4 explicit length-3 paths in Case 1 (`xzz'w'`, `xz'zy`, `xx'zy`, `xx'z'w'`) and all 4 explicit length-4 paths in Case 2 (`xzww'y'`, `xz'zwr`, `xx'zwr`, `xx'z'zw`) independently checked for length, distinctness, edges, non-matching last edge, and (P3) (also cross-checked computationally in Section 2). **Sound.**
- **Step 8 — Corollary 8.1 (`xmPath_failure_cases`, `lines 402–418`):**
  - Mutual exclusivity ($L \in \{1, 2, 3\}$) and exhaustiveness (Subcase A $\to$ (ii); Subcase B with $L = 1 \to$ (i), $L \ge 2 \to$ Lemmas 6.3(2), 6.2, 7.1, Obs. 4.1(b) $\to$ (iii)) verified, including all range inequalities ($1 \le L - 1 \le |M^*| - 2 < |M^*| - 1$ and $|M^*| \ge 3$). **Sound.**

---

## 2. Adversarial Line-by-Line Audit of All 15 Steps

### 2.1 Step-by-Step Verification Table (Steps 1–15)

Every step of [CORRECTED_PROOF_v2.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md) was audited line by line for hidden choices, unjustified symmetry invocations, missing cases, path-length off-by-ones, cycle vs. closed walk errors, vertex-disjointness failures, $x$ vs. $x'$ swaps, and L1/L2/L3 soundness:

| Step | Result(s) (`v2` lines) | Adversarial Checks Performed | Result |
|---:|---|---|---|
| **1** | Props. 1.1–1.4 (`160–191`) | Checked $f \in \{e_1, e_2\}$ subcases in Prop. 1.1; $\ell = t = 1$ boundary in Prop. 1.3; $2 \not\equiv 0 \pmod n$ for $n \ge 3$ in Prop. 1.4. | **PASS** |
| **2** | Thm. 2.1, Lemma 2.2, Cor. 2.3 (`195–228`) | Checked Rédei induction at $t=0,1$, $I=\emptyset$, $\min I=1$, $\min I \ge 2$ without antisymmetry; $W \cap W' = \emptyset$ and $x \notin W \cup W'$; $t = 1$ boundary; cycle length $(2k-2)+1+1=2k$. | **PASS** |
| **3** | Props. 3.1–3.2 (`232–253`) | Checked $r' \notin V(P)$ via uniqueness of final incident edge on simple path; witness-uniqueness proof of $u \in A_x \implies xu' \notin E(G)$ from (S2); all $\binom{2m}{2}$ pairs in indexed equivalence (including $m=1,2$). | **PASS** |
| **4** | Obs. 4.1(a)–(b) (`256–292`) | Checked (S1) $\to$ (S3) $\to$ (S2) $\to$ (S4) dependency order and $m = 2$ counterexample at `line 268`; checked Obs. 4.1(b) path length, distinctness, non-matching last edge ($A_x \cap A_x' = \emptyset$), and (P3). *(Tiny prose slip at `line 264`: says "verify (S1)–(S4) in order" while proving them in the necessary dependency order (S1), (S3), (S2), (S4); classified MINOR below.)* | **PASS** *(1 cosmetic MINOR)* |
| **5** | Lemmas 5.1–5.2 (`295–306`) | Checked all 6 distinct vertices & edges of $z a a' b' c' c z$ at $|M'|=4$, and 3 distinct edges + (S4) triangle at $|M'|=5$. | **PASS** |
| **6** | Lemmas 6.1–6.3 (`311–343`) | Checked `xmPath_prepend_nonM` ($\ell \ge 1$, $x,x' \notin V(Q)$); stress-tested `xmPath_lift_from_mate` ($v \notin V(Q)$ via $v_1=v$ splitting $\ell=1$ vs $\ell \ge 2$; confirmed strong-cliquehood not needed); checked per-edge and existential Lemma 6.3. | **PASS** |
| **7** | Lemma 7.1 (`346–399`) | Checked strong induction quantification over all $(M, x)$ with $m \ge \ell + 1$; bounds at $\ell-1$ and $\ell-2$; mate equality $\operatorname{mate}_{M'} = \operatorname{mate}_M$; all 8 explicit paths (4 of length 3 in Case 1, 4 of length 4 in Case 2) verified by hand and script for length, distinctness, edges, last edge $\notin M$, and (P3). | **PASS** |
| **8** | Cor. 8.1 (`402–418`) | Checked mutual exclusivity ($L \in \{1, 2, 3\}$) and exhaustiveness; checked range $1 \le L - 1 \le |M^*| - 2 < |M^*| - 1$ in Subcase B ($L \ge 2$). | **PASS** |
| **9** | Lemma 9.1 (`429–470`) | Checked $|M'| = 2k - 3 \ge 3$, $L = 2k - 4 = |M'| - 1 \ge 2$; Branch 9.1 disjointness $\{x,x',y,y',z,z',r'\} \cap V(P) = \emptyset$ and all 4 tails of length 3 (total $(2k-4)+1+3 = 2k$); Branch 9.2 parity elimination of Cases (i),(iii) forcing $k=3$ and all 4 explicit $C_6$'s. | **PASS** |
| **10** | Sub-step 10.1, Lemma 10.2, Cor. 10.3 (`473–523`) | Checked Sub-step 10.1's 3 glued tails (disjointness, length $2k$, only needs simple path of length $2k-4 \ge 2$); checked explicit symmetry invocation on $(x, y)$ and $(y, x)$ giving $rx, ry \in E(G)$; verified exact parameter order $(x, r, y, z)$ into Lemma 9.1 (4 distinct edges: $r \in V(M') \setminus \{z, z'\}$); Branch 10.2 parity forces $k=3, |M'|=4 \implies$ Lemma 5.1; Cor. 10.3 transversal-free L2 closure verified. | **PASS** |
| **11** | Sub-step 11.1, Lemma 11.2, Cor. 11.3 (`526–576`) | Checked $k=3$ explicit $C_6$ (`xyy'z'w'wx`); for $k \ge 4$, verified L2 repair at `line 706` (triangle $(y',z',w')$ directly triggers Lemma 10.2); verified $y \leftrightarrow w$ symmetry swap into Sub-step 11.1; verified Sub-step 11.1 bounds ($|M'|=2k-3 \ge 5$, $3 \le L = 2k-5 = |M'|-2$), all 4 length-4 tails (total $(2k-5)+1+4 = 2k$), and failure branch forcing $k=4, |M'|=5$, $(w')'$-special $= w$-special $\implies$ Lemma 5.2 + Lemma 10.2. | **PASS** |
| **12** | Lemmas 12.1–12.2 (`579–652`) | Checked L3 repair: $|M'| = 2k - 3 \ge 3$ before splitting Subcase 1 vs. Subcase 2. Subcase 1: $k=3$ explicit $C_6$ (`xyw'wz'zx`), $k \ge 4$ bounds ($|M'| \ge 5, L = 2k-5 \ge 3$), all 4 length-4 tails, failure branch $k=4, x'$-special $\implies$ Lemma 5.2 + Lemma 10.2. Subcase 2 (uniform for ALL $k \ge 3$): $1 \le L = 2k-5 = |M'|-2$, all 4 length-4 tails (including $k=3$ where $P = xr$ has length 1), failure branch parity eliminates Case (ii), Case (i) ($k=3$, $x$ isolated in $M' \setminus \{xx'\}$) uses Lemma 6.3(1) directly without $W(x')$ and checks $ya, yb \in E$ vs. single edge $cc'$ ($yc \notin E$) across all 4 explicit $C_6$'s (no hidden assumption $x'c \notin E$), Case (iii) ($k=4, x'$-special) closes uniformly via Lemma 5.2 + Lemma 10.2. | **PASS** |
| **13** | Lemma 13.1, Cor. 13.2 (`655–683`) | Checked independence of $\{y,z,w\}$ (Lemma 10.2); $w'y', w'z' \notin E$ (Lemma 11.2 on $(x,w,y,z)$ and $(x,y,z,w)$); L2 repair at `line 745` (triangle $(z',y',w)$ directly triggers Lemma 10.2); verified all 4 truth combinations of $(wy' \in E, wz' \in E)$ under $(y,y') \leftrightarrow (z,z')$ swap; checked dispatch to Lemmas 12.1 and 12.2; verified $|W| \ge 3$ hypothesis in Cor. 13.2. | **PASS** |
| **14** | Lemma 14.1 (`686–705`) | Checked pigeonhole on single edge $e_0 = x_0 x_0' \in M$ ($|S_0| + |S_1| \ge 2k - 1 \implies \max \ge k$), subset $T$ of exact size $k$, injectivity of $f$ from matching disjointness, and (T1)–(T2). | **PASS** |
| **15** | Main Theorem & Cor. (`708–721`) | Checked assembly (Step 14 $\to$ Cor. 10.3 $\to$ Cor. 13.2 using $|W|=k \ge 3 \to$ Cor. 2.3); checked contrapositive subset extraction $M_0 \subseteq M \subseteq C$ citing strong-clique heredity (§1.1(3)) and Prop. 1.2(3) (fixing the earlier mismatch with Prop. 1.2(5) which assumed matching+strong-clique). | **PASS** |

### 2.2 Independent Computational Stress Testing (`/tmp/cpr2/`)

Two independent Python scripts were written and run strictly inside `/tmp/cpr2/` via `/workspace/research/STRC6/run_low_d5.sh 50` (runtime `< 3 s` each):
1. **`/tmp/cpr2/verify_cpr2.py`:**
   - Verified all **8 explicit $(x, M)$-paths** in Lemma 7.1 (Case 1 and Case 2) on minimal hypothesis graphs for exact length, vertex-distinctness, edge presence, non-matching last edge, and (P3).
   - Verified all **30 cycle / closing-tail constructions** (**19 glued tails** across $k \in \{3,4,5\}$ + **11 explicit $C_6$'s** across Steps 5, 9, 10, 11, 12) for exact length, vertex-distinctness, tail-path disjointness, and edge presence.
   - Verified $G_0$ at $k = 2$ (8 vertices, 10 edges, strong clique, exhaustively $C_4$-free; only cycle lengths present are $\{3, 5, 6\}$); verified $H_k$ for $k \in \{3, 4, 5\}$ (strong clique, exhaustively $C_{2k}$-free); verified the 12-vertex L2 counterexample to literal `line 706` and its $k = 4, 5$ lifts; constructed and confirmed an explicit 12-vertex L2 counterexample to literal `line 745` with $z'y \in E(G)$ where $W(z') = \{y, w\}$ is maximum and independent.
   - Stress-tested Observation 4.1(a)–(b), Lemma 6.2, Lemma 7.1, and Corollary 8.1 on **6,000 $(G, x)$ instances** across $m \in \{3, 4, 5\}$ (including 85 $x$-special hits and 527 isolated-endpoint hits): **0 failures**.
2. **`/tmp/cpr2/verify_algo.py`:**
   - Implemented Steps 9–15 constructively as an executable $C_{2k}$-finding algorithm and ran it on 500 random sparse/minimal strong-clique matchings at $k = 3$ (300) and $k = 4$ (200), plus targeted adversarial constructions engineered to hit every rare failure branch (`9.2`, `10.2`, `11.2`, `12.1b`, `12.2b(i)` all 4 subcases, `12.2b(iii)`, `15_bipartite`).
   - Achieved **100% branch coverage** (all 14 distinct proof branches exercised, `0` uncovered) and **0 failures** — every invocation returned a verified simple $C_{2k}$.

**Bottom line on Steps 1–15:** The mathematical proof in `CORRECTED_PROOF_v2.md` is **complete, gap-free, and sound**. No `BLOCKING` or `MAJOR` mathematical defects were found.

---

## 3. Step-to-Lean Mapping Audit vs. `PLAN.md`

### 3.1 Verification of §7.1–§7.2 Mapping and Mathlib API Fidelity

We checked every row of `v2 §7.1` (`lines 728–758`) and every note `D1–D8` in `v2 §7.2` (`lines 760–772`) against [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md), and inspected the pinned Mathlib `v4.33.1` source definitions of `SimpleGraph.Subgraph.IsMatching` (`Matching.lean:67`), `SimpleGraph.lineGraph` (`LineGraph.lean:34–40`), and `SimpleGraph.Walk.IsCycle` (`Paths.lean:84–119`):

- **Module DAG & declaration names:** Every planned declaration across all 7 modules (`Defs.lean`, `Special.lean`, `PathLemma.lean`, `BipartitePath.lean`, `Claims44_45.lean`, `Claim46_Main.lean`, `Sanity.lean`) matches `PLAN.md §1.3` and `§2.3`.
- **Mathlib fidelity:**
  - `SimpleGraph.Subgraph.IsMatching` is `∀ ⦃v⦄, v ∈ M.verts → ∃! w, M.Adj v w`, so `PLAN.md:238`'s reverse bridge `{ verts := MVerts M, Adj u v := s(u, v) ∈ M, ... }` is exact.
  - `SimpleGraph.lineGraph` has vertices `G.edgeSet` with `Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁ ∩ e₂ : Set V).Nonempty`, matching Prop. 1.1 and `strongAdj_iff_lineGraph_edist_le_two`.
  - `Walk.IsCycle` requires `IsTrail`, `p ≠ nil`, and `p.support.tail.Nodup`; verified `PLAN.md:269`'s `list_to_isCycle` proof sketch via `Walk.concat_isPath_iff` + `Walk.cons_isCycle_iff` and `PLAN.md:481`'s `hairyK_tight` proof via `p.support.tail.toFinset`.
  - `PLAN.md:394`'s `insertChain` recursion for `redei_hamiltonian_path` was verified to preserve `head? = some a ∨ head? = L.head?`, giving a valid zero-index-arithmetic equivalent to `v2`'s `min I` proof.
- **Audited non-issues between `v2` prose and `PLAN.md`:**
  - `IsXMPath.matching_edges_in` (`PLAN.md:290`) omits `u ≠ v` compared to `v2` (P3) (`line 40`); strictly equivalent under `IsMatchingSet G M` since `G` is loopless (`s(u, u) ∉ M`).
  - `xmPath_failure_cases` (`PLAN.md:377–379`) uses plain disjunction `∨` instead of "exactly one" (`v2:407`); trivially equivalent since `L ∈ {1, 2, 3}` are disjoint.
  - `lem_path1` (`PLAN.md:363`): strong induction on `ℓ` via `Nat.strong_induction_on` requires generalizing `M` and `x` before induction (explicitly noted in `v2:355`).
  - `PLAN.md:480` (`hairyK_tight` prose summary) writes shorthand `(hairyK k).lineGraph.edist e₁ e₂ ≤ 2` without the `⟨e₁, he₁⟩ : (hairyK k).edgeSet` subtype coercions, whereas `PLAN.md:148–150` gives the exact typed form.
- **Verification of existing Notes D1–D8 (`v2:764–771`):** All eight notes are accurate and helpful (in particular, D3's unused `hS` in `xmPath_lift_from_mate`, D4's per-edge `mate_has_nbr_of_isolated`, D5's required `3 ≤ W.card` on `claim46_transversal_indep`, D7's missing `subgraph_nonvacuity_k3` in Module 7 / `PLAN.md:613`, and D8's `AuditTypes.lean` cross-reference + `cckp_lemma43_subgraph` classical-instance warning).

### 3.2 Gaps Found in `v2`'s Step-to-Lean Mapping (Pre-Blinding)

Two **MINOR** Lean-mapping gaps were found in `v2 §7.1–§7.2`:
1. **Incomplete `open scoped Classical` type-signature audit in Note D8(b) (`v2:771`):** Note D8(b) warns that `cckp_lemma43_subgraph` (`PLAN.md:181`) puts `C.filter fun e => e ∈ S.edgeSet` (synthesizing a classical `DecidablePred` instance) directly into its type signature. However, `PLAN.md` **also** places `M.erase s(x, mate M x)` — whose `Finset.erase` synthesizes an implicit `[DecidableEq (Sym2 V)]` from `open scoped Classical` because `{V : Type*}` has no `[DecidableEq V]` parameter — directly into the **type signatures** of **`lem_path1` (`PLAN.md:359`)** and **`xmPath_failure_cases` (`PLAN.md:377`)**, both of which are explicitly checked in `AuditTypes.lean` (`PLAN.md:610`), as well as internal helpers `xmPath_lift_from_mate` (`PLAN.md:347`) and `bipartite_matching_cycle` (`PLAN.md:404`). Consequently:
   - `AuditTypes.lean` must keep `open scoped Classical` active for `lem_path1` and `xmPath_failure_cases` too, not only `cckp_lemma43_subgraph`; and
   - if a downstream caller specializes `V = Fin N` (which has a computable `DecidableEq (Fin N)`) without `open scoped Classical`, `M.erase` will not unify definitionally unless converted (a builder can avoid this friction altogether in internal lemmas by writing `u ∈ MVerts M ∧ u ≠ x ∧ u ≠ mate M x`, though `AuditTypes.lean` must still match whatever signature `PathLemma.lean` exports).
2. **Note D8 unreferenced in §7.1 table (`v2:756`):** Notes `D1–D7` are all explicitly cross-referenced in the "Alignment Status" column of `§7.1` (`lines 736, 738, 744, 745, 754, 757, 758`), whereas **Note D8** (`line 771`) has no pointer in `§7.1` (`line 756` for Step 15 simply reads `Exact match`).

*(Plus two small prose polish items from §§1–2: `v2:98` 0-vs-1 indexing ambiguity in the `Sanity.lean` parenthetical for $H_k$, and `v2:264` saying "verify (S1)–(S4) in order" before proving `(S1), (S3), (S2), (S4)`. All four findings are catalogued in Section 5.)*

---

## 4. Post-Blinding Comparison vs. `CORRECTED_PROOF_REVIEW.md`, `D2_AUDIT.md`, `D2B_AUDIT.md` (M1–M6 & Regressions)

**Blinding Disclosure:** [CORRECTED_PROOF_REVIEW.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_REVIEW.md) (sha256 `e1d86cda171cada545746b2ea16aca8c5678fb86e8e2e62fa0a0c683b2d4e779`), [D2_AUDIT.md](file:///workspace/research/STRC6/D2_AUDIT.md), [D2B_AUDIT.md](file:///workspace/research/STRC6/D2B_AUDIT.md), and the `diff -u` against [CORRECTED_PROOF.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md) (v1, sha256 `43d777870908f33947a0a12904834a4d6b6123ec359e4fa4aab6e4458c89fce2` — verified matching `v2:5`) were consulted **strictly after** Sections 1–3 above were completely researched, computationally verified via `/tmp/cpr2/`, and written to disk.

### 4.1 Verification of M1–M6 Fixes and Regression Check (`diff -u` v1 vs. v2)

Inspecting the complete unified diff between v1 and v2 confirms that **only** the targeted M1–M6 edits (plus header/changelog/status lines) were modified, **all 6 findings M1–M6 are genuinely fixed**, and **zero regressions** were introduced:

| Finding | v1 $\to$ v2 Lines | Verification of Fix | Regression Check |
|---|---|---|---|
| **M1** | `v1:113` $\to$ `v2:123` | Narrowed Claim 4.6 (`Main_2020_3_22.tex:745`) L2 failure condition strictly to $z'y \in E(G)$, noting $z'w' \notin E(G)$ is already excluded at `line 744`. Confirmed by our independent check in §1.3 and `/tmp/cpr2/verify_cpr2.py` §7. | **FIXED, 0 regressions** |
| **M2** | `v1:111, 121` $\to$ `v2:121, 131` | Added the exact clarification on `line 686` (unconditional $r'xyz$ cycle vs. `line 684`'s `rx ∉ E(G)` guard) and the 1-sentence lift of the 12-vertex `line 706` counterexample to all $k \ge 4$ (verified at $k = 4, 5$ in `/tmp/cpr2/verify_cpr2.py` §5). | **FIXED, 0 regressions** |
| **M3** | `v1:177, 716, 719, 747` $\to$ `v2:189–191, 730–734, 762` | Added complete proof of Prop. 1.4 (`isCycle_exists_two_adj`), updated §7.1 `line 734` to `Step 1 (Props. 1.3–1.4)`, and split `isMatchingSet_of_subgraph_isMatching` / `exists_subgraph_isMatching_of_isMatchingSet` into a dedicated `*(Lean-API bridge)*` row (`line 731`) and §7.2 note (`line 762`). | **FIXED, 0 regressions** |
| **M4** | `v1:779, 781` $\to$ `v2:795, 797` | Fixed verified construction count from `28` to `30 (19 glued tails + 11 explicit C_6's)` (independently recounted and verified as `19 + 11 = 30` in §2.2, noting `PLAN.md:49`'s `16 + 14` split) and corrected the `D2_AUDIT.md` line citation (`§1.3–1.4`, `lines 140, 150` vs. `186–212` — verified exact against `D2_AUDIT.md`). | **FIXED, 0 regressions** |
| **M5** | `v1:234–237, 706` $\to$ `v2:248–251, 720` | Added the 1-sentence witness-uniqueness proof for $u \in A_x \implies xu' \notin E(G)$ in Prop. 3.2(1) and aligned (2)–(3); fixed Step 15 Corollary (`line 720`) to cite strong-clique heredity (`§1.1(3)`) and Prop. 1.2(3) instead of Prop. 1.2(5). | **FIXED, 0 regressions** |
| **M6** | `v1:755` $\to$ `v2:771` | Added Note **D8** in §7.2 covering `PLAN.md:608–613`'s `§1.3` vs. `§2.3` cross-reference (and accurately counting **20** listed theorems at `PLAN.md:609–613`, correcting `CORRECTED_PROOF_REVIEW.md:184`'s `19`!) and the `open scoped Classical` requirement on `cckp_lemma43_subgraph` (`PLAN.md:181`). *(See optional polish extensions F1–F2 in §5.)* | **FIXED, 0 regressions** |

### 4.2 Cross-Comparison Against `D2_AUDIT.md`, `D2B_AUDIT.md`, and `CORRECTED_PROOF_REVIEW.md`

- **Complete convergence across all four independent audits:** Our pre-blinding audit independently confirmed every finding of `D2_AUDIT.md` (§1.1–1.4), `D2B_AUDIT.md` (§1.1, §2.1(6), §4.1–4.2), and `CORRECTED_PROOF_REVIEW.md` regarding CCKP Lemma 4.3:
  - Every preprint defect **L1**, **L2**, **L3**, and compressed step **L4a–d** documented in `D2_AUDIT.md` and `D2B_AUDIT.md` is completely repaired in `CORRECTED_PROOF_v2.md`.
  - Every line citation in `v2` pointing into `D2_AUDIT.md` (`lines 123, 128–185, 135–140, 140, 145–147, 150, 156–163, 165–171, 173–175, 178–183, 186–212`) and `D2B_AUDIT.md` (`lines 41–81, 49–55, 61–67, 71–76, 420–422`) was verified exact after blinding lifted.
  - Both `D2_AUDIT.md` Condition 1 & 4 (`lines 296–303`, self-contained proof strictly referencing arXiv `2003.10139v1` without claiming uninspected JGT 2021 text) and `D2B_AUDIT.md §4.2(1)` (`line 686` unconditional cycle nuance) are respected verbatim in `v2`.
- **New minor observations surfaced by this second independent review (`F1–F4`):** Beyond verifying M1–M6, our pre-blinding pass surfaced four tiny polish items not noted in `CORRECTED_PROOF_REVIEW.md`: the `Finset.erase` / `[DecidableEq (Sym2 V)]` classical-instance appearances in `lem_path1` and `xmPath_failure_cases` (`F1`), the missing `Note D8` cross-reference in the `§7.1` table (`F2`), the 0-vs-1 indexing ambiguity in the `Sanity.lean` parenthetical for $H_k$ (`F3`), and the cosmetic `"in order"` phrasing in Obs. 4.1(a) (`F4`). None of these affects mathematical soundness, factual accuracy, or Lean-build readiness.

---

## 5. Classified Findings & Concrete Fixes

- **BLOCKING findings:** **0**
- **MAJOR findings:** **0**
- **MINOR findings (non-blocking polish notes):** **4**

1. **[MINOR] F1 — Note D8(b) omits `Finset.erase` (`open scoped Classical`) in `lem_path1` & `xmPath_failure_cases` type signatures**
   - **Location:** [CORRECTED_PROOF_v2.md:771](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md#L771) (referencing [PLAN.md:347, 359, 377, 404, 610](file:///workspace/research/STRC6/cckp43/PLAN.md#L347-L404)).
   - **Issue:** Note D8(b) flags `open scoped Classical` instance matching only for `cckp_lemma43_subgraph`'s `C.filter fun e => e ∈ S.edgeSet` (`PLAN.md:181`). However, `lem_path1` (`PLAN.md:359`) and `xmPath_failure_cases` (`PLAN.md:377`) — both explicitly checked in `AuditTypes.lean` (`PLAN.md:610`) — as well as `xmPath_lift_from_mate` (`PLAN.md:347`) and `bipartite_matching_cycle` (`PLAN.md:404`) also write `M.erase s(x, mate M x)` directly in their types, synthesizing `[DecidableEq (Sym2 V)]` via `open scoped Classical`. Because `AuditTypes.lean` already needs `open scoped Classical` for `cckp_lemma43_subgraph`, this will not break `AuditTypes.lean`, but noting it protects any downstream caller instantiating `V = Fin N` without `open scoped Classical`.
   - **Concrete fix:** In Note D8(b) (`v2:771`), add after `cckp_lemma43_subgraph` (`PLAN.md:181`): *"and similarly `M.erase s(x, mate M x)` in the types of `lem_path1` (`PLAN.md:359`), `xmPath_failure_cases` (`PLAN.md:377`), `xmPath_lift_from_mate` (`PLAN.md:347`), and `bipartite_matching_cycle` (`PLAN.md:404`) synthesizes `[DecidableEq (Sym2 V)]` from `open scoped Classical` (which `AuditTypes.lean` should therefore open at top level; internal lemmas can alternatively write `u ∈ MVerts M ∧ u ≠ x ∧ u ≠ mate M x`)."*

2. **[MINOR] F2 — Note D8 not cross-referenced in the §7.1 mapping table**
   - **Location:** [CORRECTED_PROOF_v2.md:756](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md#L756) (vs. `lines 736, 738, 744, 745, 754, 757, 758` and `771`).
   - **Issue:** Notes `D1–D7` are all referenced in the Alignment Status column of §7.1, whereas Note `D8` (`line 771`) has no pointer in §7.1 (`line 756` reads `Exact match`).
   - **Concrete fix:** Update `line 756`'s Alignment Status to `Exact match (**Note D8** on cckp_lemma43_subgraph / AuditTypes.lean)` (and optionally cite `Note D8` on `lines 746–747` once F1 is applied).

3. **[MINOR] F3 — 0-vs-1 indexing ambiguity in the `Sanity.lean` parenthetical for $H_k$**
   - **Location:** [CORRECTED_PROOF_v2.md:98](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md#L98) (vs. [PLAN.md:478](file:///workspace/research/STRC6/cckp43/PLAN.md#L478)).
   - **Issue:** Line 98 writes 1-indexed $A = \{a_1, \dots, a_{2k-1}\}$ and $B = \{b_1, \dots, b_{2k-1}\}$ immediately followed by `(in Sanity.lean: Fin (4 * k - 2) with a_i = i, b_i = (2k - 1) + i)`, which assumes 0-indexed `0 ≤ i < 2k - 1` (at $i = 2k - 1$, $(2k - 1) + i = 4k - 2 \notin \mathrm{Fin}(4k - 2)$).
   - **Concrete fix:** Change the parenthetical at `v2:98` to `(in Sanity.lean: Fin (4 * k - 2) with 0-indexed core vertex i and leaf (2k - 1) + i for 0 ≤ i < 2k - 1)`.

4. **[MINOR] F4 — Cosmetic `"in order"` phrasing in Observation 4.1(a)**
   - **Location:** [CORRECTED_PROOF_v2.md:264](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md#L264) (vs. `lines 265–269`).
   - **Issue:** Line 264 writes `We verify (S1)–(S4) in order:`, whereas steps 1–4 immediately below verify them in the mathematically required dependency order `(S1) → (S3) → (S2) → (S4)`.
   - **Concrete fix:** Replace `in order:` with `in the dependency order (S1), (S3), (S2), (S4):`.

---

### Overall Assessment

[CORRECTED_PROOF_v2.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md) provides a **complete, gap-free, self-contained, and mathematically sound** proof of corrected CCKP Lemma 4.3 (`lem:matching`) for all $k \ge 3$, cleanly repairs every preprint defect (**L1–L3**, **L4a–d**) without introducing any regressions, fully resolves all six prior minor review findings (**M1–M6**), and aligns faithfully with [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md) and pinned Mathlib `v4.33.1`. The four minor observations (`F1–F4`) are strictly cosmetic/expository notes that do not block Lean formalization or require a v3 revision.

Verdict: PASS
