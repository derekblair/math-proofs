# Gate D2 Adversarial Mathematical Audit: CCKP Lemma 4.3 and `NEXT_STRC6.md` §D.2 Proof Sketch

- **Date:** 2026-11-28 (PST)
- **Role:** Fresh, independent adversarial auditor (per [BRIEF_D2AUD.md](file:///workspace/research/STRC6/BRIEF_D2AUD.md))
- **Sources Inspected:**
  - **CCKP arXiv LaTeX (`2003.10139v1`):** [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex) (and rendered figures `fig-strong-clique.pdf` pages 8–12). Verified via read-only GET against live `https://arxiv.org/abs/2003.10139` and `https://arxiv.org/e-print/2003.10139`: only `[v1]` (2020-03-23) exists on arXiv, and the live tarball matches local [2003.10139.src](file:///workspace/research/STRC6/sources/2003.10139.src) byte-for-byte (`sha256 = ffcedfdc3e6aa6e20d503ca60b7d9e917046185be589b6997f112971bf6d9a71`).
  - **CCKP JGT published version (*J. Graph Theory* 98(2):326–341, 2021, `doi:10.1002/jgt.22693`):** Read-only HTTP HEAD/GET returned `HTTP/2 403` (Cloudflare / paywalled); **NOT accessed or bypassed**. All Part 1 line citations refer strictly to arXiv `2003.10139v1`.
  - **Direction D sketch:** [NEXT_STRC6.md](file:///workspace/research/STRC6/NEXT_STRC6.md) §D.2–D.3 (`lines 224–268`) and [RESULT_A.md](file:///workspace/research/STRC6/RESULT_A.md), [RESULT_B4.md](file:///workspace/research/STRC6/RESULT_B4.md), [RESULT_D5.md](file:///workspace/research/STRC6/RESULT_D5.md), [d4t11_witness.json](file:///workspace/research/STRC6/d4/d4t11_witness.json).
  - **Scratch verification scripts (all `< 5 s`, `< 200 MB` RAM, executed via [run_low_d5.sh](file:///workspace/research/STRC6/run_low_d5.sh)):** `/tmp/d2aud/test_cckp_lemma43.py`, `/tmp/d2aud/test_sketch_steps.py`, `/tmp/d2aud/test_extra_checks.py`.

---

## Executive Summary of Verdicts

| Audited Target | Status | Summary |
|---|---|---|
| **Part 1 — CCKP Lemma 4.3 (`lem:matching`)** | **PROVED WITH CORRECTIONS** | The **statement** is **TRUE** and the proof strategy works, **but the arXiv `v1` proof is NOT valid literally as written**: (L1) line 642 fails to exclude $x'$ from $W(x)$, forcing $x' \in W(x)$ and $x \in W'(x)$ and breaking vertex-distinctness across Claims 4.4–4.6 and line 800; (L2) fixing a single arbitrary $W(v)$ per vertex creates a genuine logical gap at lines 686, 706, 745 whenever a vertex is adjacent to both endpoints of an edge in $M \setminus \{vv'\}$ (explicit 12-vertex counterexample to literal line 706 constructed); (L3) line 748 typos `$|M'|=2m-3\ge 5$` while $m=3$ is still live; (L4) `obs:special` and the 6 implicit $(v',M^*)$-path lifts are unproved/compressed (all verified true). Every defect is cleanly and locally repairable. |
| **Part 2 — `NEXT_STRC6.md` §D.2 Steps 1–7** | **SOUND** | Every step (Tutte–Berge + convexity, $|U| \le 2k-2$ bound & $\Delta \ge 13$ at $k=3$, $|U|=2k-1$ accounting, bipartite $C_{2k}$, tree union bound & $K_{k,k}$, Ore 1963 Hamiltonian-connectedness & closing $C_{2k}$) is **mathematically sound**, independently recomputed, and consistent with `RESULT_A`/`RESULT_B4`/`RESULT_D5`. Only minor expository notes (dependence on corrected Lemma 4.3; omitted 1-line check of $|S_u \cap S_v| \ge 1$ in Step 7; slight imprecision in the non-essential parenthetical remark on $\mathrm{ex}(n, C_6)$ at line 237). |
| **Overall Gate D2 Decision** | **PASS-WITH-CONDITIONS** | Because `PASS` requires CCKP Lemma 4.3 to be *proved as stated*, defects L1–L3 downgrade the gate to `PASS-WITH-CONDITIONS`. Direction D is safe to advance to formalization provided Lean formalizes the **corrected** Lemma 4.3 directly from scratch. |

---

## Part 1: Audit of CCKP Lemma 4.3 and All Dependencies

### 1.1 Verbatim Statements and Key Definitions (`Main_2020_3_22.tex`)

All quotes below are verbatim from [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex) (numbering uses `\newtheorem{theorem}{Theorem}[section]` shared with `observation`, `lemma`, `claim`):

1. **Core terminology (`lines 83–85, 143`):**
   ```latex
   % lines 83-85
   A graph $G$ is {\it $F$-free} for some graph $F$ if $G$ does not contain a subgraph isomorphic to $F$. 
   The {\it distance} between two edges $e_1$ and $e_2$ of $G$ is the distance between  the two vertices corresponding to $e_1$ and $e_2$ in the line graph of $G$. 
   In these terms, a {\it matching} is a collection of edges with pairwise distance at least 2, and an {\it induced matching} is a collection of edges with pairwise distance at least 3. 
   % line 143
   Given a graph $G$, a {\it strong clique} of $G$ is a set $S$ of edges such that every pair of edges in $S$ has distance at most $2$ in $G$.
   ```

2. **Lemma 2.1 (`lem:matching:path`, `lines 284–291`):**
   ```latex
   \begin{lemma}\label{lem:matching:path}
   Let $G$ be a bipartite graph, and $H$ be the subgraph of $G$ induced by a strong clique of $G$.
   If $H$ has a matching $M$ of size $m$, 
   then $G[V(M)]$ contains a $P_{2m}$ 
   containing all  edges in $M$. Moreover, if $m\ge 4$, then $G[V(M)]$ contains 
   a $C_{2m-2}$ 
   using at least $m-2$ edges in $M$.
   \end{lemma}
   ```

3. **Section 4 definitions (`lines 556–565`):**
   ```latex
   Let $M$ be a matching of a graph $G$. For a vertex $x\in V(M)$,
   an {\it $(x, M)$-path} is a path $P$ in $G[V(M)]$ starting with $x$ such that the last edge of $P$ is not in $M$ and for every distinct $u,v \in V(P)$, 
   if $uv$ is an edge in $M$, then $uv \in E(P)$.

   For a vertex $x \in V(M)$, let $x'$ denote the neighbor of $x$ such that $xx'\in M$. 
   Note that $(x')'=x$.
   A matching $M=\{x_1x_1',\ldots,x_mx_m'\}$ is {\it $x_1$-special} if 
   $x_i x_j \in E(G)$ if and only if $i=1\neq j$, $x_i' x_j' \in E(G)$ if and only if $2\le i<j \le m$, and $x_ix_j' \notin E(G)$ for $1\le i\neq j \le m$.
   In other words, an $x_1$-special matching of size $m$ can be obtained from a complete graph on  $m$ vertices by subdividing all edges incident with a vertex $x_1$ and adding a pendent edge to $x_1$. See Figure~\ref{fig:sp_matching} for an illustration. 
   We say $M$ is {\it special} if it is $x$-special for some vertex $x\in V(M)$.
   ```

4. **Observation 4.1 (`obs:special`, `lines 575–584`):**
   ```latex
   \begin{observation}\label{obs:special}
   For a graph $G$, let $M$ be a matching of $G$ that is also a strong clique of $G$.
   Suppose that $|M|=m\ge 3$. 
   If $x\in V(M)$, then the following holds:
   \begin{enumerate}[(a)]
   \item There is no $(x, M)$-path of length $2$ if and only if $M$ is $x$-special.
   \item If $M$ is $x$-special, then for every $\ell\in \{1,\ldots,m\}\setminus\{2\}$, there is an $(x, M)$-path of length $\ell$. 
   \end{enumerate}

   \end{observation}
   ```

5. **Lemma 4.2 (`lem:path1`, `lines 587–592`):**
   ```latex
   \begin{lemma}\label{lem:path1}
   For a graph $G$, let $M$ be a matching that is also a strong clique of $G$.
   Suppose that $|M|=m\geq 2$ and $M$ is not $x$-special for some $x \in V(M)$.
   If $x$ has a neighbor in $V(M)\setminus \{x,x'\}$,
   then there is an $(x, M)$-path of length $\ell$ for every $\ell\in\{1,\ldots, m-1\}$.
   \end{lemma}
   ```

6. **Lemma 4.3 (`lem:matching`, `lines 635–638`) and internal Claims 4.4–4.6 (`lines 641–647, 697–700, 737–739`):**
   ```latex
   \begin{lemma}\label{lem:matching}
   For a graph $G$, let $M$ be a matching of $G$ that is also a strong clique of $G$.
   If $|M|=2m\geq6$, then $G$ contains a $C_{2m}$.
   \end{lemma}
   ```
   ```latex
   % lines 641-647 (definition of W(x) and Claim 4.4)
   For every $x\in V(M)$, 
   let $W(x)$ be a maximum subset of $V(M)\cap N_G(x)$ such that $W(x)$ contains at most one endpoint of every edge in $M\setminus\{xx'\}$.
   Also define $W'(x)=\{w'\mid w\in W(x)\}$.

   \begin{claim}\label{claim:indep}
   For every $x\in V(M)$, if $W(x)$ is not an independent set of $G$, then $G$ contains a $C_{2m}$.
   \end{claim}

   % lines 697-700 (Claim 4.5)
   \begin{claim}\label{claim:indep2}
   For every $x\in V(M)$, if $G[W'(x)]$ contains a $P_3$, then 
   $G$ contains a $C_{2m}$.
   \end{claim}

   % lines 737-739 (Claim 4.6)
   \begin{claim}\label{claim:indep3}
   If $W'(x)$ is not an independent set of $G$, then $G$ contains a $C_{2m}$.
   \end{claim}
   ```

### 1.2 Exact Hypotheses and Scope of CCKP Lemma 4.3

| Parameter | Exact Hypothesis in Lemma 4.3 | Notes & Edge Cases |
|---|---|---|
| **Graph class** | Finite simple graph $G$ (no loops or parallel edges; standard throughout CCKP). | No $\Delta(G)$ bound, no connectivity, no $E(H)$-minimality required. |
| **Cycle length / $k$** | $|M| = 2m \ge 6$, i.e. $m \ge 3$ ($C_{2k}$-free with **$k \ge 3$**). | **Sharp at $k = 3$:** fails at $k = 2$ ($|M| = 4$): `544 / 4,096` minimal strong-clique matchings of size 4 are $C_4$-free (e.g. an $x$-special matching of size 4). |
| **Role of $H$ / $M$** | Any edge set $M \subseteq E(G)$ that is both a **matching** of $G$ and a **strong clique** of $G$. | Much **weaker** than "$H$ is a maximum strong clique": holds for *every* strong clique $S$ of $G$, since any matching $M \subseteq S$ is a strong clique of $G$. |
| **Meaning of "matching"** | **Ordinary matching** (pairwise vertex-disjoint edges, $L(G)$-distance $\ge 2$). | **Not** induced matching (an induced matching has pairwise $L(G)$-distance $\ge 3$ and can never be a strong clique of size $\ge 2$). |
| **Resulting bound** | Contrapositively, if $G$ is $C_{2k}$-free ($k \ge 3$) and $H = G[S]$ for any strong clique $S$, then $\mu(H) = \alpha'(H) \le \mathbf{2k - 1}$. | **Sharp:** hairy $K_{2k-1}$ (for any $\Delta \ge 2k - 1$) is $C_{2k}$-free and has $\mu(H) = 2k - 1$. |

### 1.3 Line-by-Line Audit of CCKP Lemma 4.3 and Its Dependencies

#### Item 1A — Lemma 2.1 (`lem:matching:path`, `lines 284–311`): **VERIFIED**
- **First part ($P_{2m}$ containing all edges of $M$, the only part used by Lemma 4.3):** For $M = \{x_1y_1, \dots, x_my_m\}$ with $x_i \in X, y_i \in Y$, strong adjacency in a bipartite graph forbids $X$-$X$ and $Y$-$Y$ edges, so for $i \ne j$ at least one of $x_iy_j, x_jy_i \in E(G)$. Thus the auxiliary digraph $D$ is semicomplete, contains a spanning tournament, hence a Hamiltonian directed path $w_1 \dots w_m$ (Rédei's theorem), giving $y_1x_1y_2x_2\dots y_mx_m$ of length $2m-1$ ($P_{2m}$) using all $m$ edges of $M$. Completely airtight.
- **Second part ("Moreover", $m \ge 4 \implies C_{2m-2}$ using $\ge m-2$ edges of $M$):** If $D$ is strongly connected, any strong semicomplete digraph on $m \ge 3$ vertices is pancyclic (Moon's theorem), giving a directed $(m-1)$-cycle (since $m-1 \ge 3$) and hence a $C_{2m-2}$ using $m-1$ edges of $M$. If $D$ is not strongly connected, ordering SCCs topologically $C_1, \dots, C_r$ ($r \ge 2$) gives a Hamiltonian directed path $w_1 \to \dots \to w_m$ with $w_1 \in C_1, w_m \in C_r$, forcing $(w_1, w_m) \in A(D)$; this yields the $C_{2m-2}$ $x_1 y_2 x_2 \dots y_{m-1} x_{m-1} y_m x_1$ using $m-2$ edges of $M$.
- **Computational check:** Exhaustively verified on all $3^3 = 27$ ($m=3$) and $3^6 = 729$ ($m=4$) bipartite strong-clique matchings (`0` failures).

#### Item 1B — Observation 4.1 (`obs:special`, `lines 575–584`): **GAP (omitted proof, statement VERIFIED)**
- Stated without proof. We independently proved both directions and verified them computationally:
  - **(a) $(\Rightarrow)$:** Assume no $(x_1, M)$-path of length $2$. First, $x_1'$ has no neighbor $v \in V(M) \setminus \{x_1, x_1'\}$ (else $x_1 x_1' v$ has length 2, last edge $\notin M$). Since $M$ is a strong clique, $x_1$ has at least one neighbor in each edge $\{x_i, x_i'\}$ ($i \ge 2$); relabel so $x_1 x_i \in E(G)$. Crucially using **$m \ge 3$**, $x_1$ cannot also be adjacent to $x_i'$: picking any $j \in \{2, \dots, m\} \setminus \{i\}$, strong adjacency gives an edge $uv$ between $\{x_i, x_i'\}$ and $\{x_j, x_j'\}$, whence $x_1 u v$ is an $(x_1, M)$-path of length $2$. Next, for all $2 \le i \ne j \le m$, $x_i x_j \notin E(G)$ (else $x_1 x_i x_j$) and $x_i x_j' \notin E(G)$ (else $x_1 x_i x_j'$), forcing $x_i' x_j' \in E(G)$. Thus $M$ is $x_1$-special.
  - **(a) $(\Leftarrow)$:** From $x_1$, stepping to $x_1'$ dead-ends; stepping to $x_i$ ($i \ge 2$) only leads to $x_i'$ via the matching edge $x_i x_i' \in M$, violating the last-edge condition.
  - **(b):** For $\ell = 1$, take $x_1 x_2$; for $3 \le \ell \le m$, take $x_1 x_2 x_2' x_3' x_4' \dots x_\ell'$ (uses $\{x_2, x_2'\}$ consecutively, last edge $x_{\ell-1}' x_\ell' \notin M$, valid since $\{x_2', \dots, x_m'\}$ is a clique of size $m - 1$).
- **Computational check:** Exhaustive over all $15^3 \times 6 = 20,250$ pairs at $m = 3$ (`24` special) plus $6,000$ random/sparse/perturbed strong-clique matchings at $m \in \{4, 5, 6\}$ (`0` failures).

#### Item 1C — Lemma 4.2 (`lem:path1`, `lines 587–631`): **GAP (compressed routine step at lines 607–609, statement & casework VERIFIED)**
- **Base cases (`lines 597–599`):** $\ell = 1 \implies xy$; $\ell = 2 \implies m \ge 3$ and `obs:special` (a) gives length 2. **VERIFIED.**
- **Prepending (`line 603`):** Prepending $xy$ to any $(y, M')$-path $P'$ of length $\ell - 1 \ge 2$ avoids $x, x'$, preserves the matching-edge condition, and keeps last edge $\notin M$. **VERIFIED.**
- **Compressed step (`lines 605–609`):** When $y$ has no neighbors in $V(M') \setminus \{y, y'\}$, lines 607–609 jump directly to "$M'$ is $y'$-special and $\ell - 2 = 2$ (so $m \ge 5$)" without proving the helper fact:
  > *Helper (verified true):* If $v \in V(M^*)$ has no neighbor in $V(M^*) \setminus \{v, v'\}$ ($|M^*| \ge 3$), then $v'$ has a neighbor in every edge of $M^* \setminus \{vv'\}$, and **every** $(v', M^*)$-path $Q$ of length $L - 1 \ge 1$ avoids $v$ (if $v \in V(Q)$ then $vv' \in E(Q)$ forces $Q$ to start $v'v$, impossible for $L - 1 = 1$ by the last-edge rule and impossible for $L - 1 \ge 2$ since $v$ has no other neighbor in $V(M^*)$). Hence prepending $vv'$ to $Q$ gives a $(v, M^*)$-path of length $L$.
  Applying IH + `obs:special` to $(M', y', \ell - 2)$ (with $1 \le \ell - 2 \le |M'| - 2$) leaves only "$M'$ is $y'$-special and $\ell - 2 = 2$". **Valid once this helper is stated.**
- **Case 1 (`lines 611–615`, $\ell = 3, m \ge 4$):** All 4 edges between $\{x, x'\}$ and $\{z, z'\}$ checked: $xz \to xzz'w'$, $xz' \to xz'zy$, $x'z \to xx'zy$, $x'z' \to xx'z'w'$. All 4 are valid $(x, M)$-paths of length 3. **VERIFIED.**
- **Case 2 (`lines 623–629`, $\ell = 4, m \ge 5$):** All 4 edges checked: $xz \to xzww'y'$, $xz' \to xz'zwr$, $x'z \to xx'zwr$, $x'z' \to xx'z'zw$. All 4 are valid $(x, M)$-paths of length 4. **VERIFIED.**
- **Computational check:** `0` failures across all $20,250$ pairs at $m = 3$ and $6,000$ graphs at $m \in \{4, 5, 6\}$.

#### Item 1D — Lemma 4.3 (`lem:matching`, `lines 635–802`): **GAP / FALSE-AS-WRITTEN ON THREE SPECIFIC LINES (L1–L3), STATEMENT VERIFIED**

Going line by line through `lines 640–802` uncovered **three concrete errors/gaps in the arXiv text** plus **four compressed steps**:

1. **Defect L1 — Definition bug (`lines 641–643`) — FALSE AS WRITTEN (trivially fixable):**
   - Verbatim (`lines 641–642`): `For every $x\in V(M)$, let $W(x)$ be a maximum subset of $V(M)\cap N_G(x)$ such that $W(x)$ contains at most one endpoint of every edge in $M\setminus\{xx'\}$.`
   - **Why false as written:** Since $xx' \in M \subseteq E(G)$, we ALWAYS have $x' \in V(M) \cap N_G(x)$, and the constraint on $M \setminus \{xx'\}$ does not restrict $\{x, x'\}$. Therefore **every** maximum such subset $W(x)$ MUST contain $x'$, forcing $x = (x')' \in W'(x)$! This breaks vertex-distinctness and $|M'|$ counts throughout the proof:
     - Claim 4.4 (`line 652, 656`): if $y = x'$, then $xx' = yy'$, so $|M'| = 2m - 2 \ne 2m - 3$ and `x'xzw` repeats $x'$;
     - Claim 4.5 (`line 704`): if $y' = x \in W'(x)$, then `xyy'z'w'wx` is `xx'xz'w'wx` (not a cycle);
     - Claim 4.6 (`line 748, 784`): if $y = x'$, then $x \notin V(M')$; and $x \in W(x')$ pollutes $\{a', b'\}$;
     - Final step (`lines 799–800`): if $u_i = x'$, then $u_i' = x$ appears twice in $x u_1 u_1' \dots u_m x$.
   - **Fix:** Replace $V(M) \cap N_G(x)$ by **$(V(M) \setminus \{x, x'\}) \cap N_G(x) = V(M \setminus \{xx'\}) \cap N_G(x)$** (which matches Figures 10–12 and line 733 `$|W(x)| \ge m$`).

2. **Defect L2 — Non-uniqueness of fixed $W(v)$ (`lines 642, 686, 706, 745`) — GAP / FALSE FOR FIXED CHOICE (cleanly fixable):**
   - Even after fixing Defect L1, if a vertex $v \in V(M)$ is adjacent to *both* endpoints $u, u'$ of an edge $uu' \in M \setminus \{vv'\}$, the maximum subset $W(v)$ is **not unique**. Fixing a single arbitrary $W(v)$ per vertex (line 642) breaks **three** deductions literally as written:
     - **Line 686 (Claim 4.4):** `So we may assume that $rx \in E(G)$. By symmetry, we may assume that $ry \in E(G)$, which is a contradiction to our assumption since $ryz$ is a $P_3$ in $G[W(x)]$.` If $xr' \in E(G)$ also holds and the pre-chosen $W(x)$ picked $r'$ instead of $r$, then $r \notin W(x)$, so $ryz$ is **not** in $G[W(x)]$.
     - **Line 706 (Claim 4.5):** `We may further assume that $y'w' \notin E(G)$ since otherwise $W(y')$ is not an independent set of $G$, which is a contradiction to Claim~\ref{claim:indep}.` If $y'z \in E(G)$ (or $y'w \in E(G)$) and the pre-chosen $W(y')$ picked $z$ instead of $z'$, then $W(y')$ need not contain the edge $z'w'$.
     - **Line 745 (Claim 4.6):** `If $w$ is adjacent to both $y'$ and $z'$, then $W(z')$ is not an independent set of $G$, which is a contradiction to Claim~\ref{claim:indep}.` Fails identically if $z'y \in E(G)$ or $z'w' \in E(G)$ and fixed $W(z')$ picks $y$ or $w'$.
   - **Constructive counterexample to literal line 706** (verified in `/tmp/d2aud/test_extra_checks.py`): On $V = \{0, \dots, 11\}$ with $M = \{01, 23, 45, 67, 89, 10\text{-}11\}$ ($x=0, y=2, y'=3, z=4, z'=5, w=6, w'=7$), take edges $M \cup \{02, 04, 06, 19, 1\text{-}11, 35, 57, 37, 34, 9\text{-}11\} \cup (\{2,4,6\} \times \{9,11\})$ (`22` edges). Then $M$ is a strong clique of size 6, $W(0) = \{2, 4, 6\}$, $W'(0) = \{3, 5, 7\}$ forms a triangle ($y'z', z'w', y'w' \in E$), and $N_G(y'=3) \cap V(M \setminus \{23\}) = \{4, 5, 7\}$. The valid maximum choice $W(3) = \{4, 7\}$ is an **independent set** (`4-7` is absent), contradicting literal line 706! (Meanwhile the alternate valid choice $W(3) = \{5, 7\}$ contains edge `5-7`, and $G$ itself contains $C_6$ `0-2-3-5-7-6-0`.)
   - **Fix:** State Claims 4.4 and 4.5 **universally over all valid transversals** $W \subseteq V(M \setminus \{xx'\}) \cap N_G(x)$ containing at most one endpoint of each edge in $M \setminus \{xx'\}$. Then Claim 4.4's proof works verbatim (if no valid transversal for $x$ contains a $P_3$, then Case 2 produces $r \in V(M \setminus \{xx', yy', zz'\}) \cap N_G(x)$ with $ry \in E(G)$, so $\{r, y, z\}$ *is* a valid transversal containing $P_3$, contradiction!), and lines 706 & 745 follow immediately from $\{z', w'\}$ and $\{y', w\}$ being valid transversals for $y'$ and $z'$.

3. **Defect L3 — Range typo (`line 748`) — FALSE AS WRITTEN (harmless typo):**
   - Verbatim (`line 748`): `Let $M'=M\setminus\{yy',zz',ww'\}$, so $|M'|=2m-3\geq 5$.`
   - At line 748, $m \ge 3$ has **not** yet been restricted to $m \ge 4$, so $|M'| = 2m - 3 \ge \mathbf{3}$, not $\ge 5$! In Subcase 1 (`line 751`), $m = 3$ is immediately handled by `xyw'wz'z` and $m \ge 4$ gives $|M'| \ge 5$; in Subcase 2 (`line 773`), $m = 3$ remains active and is explicitly handled by case (i) (`2m - 5 = 1`, $|M'| = 3$) on lines 781–788.

4. **Verification of ALL remaining steps of Lemma 4.3 (modulo L1–L3) — VERIFIED (with 4 compressed routine steps L4):**
   - **Claim 4.4 Part 1 (`lines 651–674`):** $P$ is a $(w, M')$-path of length $2m - 4 \ge 2$ (forces $r \in V(M') \setminus \{w, w'\}$ and $r' \notin V(P)$). All 4 cycles (`xyzw`, `x'xzw`, `r'xzw`, `r'x'xw` added to $P$) have length $(2m-4)+4 = 2m$ and disjoint internal vertices. Failure of path existence (via `obs:special` + `lem:path1` + the implicit $(w', M')$-path lift, **L4a**) leaves only $m = 3$, $M'$ $w$-special (`2m-5=2` impossible by parity); all 4 explicit $C_6$'s (`xrr's'swx`, `xr's'swzx`, `xx'rwzyx`, `xx'r's'swx`) are verified valid.
   - **Claim 4.4 Part 2 (`lines 678–695`):** All 3 cycles for $rx \notin E(G)$ (`x'xyz`, `r'xyz`, `r'x'xz` added to $P$) have length $2m$ and are valid. The "by symmetry" step at `line 686` (**L4b**) swaps $(x, x') \leftrightarrow (y, y')$, giving 3 valid $C_{2m}$'s (`r y' y x z`, `r r' y x z`, `r r' y' y z`) unless $ry \in E(G)$. Failure of path existence leaves only $m = 3$, $M'$ $z$-special of size 4, which indeed contains a $C_6$ (`z - a_1 - a_1' - a_2' - a_3' - a_3 - z`, **L4c**).
   - **Claim 4.5 (`lines 697–729`):** At $m = 3$, `xyy'z'w'wx` is a valid $C_6$. For $m \ge 4$, symmetry between $y$ and $w$ gives WLOG $yw' \in E(G)$. All 4 cycles (`xyy'z'w'`, `x'xzz'w'`, `r'xzz'w'`, `r'x'xyw'` added to $P$ of length $2m - 5$) have length $2m$ and are valid. Path failure (using **L4a** and $2m - 5 \ge 3$) forces $m = 4$ and $M'$ $w$-special of size 5, whose $K_4$ side $\{a_1', a_2', a_3', a_4'\}$ forces $W(a_1')$ to contain a triangle (even unambiguously, since $a_1' a_j \notin E(G)$ for $j \ge 2$!), giving $C_8$ by Claim 4.4 (**L4c**).
   - **Maximality / size bound (`lines 732–733`):** For any $vv' \in M$, $|W(v)| + |W(v')| \ge |M \setminus \{vv'\}| = 2m - 1 \implies \max(|W(v)|, |W(v')|) \ge m \ge 3$ (**L4d**, omitted 1-line proof; global maximality of $|W(x)|$ is never actually needed beyond $|W(x)| \ge m$).
   - **Claim 4.6 Subcase 1 (`lines 750–770`, $wz' \in E(G)$):** At $m = 3$, `xyw'wz'z` is a valid $C_6$. For $m \ge 4$, all 4 cycles (`zz'y'yx`, `z'ww'yx`, `r'zz'wx`, `r'z'y'yx` added to $P$ of length $2m - 5$) are valid $C_{2m}$'s. Path failure forces $m = 4$, $M'$ $x'$-special of size 5 $\implies C_8$ via Claim 4.4.
   - **Claim 4.6 Subcase 2 (`lines 773–790`, $wz' \notin E(G)$, so $w'z \in E(G)$):** Works for **all** $m \ge 3$ (at $m = 3$, $P = xr$ has length $2m - 5 = 1$!). All 4 cycles (`zz'y'yx`, `z'zw'wx`, `r'zw'wx`, `r'z'y'yx` added to $P$) are valid $C_{2m}$'s (checked explicitly at $m = 3$ as well as $m \ge 4$). Path failure (using **L4a**) has exactly 3 possibilities: (i) $m = 3$ and $x$ has no neighbors in $V(M') \setminus \{x, x'\}$ — all 4 explicit $C_6$'s (`yaa'x'b'by`, `xx'a'yw'wx`, `xx'a'y'z'zx`, `xx'a'ay'yx`) verified valid; (ii) $2m - 5 = 2$ (impossible by parity); (iii) $m = 4$ and $M'$ $x'$-special of size 5 $\implies G[W'(x')]$ contains $K_4 \supseteq P_3 \implies C_8$ by Claim 4.5 (unambiguous even for fixed $W(x')$).
   - **Final bipartite step (`lines 793–801`):** With corrected $W(x)$ (Defect L1), $W(x) \cap W'(x) = \emptyset$, $x \notin W(x) \cup W'(x)$, and both $W(x), W'(x)$ are independent sets, so $G[W(x) \cup W'(x)]$ is bipartite. Applying `lem:matching:path` to $m$ edges $\{u_1u_1', \dots, u_mu_m'\} \subseteq M$ gives alternating $P_{2m}$ $u_1u_1'\dots u_mu_m'$; dropping $u_m'$ and adding $u_mx, xu_1$ yields a valid $C_{2m}$.

### 1.4 Empirical & Stress-Test Evidence for CCKP Lemma 4.3 (`k = 3`, `k = 4`, Small `C6`-Free Graphs)

From `/tmp/d2aud/test_cckp_lemma43.py` and `/tmp/d2aud/test_extra_checks.py` (all zero violations):

1. **Direct stress tests of Lemma 4.3 (`lem:matching`):**
   - $m = 2$ ($|M| = 4$): **`544 / 4,096`** minimal strong-clique matchings are $C_4$-free (confirming $2m \ge 6$ is necessary).
   - $m = 3$ ($|M| = 6$, 12 vertices): **`0 / 10,000`** random minimal strong-clique matchings (1 cross-edge per pair) are $C_6$-free; **`200`** adversarial hill-climbing restarts minimizing $\#C_6$ never achieved fewer than **`16`** $C_6$'s (`0` counterexamples).
   - $m = 4$ ($|M| = 8$, 16 vertices): **`0 / 1,000`** random minimal strong-clique matchings are $C_8$-free.
2. **All known extremal witnesses (`RESULT_A`, `RESULT_B4`, `RESULT_D5`, `d4/`, `NEXT_STRC6.md`):**

| Witness Graph | $n$ | $|E|$ | $\Delta$ | Forb. $C_{2k}$ | $\omega'_2(G)$ | $\mu(\text{max SC})$ | $\max \mu(\text{any SC})$ | Bound $2k-1$ |
|---|---:|---:|---:|---|---:|---|---:|---:|
| $C_5$ | 5 | 5 | 2 | $C_6$ | 5 | `[2]` | 2 | $\le 5$ |
| $\Delta = 3, \omega'_2 = 8$ ex. 1 (`probe_a2`) | 7 | 9 | 3 | $C_6$ | 8 | `[3]` | 3 | $\le 5$ |
| $\Delta = 3, \omega'_2 = 8$ ex. 2 (`probe_a2`) | 8 | 10 | 3 | $C_6$ | 8 | `[4]` | 4 | $\le 5$ |
| $G_3$ ([d4t11_witness.json](file:///workspace/research/STRC6/d4/d4t11_witness.json) & formula) | 8 | 11 | 4 | $C_6$ | 11 | `[4]` | 4 | $\le 5$ |
| Hairy $K_4$ ($\Delta = 4 / \Delta = 5$) | 8 / 12 | 10 / 14 | 4 / 5 | $C_6$ | 10 / 14 | `[4]` | 4 | $\le 5$ |
| $G_3^{(1)}$ ($\Delta = 5$) / $G_3^{(2)}$ ($\Delta = 6$) | 11 / 14 | 15 / 19 | 5 / 6 | $C_6$ | 15 / 19 | `[4]` | 4 | $\le 5$ |
| Hairy $K_5$ ($\Delta = 5$ / $\Delta = 6$) | 10 / 15 | 15 / 20 | 5 / 6 | $C_6$ | 15 / 20 | **`[5]`** | **5** | $\le 5$ (sharp) |
| $G_4$ (`RESULT_A`, $k = 4$) | 12 | 22 | 6 | $C_8$ | 22 | `[6]` | 6 | $\le 7$ |
| Hairy $K_7$ ($k = 4$) | 14 | 28 | 7 | $C_8$ | 28 | **`[7]`** | **7** | $\le 7$ (sharp) |

3. **Brute-force & maximal $C_6$-free graph sweeps ($\Delta \le 4, 5$):**
   - **Exhaustive graph atlas ($n \le 7$):** all `411` $C_6$-free graphs with $\Delta \le 4$ ($\max \omega'_2 = 10, \max \mu = 3$) and all `515` with $\Delta \le 5$ ($\max \omega'_2 = 12, \max \mu = 3$): **`0` violations** of $\mu \le 5$.
   - **Random maximal $C_6$-free graphs ($n = 8..14$):** `840` graphs at $\Delta \le 4$ ($\max \omega'_2 = 11, \max \mu(\text{max SC}) = 4, \max \mu(\text{any SC}) = 4$) and `840` graphs at $\Delta \le 5$ ($\max \omega'_2 = 15, \max \mu(\text{max SC}) = 5, \max \mu(\text{any SC}) = 5$): **`0` violations**.
   - **Adversarial matching-seeded $C_6$-free search ($n = 10..12$, `450` trials per $\Delta$):** seeded with size-5/6 matchings and greedily maximizing strong-clique cross-edges while preserving $C_6$-freeness: peaked at $\mu = 4$ for $\Delta \le 4$ and $\mu = 5$ for $\Delta \le 5$ (hairy $K_5$); **`0` violations** of $\mu \le 5$.

**Lemma Verdict:** **`PROVED WITH CORRECTIONS`**

---

## Part 2: Adversarial Audit of `NEXT_STRC6.md` §D.2 Proof Sketch (Steps 1–7)

Every step of [NEXT_STRC6.md](file:///workspace/research/STRC6/NEXT_STRC6.md) §D.2 (`lines 226–254`) and §D.3 (`lines 255–268`) was audited algebraically, tested for edge cases (including $V(G) \setminus V(H) \ne \emptyset$, $\Delta(G) < \Delta$, $|V(H)| < 2k - 1$, non-unique Tutte–Berge minimizers), and stress-tested computationally in `/tmp/d2aud/test_sketch_steps.py`.

### 2.1 Step-by-Step Audit Table

#### Step 1 (`line 228`, $\mu(H) \le 2k - 1$ via CCKP Lemma 4.3): **VERIFIED (conditional on corrected Lemma 4.3)**
- If $H = G[S]$ has a matching $M$ of size $\ge 2k$, any $2k$-edge subset $M_0 \subseteq M$ is a matching and strong clique of $G$; by corrected CCKP Lemma 4.3 ($2k \ge 6$), $G$ contains $C_{2k}$, contradiction. Does not depend on $H$ being maximum or on $V(G) \setminus V(H) = \emptyset$.

#### Step 2 (`lines 229–232`, Tutte–Berge decomposition & convexity bound): **VERIFIED**
- **Tutte–Berge identity:** $\mu(H) = \frac{1}{2} \min_{U \subseteq V(H)} (|V(H)| + |U| - \mathrm{odd}(H - U)) = \min_{U \subseteq V(H)} \bigl(|U| + \sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)|/2 \rfloor\bigr)$, since $|V(C)| - \mathbf{1}_{|V(C)|\text{ odd}} = 2 \lfloor |V(C)|/2 \rfloor$ for every component $C$. Verified on `500` random graphs (`0` failures).
- **Convexity / superadditivity bound:** Setting $t_C := \lfloor |V(C)|/2 \rfloor$, every component has $|V(C)| \le 2t_C + 1$ and $|E(C)| \le f(t_C) := \binom{2t_C + 1}{2} = 2t_C^2 + t_C$ (exact $0$ when $t_C = 0$, since $|V(C)| = 1$). Because $f(0) = 0$, $f$ is strictly increasing on $\mathbb{Z}_{\ge 0}$, and $f(a + b) - f(a) - f(b) = 4ab \ge 0$, we have $\sum_C f(t_C) \le f(\sum_C t_C) \le f(2k - 1 - |U|)$. *(Minor expository note: the phrase "By convexity" implicitly uses $f(0) = 0$ and monotonicity, i.e. superadditivity.)* Verified over all integer partitions of $T \le 10$ and all `500` random graphs (`0` failures).

#### Step 3 (`lines 233–237`, Case $|U| \le 2k - 2$ & threshold $\Delta \ge 13$ at $k = 3$): **VERIFIED**
- Every edge of $H$ touching $U$ contributes $\ge 1$ to $\sum_{u \in U} \deg_H(u) \le |U|\Delta$ (since $\deg_H(u) \le \deg_G(u) \le \Delta$). Putting $d := 2k - 1 - |U| \in \{1, \dots, 2k - 1\}$:
  $$|U|\Delta + \binom{2d + 1}{2} \le (2k - 1)\Delta - \binom{2k - 1}{2} \iff \Delta \ge g(d) := 2d + 1 + \frac{(2k - 1)(k - 1)}{d}.$$
- Since $g''(d) = \frac{2(2k-1)(k-1)}{d^3} > 0$, $g$ is strictly convex on $[1, 2k - 1]$, so its maximum occurs at $d = 1$ ($g(1) = 2k^2 - 3k + 4$) or $d = 2k - 1$ ($g(2k - 1) = 5k - 2$). Moreover $g(1) - g(2k - 1) = 2(k - 1)(k - 3) \ge 0$ for all $k \ge 3$, so $\max_{1 \le d \le 2k - 1} g(d) = 2k^2 - 3k + 4$ for all $k \ge 3$.
- **Recomputed thresholds:**
  - $k = 3$: per-$d$ thresholds for $d = 1, 2, 3, 4, 5$ ($|U| = 4, 3, 2, 1, 0$) are **`[13, 10, 11, 12, 13]`**, maximum **`13`** (matches claimed $\Delta \ge 13$!).
  - $k = 4, 5, 6$: **`24, 39, 58`** (verified exact match against $2k^2 - 3k + 4$ for all $k \in \{3, \dots, 20\}$).
- **Step-counterexamples when $\Delta \le 12$ ($k = 3$):** Ignoring $C_6$-freeness, Step 3's raw inequality fails at $\Delta = 12$ ($5\Delta - 10 = 50$) both at $|U| = 4$ ($H - U = K_3$, $|E(H)| = 4 \cdot 12 + 3 = 51 > 50$) and at $|U| = 0$ ($H = K_{11}$, $|E(H)| = 55 > 50$). Thus $\Delta \ge 13$ is **exact** for the raw Step 3 bound.
- **Minor non-essential remark check (`line 237` parenthetical — GAP/IMPRECISE in speculative remark only):** Line 237 states *"Using exact $\mathrm{ex}(n, C_6)$ on $H - U$ drops $|U| \in \{0, 1, 2\}$ below $\Delta \ge 8$, leaving only $|U| = 4$ at $13$"*. Exact check: $\mathrm{ex}(5, C_6) = 10$ ($K_5$), $\mathrm{ex}(7, C_6) = 13$ ($K_5 + K_3$ sharing 1 vertex), $\mathrm{ex}(9, C_6) \ge 20$ (two $K_5$'s sharing 1 vertex, verified $C_6$-free), $\mathrm{ex}(11, C_6) \ge 23$ ($K_5 + K_5 + K_3$ sharing 1 vertex, verified $C_6$-free). This yields $|U| = 4 \to 13$, $|U| = 3 \to \mathbf{10}$ (does **not** drop below 10 because $K_5$ is $C_6$-free!), $|U| = 2 \to \mathbf{8}$, $|U| = 1 \to \ge \mathbf{8}$, $|U| = 0 \to \ge 7$. This does **not** affect the $\Delta \ge 13$ proof in any way.

#### Step 4 (`lines 238–241`, Case $|U| = 2k - 1$ vertex-cover accounting): **VERIFIED**
- $|U| = 2k - 1$ forces $\sum t_C = 0$, so every component of $H - U$ has size $1$; hence $I := V(H) \setminus U$ is an independent set in $H$ (not necessarily in $G$).
- Every edge of $H$ has both endpoints in $V(H) = U \sqcup I$, so $|E(H)| = \sum_{x \in U} \deg_H(x) - |E(H[U])|$. Substituting $\deg_H(x) = \Delta - s_x$ and $|E(H[U])| = \binom{2k-1}{2} - m_G - m_{\mathrm{ex}}$ gives
  $$|E(H)| = (2k - 1)\Delta - \binom{2k - 1}{2} + m_G + m_{\mathrm{ex}} - s,$$
  so beating $(2k-1)\Delta - \binom{2k-1}{2}$ requires $m_G + m_{\mathrm{ex}} - s \ge 1$.
- Even when $V(G) \setminus V(H) \ne \emptyset$ or $E_G(U, I) \setminus E_H(U, I) \ne \emptyset$, we have $\Delta \ge \deg_G(x) \ge \deg_H(x) + \deg_{G[U]\setminus H[U]}(x)$, so $s_x \ge \deg_{G[U]\setminus H[U]}(x)$ for every $x \in U$. Summing over $U$ yields $s \ge 2m_{\mathrm{ex}}$. Combining with $m_G + m_{\mathrm{ex}} - s \ge 1$ gives **$m_G \ge m_{\mathrm{ex}} + 1 \ge 1$**, and $s \le m_G + m_{\mathrm{ex}} - 1 = \binom{2k-1}{2} - |E(H[U])| - 1 \le \binom{2k-1}{2} - 1$. Completely airtight.

#### Step 5 (`lines 242–247`, Bipartite $C_{2k}$ & common-neighborhood lower bound): **VERIFIED**
- For any non-edge $uv \notin E(G[U])$, $A := (N_H(u) \cap I) \setminus N_G(v)$ and $B := (N_H(v) \cap I) \setminus N_G(u)$ are disjoint subsets of $I$ (if $w \in A \cap B$ then $w \in N_H(u) \subseteq N_G(u)$, contradicting $w \notin N_G(u)$) and disjoint from $\{u, v\} \subseteq U$.
- For any $a \in A, b \in B$, $ua, vb \in E(H)$ are vertex-disjoint edges of the strong clique $E(H)$, while $uv, ub, va \notin E(G)$, forcing **$ab \in E(G)$**.
- If $|A| \ge k - 1$ and $|B| \ge k - 1$ (with $k \ge 3$, so $k - 1 \ge 2$), the walk $u - a_1 - b_1 - v - b_2 - a_2 - b_3 - a_3 - \dots - b_{k-1} - a_{k-1} - u$ uses $2 + 2(k - 1) = 2k$ distinct vertices and $2k$ edges of $G$, giving $C_{2k}$, contradiction.
- Hence $\min(|A|, |B|) \le k - 2$. Since $(N_H(u) \cap I) \setminus A \subseteq S_u \cap S_v$ and $(N_H(v) \cap I) \setminus B \subseteq S_u \cap S_v$ (where $S_x := N_G(x) \cap I$, $|S_x| \le \Delta - \deg_{G[U]}(x)$), we get
  $$|S_u \cap S_v| \ge \min(|N_H(u) \cap I|,\; |N_H(v) \cap I|) - (k - 2) = \Delta - \max\bigl(s_u + \deg_{H[U]}(u),\; s_v + \deg_{H[U]}(v)\bigr) - (k - 2).$$
- Writing $s_x = \deg_{G[U]\setminus H[U]}(x) + e_x$ ($e_x \ge 0$, $\sum e_x = s - 2m_{\mathrm{ex}} \le m_G - m_{\mathrm{ex}} - 1$) yields the exact cancellation **$s_x + \deg_{H[U]}(x) = e_x + \deg_{G[U]}(x)$**. Also valid even when $|N_H(u) \cap I| < k - 2$ (RHS $< 0 \le |S_u \cap S_v|$).
- **Computational check:** `0` failures over `1,500` randomized tests for $k \in \{3, 4, 5\}$ (explicitly verifying the $C_{2k}$ walk whenever $|A|, |B| \ge k - 1$).

#### Step 6 (`lines 248–251`, Component bound in $\overline{G[U]}$ via $K_{k, k} \supseteq C_{2k}$): **VERIFIED**
- Every vertex $z$ in a $k$-vertex subtree $T \subseteq \overline{G[U]}$ has $\deg_T(z) \ge 1$, so $\deg_{G[U]}(z) \le (2k - 1) - 2 = 2k - 3$.
- For any edge $xy \in E(T)$ ($xy \notin E(G[U])$),
  $$|S_x \setminus S_y| = |S_x| - |S_x \cap S_y| \le (\Delta - \deg_{G[U]}(x)) - \bigl(\Delta - \max(e_x + \deg_{G[U]}(x), e_y + \deg_{G[U]}(y)) - (k - 2)\bigr) \le s + (2k - 3) + (k - 2) = s + 3k - 5 =: C.$$
- Orienting $T$ away from root $v_1$, every element of $S_{v_1} \setminus \bigcap_{v \in V(T)} S_v$ leaves $S_p$ across at least one oriented edge $(x \to y)$ of $T$, so
  $$\left|\bigcap_{v \in V(T)} S_v\right| \ge |S_{v_1}| - (k - 1)C \ge \bigl(\Delta - s - (2k - 3)\bigr) - (k - 1)(s + 3k - 5) = \Delta - ks - (3k^2 - 6k + 2).$$
  This is $\ge k$ whenever $\Delta \ge ks + 3k^2 - 5k + 2$, in particular for all $\Delta \ge k\bigl((2k-1)(k-1) - 1\bigr) + 3k^2 - 5k + 2$ (`41, 110, 227, 404` for $k = 3, 4, 5, 6$). Then $V(T) \subseteq U$ and $\bigcap_{v \in V(T)} S_v \subseteq I$ (disjoint from $U$) form $K_{k, k} \supseteq C_{2k}$ in $G$, contradiction!
- **Independent verification of §D.3 exact $k = 3$ $|U| = 5$ threshold (`lines 257–260`):** Independently enumerated all `34` non-isomorphic 5-vertex graphs (verified $\sum 5!/|\mathrm{Aut}(G)| = 1,024$), all $H[U] \subseteq G[U]$ with $m_{\mathrm{ex}} \le m_G - 1$, and all feasible slack vectors:
  - Using ONLY Steps 6–7 ($K_{3,3}$ via $P_3$ in $\overline{G[U]}$ and Hamiltonian $u$-$v$ path in $G[U]$): **every configuration is refuted for $\Delta \ge 12$** (`0` survivors at $\Delta = 12$; `4` symmetric survivors at $\Delta = 11$, all $G[U] = K_4 \sqcup \{4\}$ with $m_G = 4, m_{\mathrm{ex}} = 0$ and $s = (0,1,1,1,0)$ up to $K_4$-symmetry — confirming `NEXT_STRC6.md` line 259 identically!).
  - **Step-counterexample to Step 6 at $\Delta = 11$:** For $G[U] = K_4 \sqcup \{4\}$, $s = (0,1,1,1,0)$, the $P_3$ `0-4-1` in $\overline{G[U]}$ only guarantees $|S_4 \cap S_0 \cap S_1| \ge (\Delta - 4) + (\Delta - 5) - \Delta = \Delta - 9 = 2 < 3$ at $\Delta = 11$.
  - Adding the 2-vertex-in-$I$ cycles (`u - x - a - b - c - y - u` and `a - b - x - c - d - y - a`, verifying line 259's `4 - x - 0 - 2 - 1 - y - 4` at $\Delta \ge 7$!) drops the exact $|U| = 5$ threshold from $\Delta \ge 12$ down to **$\Delta \ge 9$** (sole survivors at $\Delta = 8$: $E(G[U]) = \emptyset$, $m_G = 10$).
- **Computational check:** `0` algebraic or tree-union-bound failures over `1,800 + 1,800` randomized tests for $k \in \{3, \dots, 11\}$.

#### Step 7 (`lines 252–253`, Ore 1963 Hamiltonian-connectedness & closing $C_{2k}$): **VERIFIED (with 1-line omitted arithmetic check)**
- Since every component of $\overline{G[U]}$ has size $\le k - 1$, every $x \in U$ has $\deg_{\overline{G[U]}}(x) \le k - 2$, hence $\deg_{G[U]}(x) \ge (2k - 2) - (k - 2) = k$. For all $x \ne y \in U$, $\deg_{G[U]}(x) + \deg_{G[U]}(y) \ge 2k = |U| + 1$.
- **Ore (1963) proof audited line-by-line:** If $F$ on $n \ge 3$ vertices satisfies $\deg(x) + \deg(y) \ge n + 1$ for all nonadjacent $x \ne y$ yet is not Hamiltonian-connected, let $F' \supseteq F$ be edge-maximal non-Hamiltonian-connected; pick $xy \notin E(F')$. Then $F' + xy$ has a Hamiltonian $u$-$v$ path $P = v_1 \dots v_n$ ($v_1 = u, v_n = v$) using $xy = v_i v_{i+1}$ (note $\{x, y\} \ne \{u, v\}$ since $n \ge 3$). Let $A := \{j \in \{1, \dots, n - 1\} : v_j \in N_{F'}(v_i)\}$ and $B := \{j \in \{1, \dots, n - 1\} : v_{j+1} \in N_{F'}(v_{i+1})\}$. Then $i \notin A \cup B$, $i - 1 \notin B$, $i + 1 \notin A$, so $A \cup B \subseteq \{1, \dots, n - 1\} \setminus \{i\}$ (size $n - 2$), while $|A| + |B| \ge \deg_{F'}(v_i) + \deg_{F'}(v_{i+1}) - 2 \ge n - 1 > n - 2$. Picking $j \in A \cap B$ gives a Hamiltonian $u$-$v$ path in $F'$ via reversing $v_{j+1} \dots v_i$ (if $j \le i - 2$) or $v_{i+1} \dots v_j$ (if $j \ge i + 2$), contradiction.
- **Exhaustive check of Ore (1963):** Verified on all `26 / 1,024` Ore graphs at $n = 5$, all `406 / 32,768` Ore graphs at $n = 6$, and all `13` non-isomorphic graphs at $n = 7$ whose complement has max component size $\le 3$ (`0` failures).
- **Closing $C_{2k}$ & omitted 1-line check of $|S_u \cap S_v| \ge 1$:** Since $m_G \ge 1$, pick $uv \notin E(G[U])$. A Hamiltonian $u$-$v$ path in $G[U]$ has length $2k - 2$ ($2k - 1$ vertices); any $x \in S_u \cap S_v \subseteq I$ ($x \notin U$) closes a $C_{2k}$. Line 253 states *"since $|S_u \cap S_v| \ge 1$"* without writing out the arithmetic check:
  - General $k$: $|S_u \cap S_v| \ge \Delta - (s + 2k - 3) - (k - 2) = \Delta - s - 3k + 5 \ge 1 \iff \Delta \ge s + 3k - 4$. At Step 6's threshold $\Delta \ge ks + 3k^2 - 5k + 2$, the margin is $(k - 1)s + 3k^2 - 8k + 6 \ge 9 > 0$ for all $k \ge 3$!
  - Exact $k = 3$: When $\max\text{comp}(\overline{G[U]}) \le 2$ and $m_G \ge 1$, $G[U]$ is $K_5 - e$ ($m_G = 1 \implies s = 0, |S_u \cap S_v| \ge \Delta - 4 \ge 1$ for $\Delta \ge 5$) or $K_5 - 2K_2$ ($m_G = 2 \implies \sum e_x \le 1$, so $|S_u \cap S_v| \ge \Delta - 5 \ge 1$ for $\Delta \ge 6$ and $\ge \Delta - 4 \ge 1$ on the zero-slack non-edge for $\Delta \ge 5$).

### 2.2 Consistency Check Against `RESULT_A`, `RESULT_B4`, `RESULT_D5`, and Known Data

Does the conclusion of `NEXT_STRC6.md` §D.2 ($\omega'_2(G) \le (2k-1)(\Delta - k + 1)$ for $k = 3, \Delta \ge 13$ and for $k \ge 3, \Delta \ge \Delta_0(k)$) contradict any verified result or known witness? **NO:**

1. **`RESULT_A` ($G_k$ at $\Delta = 2k - 2$, specifically $G_3$ at $\Delta = 4$ with $\omega'_2(G_3) = 11 > 10$):**
   - $G_3$ has $\mu(G_3) = 4 = 2k - 2$ (optimal Tutte–Berge $|U| \in [0, 4]$; specifically $U = \{u, v, w_1, w_2\}$ of size 4 with independent $H - U$), so $G_3$ NEVER enters the $|U| = 5$ case (Steps 4–7). It sits in Step 3 ($|U| \le 4$), which requires $\Delta \ge 13$ (or $\Delta \ge 10$ even with $|E(H - U)| = 0$), whereas $G_3$ has $\Delta = 4$. No contradiction.
   - Similarly $G_k$ at $\Delta = 2k - 2$ has $\mu(G_k) = 2k - 2$, sitting in Step 3 ($|U| \le 2k - 2$) where $\Delta = 2k - 2 < 2k^2 - 3k + 4$.
2. **`RESULT_B4` ($\Delta \le 4 \implies \omega'_2 \le 11$):** At $\Delta \ge 13$, $5\Delta - 10 \ge 55 \ge 11$; consistent.
3. **`RESULT_D5` ($\Delta \le 5 \implies \omega'_2 \le 15$, sharp via hairy $K_5$ and $G_3^{(1)}$):**
   - Hairy $K_5$ (at any $\Delta \ge 5$) has $\mu = 5$, $|U| = 5$ ($G[U] = K_5$), $m_G = m_{\mathrm{ex}} = s = 0$, giving $|E(H)| = 5\Delta - 10$ with $m_G + m_{\mathrm{ex}} - s = 0$ (equality, never triggering $m_G \ge 1$).
   - $G_3^{(t)}$ ($\Delta = 4 + t$) has $\mu = 4$ and $|E| = 4\Delta - 5 \le 5\Delta - 10$ for all $\Delta \ge 5$ (tie at $\Delta = 5$, strictly smaller for $\Delta \ge 6$).
4. **Small $\Delta \in \{1, 2, 3\}$ ($K_2, C_5$, $\Delta = 3$ witness $\omega'_2 = 8$):** All have $\Delta \le 3 < 13$ and $\mu \le 4$; no contradiction.

**Sketch Verdict:** **`SOUND`**

---

## Conditions for Advancing to Step D3 (Lean Formalization)

1. **Formalize the corrected CCKP Lemma 4.3 directly inside Lean** (do not cite arXiv `2003.10139v1` as an external axiom):
   - Fix **Defect L1**: define valid transversals inside $V(M \setminus \{xx'\}) \cap N_G(x)$ (excluding $x'$).
   - Fix **Defect L2**: quantify Claims 4.4 and 4.5 over *all* valid transversals $W \subseteq V(M \setminus \{xx'\}) \cap N_G(x)$, not a single pre-chosen $W(x)$.
   - Fix **Defect L3**: use $|M'| = 2m - 3 \ge 3$ at the Claim 4.6 split.
   - Supply explicit proofs of **Observation 4.1** and the **$(v', M^*)$-path lifting helper** (`L4a`).
2. **In Steps 2 and 7**, include the 1-line explicit checks for superadditivity ($f(0) = 0$) and $|S_u \cap S_v| \ge 1$.
3. **Do not rely on `NEXT_STRC6.md:237`'s parenthetical remark** about $\mathrm{ex}(n, C_6)$ dropping $|U| \in \{0, 1, 2\}$ strictly below $8$ or leaving only $|U| = 4$ above $8$ (in fact $|U| = 3$ stays at $10$ and $|U| \in \{1, 2\}$ sit at $\ge 8$).
4. **Publication caveat:** The paywalled JGT 2021 typeset version (`doi:10.1002/jgt.22693`) was not inspected; if CCKP Lemma 4.3 is cited externally rather than re-proved self-contained, someone with journal access should check whether Defects L1–L3 were already corrected in the published JGT text.

Verdict: PASS-WITH-CONDITIONS
