Write-up for formalization; NOT independently verified; no claim.

# Corrected Proof of CCKP Lemma 4.3 (`lem:matching`) for All $k \ge 3$ (v2)

- **Version:** v2, superseding [CORRECTED_PROOF.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF.md) (v1, unchanged, sha256 `43d777870908f33947a0a12904834a4d6b6123ec359e4fa4aab6e4458c89fce2`) by applying the 6 MINOR findings **M1–M6** from [CORRECTED_PROOF_REVIEW.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_REVIEW.md) (Verdict: PASS-WITH-CHANGES).
- **Primary Source Audited & Repaired:** E.-K. Cho, I. Choi, R. Kim, and B. Park, *"The strong clique number of graphs with forbidden cycles"*, arXiv:`2003.10139v1`, [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex) (specifically Section 2 Lemma 2.1 `lines 284–311` and Section 4 `lines 553–802`, especially Lemma 4.3 `lem:matching`, `lines 635–802`).
- **Audit Inputs:** [D2_AUDIT.md](file:///workspace/research/STRC6/D2_AUDIT.md) (§1.1–1.4), [D2B_AUDIT.md](file:///workspace/research/STRC6/D2B_AUDIT.md) (§1.1, §2.1(6), §4.1–4.2), [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md), and [RESULTS.md](file:///workspace/research/STRC6/d2b_runs/RESULTS.md) (supporting heuristic computations only).
- **Purpose:** Complete, self-contained, step-by-step human-readable proof of the corrected CCKP Lemma 4.3 for all $k \ge 3$, structured for direct line-by-line formalization in Lean 4 following [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md).
- **Notation note on $k$ vs. $m$:** In [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex), Observation 4.1 (`line 577`) and Lemma 4.2 (`line 589`) write $|M| = m$, whereas Lemma 4.3 (`line 637`) reuses $m$ to write $|M| = 2m \ge 6$ and $C_{2m}$ (even though Theorem 1.5 uses $C_{2k}$ with $k \ge 3$). Throughout this document, we use **$m = |M|$** in Observation 4.1 and Lemma 4.2, and **$k \ge 3$** ($|M| = 2k \ge 6$, cycle $C_{2k}$) in Lemma 4.3 and Claims 4.4–4.6, eliminating the symbol collision and matching [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md).

### Changes from v1

- **M1** (v1 `line 113` $\to$ v2 `line 123`): Narrowed the Claim 4.6 (`Main_2020_3_22.tex:745`) L2 failure condition to $z'y \in E(G)$ only, noting $z'w' \notin E(G)$ is already excluded at `line 744`.
- **M2** (v1 `lines 111, 121` $\to$ v2 `lines 121, 131`): Added the 1-sentence lift of the 12-vertex `line 706` L2 counterexample to all $k \ge 4$ (entering `line 706`'s $m \ge 4$ branch) and clarified that `line 686`'s gap arises only from gating the unconditional $r'xyz$ cycle on $rx \notin E(G)$ at `line 684`.
- **M3** (v1 `lines 177, 716, 719, 747` $\to$ v2 `lines 189–191, 730–734, 762`): Added Proposition 1.4 (`isCycle_exists_two_adj`) in Step 1 (updating §7.1 to `Step 1 (Props. 1.3–1.4)`), and separated `isMatchingSet_of_subgraph_isMatching` / `exists_subgraph_isMatching_of_isMatchingSet` in §7.1–§7.2 as Lean-API wrappers (`PLAN.md:97–107, 238`) rather than `"Exact match"` to §1.1(1–3).
- **M4** (v1 `lines 779, 781` $\to$ v2 `lines 795, 797`): Corrected the §8.2 verified cycle/tail count from `28` to `30 (19 glued tails + 11 explicit C_6's)` (re-verified in `/tmp/cpfix/check_v2.py`, noting `PLAN.md:49`'s `16 + 14` split) and polished the `D2_AUDIT.md` line citation (`§1.3–1.4`, `lines 140, 150` vs. `186–212`).
- **M5** (v1 `lines 234–237, 706` $\to$ v2 `lines 248–251, 720`): Inserted the 1-sentence witness-uniqueness step for $u \in A_x \implies xu' \notin E(G)$ in Proposition 3.2(1) (and aligned (2)–(3)), and fixed the Step 15 Corollary citation from Proposition 1.2(5) to strong-clique heredity (`§1.1(3)`) and Proposition 1.2(3).
- **M6** (v1 `line 755` $\to$ v2 `line 771`): Added Note **D8** in §7.2 flagging `PLAN.md:608–613`'s `§1.3` vs. `§2.3` signature cross-reference for `AuditTypes.lean` (20 listed theorems) and the shared `open scoped Classical` instance requirement on `cckp_lemma43_subgraph` (`PLAN.md:181`).

---

## 1. Exact Definitions and Theorem Statement

### 1.1 Graph-Theoretic Definitions

Let $G = (V, E)$ be a **simple undirected graph** (no loops and no parallel edges; $E$ is a set of $2$-element subsets $\{u, v\} \subseteq V$, written $uv$ or $vu$). We write $u \sim v$ or $uv \in E(G)$ for adjacency in $G$, and $N_G(v) := \{u \in V : uv \in E(G)\}$ for the open neighborhood of $v$. For $U \subseteq V$, $G[U]$ denotes the induced subgraph of $G$ on vertex set $U$.

1. **Line graph and edge distance:** The *line graph* $L(G)$ has vertex set $E(G)$, where two distinct edges $e_1, e_2 \in E(G)$ are adjacent in $L(G)$ iff $e_1 \cap e_2 \neq \emptyset$. The *distance* $\operatorname{dist}_{L(G)}(e_1, e_2) \in \mathbb{N} \cup \{\infty\}$ is the minimum length of a walk from $e_1$ to $e_2$ in $L(G)$ (with $\operatorname{dist}_{L(G)}(e, e) = 0$).
2. **Strong adjacency and strong clique:** Two edges $e_1, e_2 \in E(G)$ are *strongly adjacent*, written $\operatorname{StrongAdj}_G(e_1, e_2)$, if
   $$\exists a \in e_1,\; \exists b \in e_2,\quad (a = b \;\lor\; ab \in E(G)).$$
   By Step 1 below, $\operatorname{StrongAdj}_G(e_1, e_2) \iff \operatorname{dist}_{L(G)}(e_1, e_2) \le 2$. A finite subset $C \subseteq E(G)$ is a **strong clique** of $G$ if $\operatorname{dist}_{L(G)}(e_1, e_2) \le 2$ (equivalently $\operatorname{StrongAdj}_G(e_1, e_2)$) for all $e_1, e_2 \in C$.
3. **Matching and "matching $M$ in a strong clique $C$":** A finite edge set $M \subseteq E(G)$ is an *(ordinary) matching* of $G$ if any two distinct edges in $M$ are vertex-disjoint:
   $$\forall e_1, e_2 \in M,\; \forall v \in V,\quad (v \in e_1 \land v \in e_2) \implies e_1 = e_2$$
   (equivalently, pairwise distance $\ge 2$ in $L(G)$). Note that this is an *ordinary* matching, **not** an induced matching (which requires pairwise distance $\ge 3$ in $L(G)$ and can intersect a strong clique in at most $1$ edge). A *matching $M$ in a strong clique $C$* simply means a matching $M$ with $M \subseteq C$; because strong-cliquehood is hereditary under taking subsets, any matching $M \subseteq C$ is itself both a matching of $G$ and a strong clique of $G$.
4. **Vertex set $V(M)$ and mate involution $v'$:** For a matching $M$ of $G$, define $V(M) := \bigcup_{e \in M} e$. Since $G$ is loopless and edges in $M$ are pairwise vertex-disjoint, $|V(M)| = 2|M|$. For every $v \in V(M)$, there is a unique edge $e_v \in M$ containing $v$ and a unique vertex $v' = \operatorname{mate}_M(v) \in V(M)$ such that $e_v = vv' \in M$.
5. **Simple path and cycle $C_{2k}$:** For $\ell \ge 1$, a *simple path* of length $\ell$ (a $P_{\ell+1}$) in $G$ is a sequence of $\ell + 1$ pairwise distinct vertices $v_0 v_1 \dots v_\ell$ with $v_i v_{i+1} \in E(G)$ for all $0 \le i \le \ell - 1$. For $n \ge 3$, a *cycle of length $n$* (a $C_n$) in $G$ is a subgraph isomorphic to the $n$-vertex cycle, i.e., a sequence of $n$ pairwise distinct vertices $v_0, v_1, \dots, v_{n-1} \in V(G)$ such that $v_i v_{(i+1) \bmod n} \in E(G)$ for all $0 \le i \le n - 1$ (written $v_0 v_1 \dots v_{n-1} v_0$). Chords are allowed ($C_{2k}$ need not be induced), matching CCKP `line 83` ("$F$-free means does not contain a subgraph isomorphic to $F$") and Mathlib `SimpleGraph.Walk.IsCycle`.
6. **$(x, M)$-path (`Main_2020_3_22.tex:556–558`):** Let $M$ be a matching of $G$ and $x \in V(M)$. An *$(x, M)$-path* of length $\ell \ge 1$ ending at $r \in V(M)$ is a simple path $P = v_0 v_1 \dots v_\ell$ in $G[V(M)]$ such that:
   - **(P1)** $v_0 = x$ and $v_\ell = r$ (with $\ell \ge 1$);
   - **(P2)** the last edge $v_{\ell-1} v_\ell \notin M$;
   - **(P3)** for every pair of distinct vertices $u, v \in V(P)$, if $uv \in M$, then $uv \in E(P)$ (i.e., whenever both endpoints of an edge of $M$ lie on $P$, they appear consecutively on $P$).
7. **$x$-special matching (`Main_2020_3_22.tex:562–565` & coordinate-free form):** Let $M$ be a matching of $G$ and $x \in V(M)$. Set $M_x := M \setminus \{xx'\}$ and
   $$A_x(M) := \{u \in V(M_x) : xu \in E(G)\}.$$
   We say that $M$ is **$x$-special** if the following four conditions hold:
   - **(S1) (`mate_isolated`):** $\forall u \in V(M),\; x'u \in E(G) \implies u = x$;
   - **(S2) (`unique_nbr_per_edge`):** $\forall e \in M_x,\; \exists u \in e,\; (xu \in E(G) \land xu' \notin E(G))$;
   - **(S3) (`a_deg_two`):** $\forall u \in A_x(M),\; \forall v \in V(M),\; uv \in E(G) \implies (v = x \lor v = u')$;
   - **(S4) (`b_clique`):** $\forall u, v \in A_x(M),\; u \neq v \implies u'v' \in E(G)$.

   We prove in Step 3 that (S1)–(S4) is **identical** to CCKP's indexed definition (`Main_2020_3_22.tex:562–564`): writing $M = \{x_1 x_1', \dots, x_m x_m'\}$ with $x_1 = x$ (and orienting each $x_i x_i'$ for $i \ge 2$ so $x_i \in A_x(M)$), for $1 \le i < j \le m$ we have $x_i x_j \in E(G) \iff i = 1$, $x_i' x_j' \in E(G) \iff i \ge 2$, and for all $1 \le i \neq j \le m$, $x_i x_j' \notin E(G)$. In other words, $G[V(M)]$ is obtained from $K_m$ on $\{x_1, x_2', \dots, x_m'\}$ by subdividing each edge $x_1 x_i'$ with $x_i$ ($2 \le i \le m$) and attaching a pendant edge $x_1 x_1'$ to $x_1$.
8. **Valid $x$-transversal (L1-corrected replacement for $W(x)$ at `Main_2020_3_22.tex:641–643`):** For a matching $M$ of $G$ and $x \in V(M)$, a *valid $x$-transversal* is a subset $W \subseteq V(M)$ such that:
   - **(T1)** $\forall u \in W,\; u \in V(M \setminus \{xx'\}) \land xu \in E(G)$ (in particular, $x, x' \notin W$);
   - **(T2)** $\forall u, v \in W,\; uu' = vv' \implies u = v$ (at most one endpoint from each edge of $M \setminus \{xx'\}$).

   For any valid $x$-transversal $W$, define $W' := \{u' : u \in W\}$.

### 1.2 Exact Statement of Corrected CCKP Lemma 4.3

> **Theorem (Corrected CCKP Lemma 4.3 — Positive Form).**  
> Let $k \ge 3$ be an integer, let $G = (V, E)$ be a simple graph, and let $M \subseteq E(G)$ be a finite matching of $G$ that is also a strong clique of $G$. If $|M| = 2k$, then $G$ contains a simple cycle $C_{2k}$ of length $2k$.

> **Corollary (Corrected CCKP Lemma 4.3 — Contrapositive Bound for Strong Cliques).**  
> Let $k \ge 3$ be an integer and let $G = (V, E)$ be a $C_{2k}$-free simple graph. For every finite strong clique $C \subseteq E(G)$ and every matching $M \subseteq C$ of $G$,
> $$|M| \le 2k - 1.$$

**Why no extra hypotheses are needed:**
- **No maximum-degree hypothesis ($\Delta(G)$ or $\Delta(G) \ge 1$):** Every step inspects only vertices in $V(M)$ and edges of $G[V(M)]$; $\Delta(G)$ is never used. (Notice $|M| = 2k \ge 6$ already implies $\Delta(G) \ge 1$ automatically in the positive form; in the contrapositive form, $|M| = 0 \le 2k - 1$ holds trivially when $\Delta(G) = 0$.)
- **No connectivity hypothesis:** Strong-cliquehood forces $G[V(M)]$ to lie inside a single connected component of $G$ (in fact, of diameter $\le 3$); any vertices or components outside $V(M)$ are never used.
- **No maximality hypothesis on $C$ or $M$, and no $E(H)$-minimality:** Neither strong-clique maximality nor matching maximality nor $E(H)$-minimality is ever used. In the contrapositive form, if $|M| \ge 2k$, passing to any $2k$-element subset $M_0 \subseteq M$ preserves both matching and strong-clique properties.
- **No finiteness hypothesis on $V(G)$:** Only finiteness of the matching $M$ (`M : Finset (Sym2 V)`) is needed, because $|V(M)| = 2|M| = 4k$ is finite and strong adjacency between edges in $M$ depends only on edges with both endpoints in $V(M)$. (CCKP assumes finite graphs globally; dropping finiteness of $V(G)$ is strictly more general and matches [PLAN.md §1.1](file:///workspace/research/STRC6/cckp43/PLAN.md#L27).)

---

## 2. Sharpness of Hypotheses and Bound

### 2.1 Counterexample at $k = 2$ (Why $k \ge 3$ Is Necessary)

For $k = 2$ ($2k = 4$, bound $|M| \le 3$), the lemma is **FALSE**.

**Construction:** Let $G_0$ be the $8$-vertex graph induced by an $x_1$-special matching of size $4$:
- $V(G_0) = \{x_1, x_1', x_2, x_2', x_3, x_3', x_4, x_4'\}$ (in `Sanity.lean`: `Fin 8` with $x_1 = 0, x_1' = 1, x_2 = 2, x_2' = 3, x_3 = 4, x_3' = 5, x_4 = 6, x_4' = 7$);
- $M_0 = \{x_1 x_1', x_2 x_2', x_3 x_3', x_4 x_4'\}$ ($|M_0| = 4 = 2 \cdot 2$);
- $E(G_0) = M_0 \cup \{x_1 x_2, x_1 x_3, x_1 x_4\} \cup \{x_2' x_3', x_3' x_4', x_2' x_4'\}$ ($10$ edges total).

**Proof of properties:**
1. *Matching of size $4$:* The four edges of $M_0$ are pairwise vertex-disjoint.
2. *Strong clique:* For $i \in \{2, 3, 4\}$, $x_1 x_i \in E(G_0)$ bridges $x_1 x_1'$ and $x_i x_i'$; for $2 \le i < j \le 4$, $x_i' x_j' \in E(G_0)$ bridges $x_i x_i'$ and $x_j x_j'$. Hence $\operatorname{dist}_{L(G_0)}(e_1, e_2) \le 2$ for all $e_1, e_2 \in M_0$.
3. *$G_0$ is $C_4$-free:* Suppose for contradiction that $C = v_0 v_1 v_2 v_3 v_0$ is a $C_4$ in $G_0$. Since $\deg_{G_0}(x_1') = 1$ while every vertex on a cycle has degree $\ge 2$, we have $x_1' \notin V(C)$.
   - *Case A ($x_1 \in V(C)$):* Since $N_{G_0}(x_1) \setminus \{x_1'\} = \{x_2, x_3, x_4\}$, the two neighbors of $x_1$ on $C$ are $x_i$ and $x_j$ for distinct $i, j \in \{2, 3, 4\}$. The fourth vertex $u$ of $C$ must be distinct from $x_1$ and adjacent to both $x_i$ and $x_j$. However, $N_{G_0}(x_i) \setminus \{x_1\} = \{x_i'\}$ and $N_{G_0}(x_j) \setminus \{x_1\} = \{x_j'\}$, which are disjoint since $i \neq j$. Contradiction.
   - *Case B ($x_1 \notin V(C)$):* In $G_0 - \{x_1, x_1'\}$, every vertex $x_i$ ($i \in \{2, 3, 4\}$) has degree $1$ (sole neighbor $x_i'$), so $x_2, x_3, x_4 \notin V(C)$. Thus $V(C) \subseteq \{x_2', x_3', x_4'\}$, contradicting $|V(C)| = 4 > 3$.
   Hence $G_0$ contains no $C_4$. $\square$

*(Supporting computation from [D2_AUDIT.md §1.2 & §1.4](file:///workspace/research/STRC6/D2_AUDIT.md#L123): in fact `544 / 4,096` minimal size-$4$ strong-clique matchings are $C_4$-free.)*

### 2.2 Sharpness Example for Every $k \ge 3$ (Why $|M| \le 2k - 1$ Is Tight)

For every integer $k \ge 3$, the bound $|M| \le 2k - 1$ cannot be strengthened to $2k - 2$.

**Construction ("hairy $K_{2k-1}$"):** Let $H_k$ be the graph on $4k - 2$ vertices $V(H_k) = A \sqcup B$ with $A = \{a_1, \dots, a_{2k-1}\}$ and $B = \{b_1, \dots, b_{2k-1}\}$ (in `Sanity.lean`: `Fin (4 * k - 2)` with $a_i = i$, $b_i = (2k - 1) + i$), and edge set
$$E(H_k) = \{a_i a_j : 1 \le i < j \le 2k - 1\} \cup M_k, \qquad M_k := \{a_i b_i : 1 \le i \le 2k - 1\}.$$

**Proof of properties:**
1. *Matching of size $2k - 1$:* The $2k - 1$ edges $a_i b_i$ ($1 \le i \le 2k - 1$) are pairwise vertex-disjoint.
2. *Strong clique:* Every edge of $M_k$ (indeed, every edge of $H_k$) has an endpoint in the clique $A$: for $1 \le i < j \le 2k - 1$, $a_i a_j \in E(H_k)$ bridges $a_i b_i$ and $a_j b_j$. Thus $M_k$ (and all of $E(H_k)$) is a strong clique of $H_k$.
3. *$H_k$ is $C_{2k}$-free:* Every vertex $b_i \in B$ has degree $1$ in $H_k$ (sole neighbor $a_i$). Every vertex $v$ on any simple cycle $C$ has two distinct neighbors on $C$, so $\deg_{H_k}(v) \ge 2$. Therefore $V(C) \cap B = \emptyset$, hence $V(C) \subseteq A$, giving $|V(C)| \le |A| = 2k - 1 < 2k$. In particular, $H_k$ contains no $C_{2k}$. $\square$

*(Remark: attaching $\Delta - (2k - 2) \ge 1$ pendant leaves to each vertex of $K_{2k-1}$ remains $C_{2k}$-free with maximum strong clique size $(2k-1)\Delta - \binom{2k-1}{2}$ and matching number $2k - 1$.)*

---

## 3. Defects in the Original Preprint and How This Proof Repairs Them

Independent audits ([D2_AUDIT.md §1.3](file:///workspace/research/STRC6/D2_AUDIT.md#L128-L185), [D2B_AUDIT.md §1.1 & §4](file:///workspace/research/STRC6/D2B_AUDIT.md#L41-L81)) identified three genuine errors/gaps (**L1–L3**) and four omitted/compressed steps (**L4a–d**) in [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex) (arXiv `2003.10139v1`). We record each departure from the preprint here and flag every repair again at the exact step where it occurs:

### 3.1 Defect L1 — `W(x)` Fails to Exclude `x'` (`Main_2020_3_22.tex:641–643`)
- **Preprint text:** *"For every $x \in V(M)$, let $W(x)$ be a maximum subset of $V(M) \cap N_G(x)$ such that $W(x)$ contains at most one endpoint of every edge in $M \setminus \{xx'\}$. Also define $W'(x) = \{w' \mid w \in W(x)\}$."*
- **Why broken:** Since $xx' \in M \subseteq E(G)$, we always have $x' \in V(M) \cap N_G(x)$, and the constraint only restricts edges in $M \setminus \{xx'\}$. Thus **every** maximum such subset is forced to contain $x'$, which puts $x = (x')' \in W'(x)$. This breaks vertex-distinctness and $|M'|$ counts in Claim 4.4 (`lines 652, 656`), Claim 4.5 (`line 704`), Claim 4.6 (`lines 748, 784`), and the final step (`line 800`).
- **Repair:** Restrict valid $x$-transversals strictly to $V(M \setminus \{xx'\}) \cap N_G(x) = (V(M) \setminus \{x, x'\}) \cap N_G(x)$ (Definition 1.1(8) above). Then $\{x, x'\}$, $W$, and $W'$ are always pairwise disjoint.

### 3.2 Defect L2 — Fixed-Choice Gap for `W(v)` (`Main_2020_3_22.tex:642, 686, 706, 745`)
- **Why broken:** Even after fixing L1, if a vertex $v \in V(M)$ is adjacent to *both* endpoints $u, u'$ of some edge $uu' \in M \setminus \{vv'\}$, a maximum valid $v$-transversal $W(v)$ is **not unique**. Fixing a single arbitrary $W(v)$ per vertex at `line 642` renders three deductions literally false:
  1. **Claim 4.4 (`line 686`):** After `If rx ∉ E(G)` (`line 684`) is bypassed when $rx \in E(G)$, the edge $r'x \in E(G)$ has not been excluded; if the pre-chosen $W(x)$ selected $r'$ instead of $r$, then $r \notin W(x)$ and $ryz$ is not a $P_3$ in $G[W(x)]$ (see [D2_AUDIT.md:167](file:///workspace/research/STRC6/D2_AUDIT.md#L167), [D2B_AUDIT.md:420–422](file:///workspace/research/STRC6/D2B_AUDIT.md#L420-L422)). *(Unlike `lines 706` and `745`, this gap arises only because `line 684` literally gates the $r'xyz$ cycle on $rx \notin E(G)$: in a $C_{2k}$-free graph, adding $r'xyz$ to $P$ unconditionally forces $r'x \notin E(G)$, which together with $rx \in E(G)$ would force $r \in W(x)$ for any maximum valid $W(x)$.)*
  2. **Claim 4.5 (`line 706`):** Asserts *"if $y'w' \in E(G)$, then $W(y')$ is not an independent set of $G$"*. If $y'z \in E(G)$ (or $y'w \in E(G)$), a pre-chosen maximum $W(y')$ may select $z$ instead of $z'$ and miss the edge $z'w'$.
  3. **Claim 4.6 (`line 745`):** Asserts *"if $w$ is adjacent to both $y'$ and $z'$, then $W(z')$ is not an independent set of $G$"*. Fails if $z'y \in E(G)$ and the pre-chosen $W(z')$ selects $y$ instead of $y'$, missing the edge $y'w$ (note $z'w' \notin E(G)$ is already excluded at `line 744`).

- **Explicit 12-vertex counterexample to literal `line 706` ([D2_AUDIT.md:170](file:///workspace/research/STRC6/D2_AUDIT.md#L170)):**  
  Let $V = \{0, 1, \dots, 11\}$ with $M = \{01, 23, 45, 67, 89, \{10,11\}\}$ ($k = 3$; label $x = 0, x' = 1, y = 2, y' = 3, z = 4, z' = 5, w = 6, w' = 7$), and edge set (22 edges):
  $$E = M \cup \{02, 04, 06, 19, 1\text{-}11, 35, 57, 37, 34, 9\text{-}11\} \cup (\{2, 4, 6\} \times \{9, 11\}).$$
  Direct verification:
  - *Strong clique:* `01` bridges to `23, 45, 67` via `02, 04, 06` and to `89, 10-11` via `19, 1-11`; `{23, 45, 67}` mutually bridge via triangle `35, 57, 37`; `{23, 45, 67}` bridge to `{89, 10-11}` via `{2, 4, 6} × {9, 11}`; `89` bridges to `10-11` via `9-11`.
  - *$W(x)$ and $W'(x)$:* $N_G(0) \cap V(M \setminus \{01\}) = \{2, 4, 6\}$, so the unique maximum valid $0$-transversal is $W(0) = \{2, 4, 6\}$, giving $W'(0) = \{3, 5, 7\}$ with $y'z' = 35$, $z'w' = 57$, and $y'w' = 37 \in E$.
  - *Failure of literal `line 706`:* $N_G(y') \cap V(M \setminus \{23\}) = N_G(3) \cap V(M \setminus \{23\}) = \{4, 5, 7\}$, hitting edges `45` (both endpoints) and `67` (only `7`). Thus the valid maximum choice $W(3) = \{4, 7\}$ has maximum size $2$ and is an **independent set** ($47 \notin E$), directly refuting literal `line 706`! (Meanwhile the alternate maximum choice $\{5, 7\}$ contains edge $57$, and $G$ itself contains $C_6 = 0\text{-}2\text{-}3\text{-}5\text{-}7\text{-}6\text{-}0$.) *(This 12-vertex example lifts trivially to any $k \ge 4$ — entering the $m \ge 4$ branch of `line 706` — by adding $2k - 6$ extra matching edges whose designated endpoints are mutually adjacent and adjacent to $\{1, 2, 4, 6, 9, 11\}$, leaving $W(0)$, $N_G(3)$, and the independence of $\{2, 4, 6\}$ and $W(3) = \{4, 7\}$ unchanged.)*

- **How this proof closes L2 completely:** We **never fix a single $W(v)$ per vertex**. Instead, we formulate and prove Claims 4.4, 4.5, and 4.6 directly in **transversal-free** form on $3$ or $4$ pairwise distinct edges of $M$:
  - **Claim 4.4(a):** any $4$-edge fan $(x; y, z, w)$ with $xy, xz, xw, yz, zw \in E(G)$ yields $C_{2k}$;
  - **Claim 4.4(b):** any $3$-edge triangle $(x, y, z)$ with $xy, xz, yz \in E(G)$ yields $C_{2k}$;
  - **Claim 4.5:** any $4$-edge fan $(x; y, z, w)$ with $xy, xz, xw, y'z', z'w' \in E(G)$ yields $C_{2k}$;
  - **Claim 4.6:** any $4$-edge fan $(x; y, z, w)$ with $xy, xz, xw, y'z' \in E(G)$ yields $C_{2k}$.

  All three trouble spots vanish immediately:
  - In Claim 4.4(b) (`line 686`), we force $rx, ry \in E(G)$ unconditionally and feed $(x; r, y, z)$ directly into Claim 4.4(a) (4 distinct edges).
  - In Claim 4.5 (`line 706`), $y'w' \in E(G)$ directly gives the 3-edge triangle $(y', z', w')$, triggering Claim 4.4(b).
  - In Claim 4.6 (`line 745`), $wy', wz' \in E(G)$ directly gives the 3-edge triangle $(z', y', w)$, triggering Claim 4.4(b).
  - The universal-over-all-valid-transversals versions (Corollaries 4.4, 4.5, 4.6) then follow in 3 lines each!

### 3.3 Defect L3 — Typo `$|M'| = 2m - 3 \ge 5$` (`Main_2020_3_22.tex:748`)
- **Preprint text:** At `line 748` (before branching into Subcase 1 vs. Subcase 2), CCKP writes *"Let $M' = M \setminus \{yy', zz', ww'\}$, so $|M'| = 2m - 3 \ge 5$."*
- **Why broken:** At `line 748`, $k \ge 3$ has not yet been restricted to $k \ge 4$, so $|M'| = 2k - 3 \ge 3$ (not $\ge 5$!). Indeed, Subcase 1 handles $k = 3$ explicitly at `line 751`, and Subcase 2 explicitly retains $k = 3$ (`|M'| = 3`, $2k - 5 = 1$) at `lines 781–788`.
- **Repair:** State $|M'| = 2k - 3 \ge 3$ in Step 12; split $k = 3$ vs. $k \ge 4$ (`|M'| ≥ 5`) only inside Subcase 1; keep Subcase 2 uniform for all $k \ge 3$.

### 3.4 Compressed / Omitted Steps L4a–d
- **L4a (`lines 607, 665, 688, 723, 765, 780`):** Six places implicitly lift a $(v', M^*)$-path of length $L - 1$ to a $(v, M^*)$-path of length $L$ when $v$ has no neighbors in $V(M^* \setminus \{vv'\})$. Repaired in full by Step 6 (Mate-Lifting Helper) and bundled into Step 8 (3-Case Failure Corollary).
- **L4b (`line 686`):** Compressed *"By symmetry, we may assume that $ry \in E(G)$"*. Repaired by factoring the symmetric helper Step 10.1 (`claim44_part2_forces_adj`) and invoking it on both $(x, y)$ and $(y, x)$.
- **L4c (`lines 575–584, 692, 725, 767, 789`):** Observation 4.1 is stated without proof, and special matchings of size $4$ (containing $C_6$) and size $5$ (containing a triangle on 3 distinct edges of $M$) are justified only by *"See Figure~\ref{fig:sp_matching}"*. All proved explicitly in Steps 3–5. (In Claim 4.6 Subcase 2 Case (iii), `line 789` invokes Claim 4.5 on $G[W'(x')]$; we uniformly use Lemma 5.2 + Claim 4.4(b), matching [PLAN.md:461](file:///workspace/research/STRC6/cckp43/PLAN.md#L461).)
- **L4d (`lines 732–733, 784`):** Global maximality of $|W(x)|$ is never actually needed; we only need *some* $x \in V(M)$ with a valid $x$-transversal of size $k \ge 3$ (proved in 6 lines via pigeonhole on a single edge $e_0 \in M$ in Step 14). Likewise, `line 784` informally writes `\{a', b'\} = W(x') \setminus \{y, y', z, z', w, w'\}`; we instead pick $a', b'$ directly from the two edges of $M' \setminus \{xx'\}$ via strong-cliquehood.

---

## 4. Auxiliary Foundations (Steps 1–5)

### Step 1: Equivalence of Strong Adjacency and Line-Graph Distance $\le 2$ (`Defs.lean`)

**Proposition 1.1.** *For any simple graph $G$ and any two edges $e_1, e_2 \in E(G)$,*
$$\operatorname{StrongAdj}_G(e_1, e_2) \iff \operatorname{dist}_{L(G)}(e_1, e_2) \le 2.$$

*Proof.*
- $(\Rightarrow)$ Suppose $a \in e_1$ and $b \in e_2$ satisfy $a = b$ or $ab \in E(G)$.
  - If $e_1 = e_2$, then $\operatorname{dist}_{L(G)}(e_1, e_2) = 0 \le 2$.
  - If $e_1 \neq e_2$ and $a = b$, then $a \in e_1 \cap e_2$, so $e_1 e_2 \in E(L(G))$ and $\operatorname{dist}_{L(G)}(e_1, e_2) = 1 \le 2$.
  - If $e_1 \neq e_2$ and $a \neq b$ with $f := ab \in E(G)$: if $f = e_1$ then $b \in e_1 \cap e_2$ (distance $1$); if $f = e_2$ then $a \in e_1 \cap e_2$ (distance $1$); otherwise $f \notin \{e_1, e_2\}$, while $a \in e_1 \cap f$ and $b \in f \cap e_2$, so $e_1 - f - e_2$ is a walk of length $2$ in $L(G)$, giving $\operatorname{dist}_{L(G)}(e_1, e_2) \le 2$.
- $(\Leftarrow)$ Suppose $\operatorname{dist}_{L(G)}(e_1, e_2) \le 2$, so there is a walk of length $d \in \{0, 1, 2\}$ in $L(G)$ from $e_1$ to $e_2$.
  - If $d = 0$, then $e_1 = e_2$; pick any endpoint $a \in e_1$ and take $b = a$.
  - If $d = 1$, then $e_1 e_2 \in E(L(G))$, so there exists $a \in e_1 \cap e_2$; take $b = a$.
  - If $d = 2$, there exists $f \in E(G)$ adjacent in $L(G)$ to both $e_1$ and $e_2$, so there exist $a \in e_1 \cap f$ and $b \in f \cap e_2$. Since $a, b \in f$ and $f$ is a $2$-element edge of $G$, either $a = b$ or $f = ab \in E(G)$. In either case $\operatorname{StrongAdj}_G(e_1, e_2)$ holds. $\square$

**Proposition 1.2 (Matching Mate Involution & Disjoint-Edge Strong Adjacency).** *Let $M$ be a matching of $G$.*
1. *For every $v \in V(M)$: $v' \in V(M)$, $v' \neq v$, $vv' \in M \subseteq E(G)$, $(v')' = v$, and $v \mapsto v'$ is a bijection on $V(M)$.*
2. *For all $u, v \in V(M)$: $uu' = vv' \iff (u = v \lor u = v')$.*
3. *For any $M' \subseteq M$: $M'$ is a matching of $G$, and for every $v \in V(M')$, $\operatorname{mate}_{M'}(v) = \operatorname{mate}_M(v)$.*
4. *For every $x \in V(M)$: $V(M \setminus \{xx'\}) = V(M) \setminus \{x, x'\}$.*
5. *If $M$ is also a strong clique of $G$, then every $M' \subseteq M$ is a strong clique of $G$; and for any $u, v \in V(M)$ lying on distinct edges of $M$ ($uu' \neq vv'$),*
   $$uv \in E(G) \;\lor\; uv' \in E(G) \;\lor\; u'v \in E(G) \;\lor\; u'v' \in E(G).$$

*Proof.* (1)–(4) follow immediately from looplessness of $G$ and pairwise vertex-disjointness of edges in $M$ (if $u \in e_1 \in M$ and $u \in e_2 \in M$ then $e_1 = e_2$). For (5), if $e_1 = uu'$ and $e_2 = vv'$ are distinct edges of $M$, then $\{u, u'\} \cap \{v, v'\} = \emptyset$, so in $\operatorname{StrongAdj}_G(e_1, e_2)$ the equality case $a = b$ cannot occur; thus $ab \in E(G)$ for some $a \in \{u, u'\}$ and $b \in \{v, v'\}$. $\square$

**Proposition 1.3 (Cycle Gluing).** *Suppose $P = v_0 v_1 \dots v_\ell$ ($\ell \ge 1$) is a simple path in $G$ from $x = v_0$ to $r = v_\ell$, and $Q = q_1 q_2 \dots q_t$ ($t \ge 1$) is a sequence of $t$ pairwise distinct vertices in $V(G) \setminus V(P)$ such that $rq_1 \in E(G)$, $q_i q_{i+1} \in E(G)$ for all $1 \le i \le t - 1$, and $q_t x \in E(G)$. Then $v_0 v_1 \dots v_\ell q_1 \dots q_t v_0$ is a simple cycle of length $\ell + 1 + t$ in $G$.*

*Proof.* The concatenated vertex sequence $L = (v_0, \dots, v_\ell, q_1, \dots, q_t)$ has length $(\ell + 1) + t \ge 2 + 1 = 3$, has no repeated vertices (since $P$ is simple, $Q$ has distinct vertices, and $V(P) \cap V(Q) = \emptyset$), and has every consecutive pair (as well as the wrap-around pair $q_t v_0 = q_t x$) in $E(G)$. $\square$

**Proposition 1.4 (Cycle Vertices Have Degree $\ge 2$, `isCycle_exists_two_adj`).** *Let $C = v_0 v_1 \dots v_{n-1} v_0$ ($n \ge 3$) be a simple cycle in $G$. Then every vertex $v_i \in V(C)$ ($0 \le i \le n - 1$) has at least two distinct neighbors in $G$, namely $v_{(i-1) \bmod n}$ and $v_{(i+1) \bmod n}$.*

*Proof.* Since $v_0, \dots, v_{n-1}$ are pairwise distinct and $n \ge 3$, we have $(i - 1) \not\equiv (i + 1) \pmod n$ (as $2 \not\equiv 0 \pmod n$), so $v_{(i-1) \bmod n} \neq v_{(i+1) \bmod n}$, and both are adjacent to $v_i$ by definition of a cycle. $\square$

---

### Step 2: Rédei's Theorem and Bipartite Matching Cycle (CCKP Lemma 2.1 Part 1) (`BipartitePath.lean`)

**Theorem 2.1 (Rédei's Theorem for Semicomplete Relations — proved in full; historically CITED: L. Rédei, *"Ein kombinatorischer Satz"*, Acta Litt. Sci. Szeged 7 (1934), 39–43).**  
*Let $S$ be a finite set of size $t \ge 0$, and let $R \subseteq S \times S$ be a binary relation that is semicomplete on $S$: for all distinct $a, b \in S$, either $R(a, b)$ or $R(b, a)$ holds. Then there exists an ordering $(u_1, u_2, \dots, u_t)$ of all elements of $S$ without repetition such that $R(u_i, u_{i+1})$ holds for all $1 \le i \le t - 1$.*

*Proof (induction on $t = |S|$).*
- Base cases $t = 0$ (empty list) and $t = 1$ (singleton $(u_1)$) hold vacuously.
- Inductive step ($t \ge 2$): Pick any $a \in S$. By the induction hypothesis on $S \setminus \{a\}$, there is a repetition-free ordering $L' = (v_1, \dots, v_{t-1})$ of $S \setminus \{a\}$ with $R(v_i, v_{i+1})$ for all $1 \le i \le t - 2$. Let $I := \{i \in \{1, \dots, t - 1\} : R(a, v_i)\}$.
  - *Case 1 ($I = \emptyset$):* Then $\neg R(a, v_{t-1})$. Since $a \neq v_{t-1}$, semicompleteness gives $R(v_{t-1}, a)$, so $(v_1, \dots, v_{t-1}, a)$ is the desired ordering.
  - *Case 2 ($I \neq \emptyset$):* Let $i_0 := \min I$.
    - If $i_0 = 1$, then $R(a, v_1)$ holds, so $(a, v_1, \dots, v_{t-1})$ works.
    - If $i_0 \ge 2$, then $i_0 - 1 \notin I$ gives $\neg R(a, v_{i_0 - 1})$, so semicompleteness (as $a \neq v_{i_0 - 1}$) gives $R(v_{i_0 - 1}, a)$, while $i_0 \in I$ gives $R(a, v_{i_0})$. Thus $(v_1, \dots, v_{i_0 - 1}, a, v_{i_0}, \dots, v_{t-1})$ is a repetition-free ordering of $S$ with $R$ holding on every consecutive pair. $\square$

**Lemma 2.2 (CCKP Lemma 2.1 Part 1 — Bipartite Matching Path, `Main_2020_3_22.tex:284–302`).**  
*Let $M$ be a matching and strong clique of $G$, and let $W \subseteq V(M)$ be a subset of size $t \ge 1$ containing at most one endpoint of each edge of $M$. Set $W' := \{u' : u \in W\}$. If both $W$ and $W'$ are independent sets of $G$, then there exists an ordering $(u_1, \dots, u_t)$ of $W$ such that*
$$u_1 u_1' u_2 u_2' \cdots u_t u_t'$$
*is a simple path $P_{2t}$ of length $2t - 1$ in $G[W \cup W']$ containing all $t$ matching edges $\{u_i u_i' : 1 \le i \le t\}$.*

*Proof.* First observe $W \cap W' = \emptyset$: if $u = v'$ for some $u, v \in W$, then $uu' = v'v = vv'$, forcing $u = v$ (since $W$ has at most one endpoint per edge of $M$) and hence $v = v'$, contradicting Proposition 1.2(1). Define the relation $R(u, v) :\!\iff u'v \in E(G)$ on $W$. For any distinct $u, v \in W$, we have $uu' \neq vv'$; by Proposition 1.2(5), at least one of $uv, uv', u'v, u'v'$ lies in $E(G)$. Since $W$ is independent, $uv \notin E(G)$; since $W'$ is independent, $u'v' \notin E(G)$. Hence $u'v \in E(G)$ or $v'u \in E(G)$, i.e., $R(u, v) \lor R(v, u)$.

By Theorem 2.1, there is a repetition-free ordering $(u_1, \dots, u_t)$ of $W$ such that $u_i' u_{i+1} \in E(G)$ for all $1 \le i \le t - 1$. In the sequence $u_1, u_1', u_2, u_2', \dots, u_t, u_t'$:
- all $2t$ vertices are distinct (the $u_i$ are distinct in $W$; the $u_i'$ are distinct in $W'$ by injectivity of $u \mapsto u'$; and $W \cap W' = \emptyset$);
- every consecutive pair is an edge of $G$ ($u_i u_i' \in M \subseteq E(G)$ for $1 \le i \le t$, and $u_i' u_{i+1} \in E(G)$ for $1 \le i \le t - 1$).

Hence $u_1 u_1' \dots u_t u_t'$ is a simple path of length $2t - 1$ in $G[W \cup W']$. $\square$

**Corollary 2.3 (Closing a Bipartite Transversal with $x$, `bipartite_matching_cycle`).**  
*Let $k \ge 3$, let $M$ be a matching and strong clique of $G$, let $x \in V(M)$, and let $W$ be a valid $x$-transversal of size $|W| = k$. If both $W$ and $W'$ are independent sets of $G$, then $G$ contains a $C_{2k}$.*

*Proof.* By Definition 1.1(8), $W$ contains at most one endpoint per edge of $M$, and $x \notin W \cup W'$ (if $x = u'$ for $u \in W$, then $u = x' \in W$, violating (T1)). Applying Lemma 2.2 with $t = k$ yields an ordering $(u_1, \dots, u_k)$ of $W$ such that $u_1 u_1' \dots u_k u_k'$ is a simple path. Dropping the last vertex $u_k'$ leaves the simple path $P = u_1 u_1' u_2 u_2' \dots u_{k-1} u_{k-1}' u_k$ of length $2k - 2$ ($2k - 1$ distinct vertices in $W \cup W'$). Since $x \notin W \cup W'$ and $x u_1, u_k x \in E(G)$ (by (T1)), Proposition 1.3 with $Q = (x)$ yields the simple cycle
$$u_1 u_1' u_2 u_2' \cdots u_{k-1} u_{k-1}' u_k x u_1$$
of length $(2k - 2) + 1 + 1 = 2k$ in $G$. $\square$

*(Note: CCKP Lemma 2.1 Part 2, `Main_2020_3_22.tex:288–290, 303–311`, is never used anywhere in the proof of Lemma 4.3 and is therefore omitted here and in [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md).)*

---

### Step 3: Basic Properties of $(x, M)$-Paths and $x$-Special Matchings (`Special.lean`)

**Proposition 3.1 (Properties of $(x, M)$-Paths).** *Let $M$ be a matching of $G$, $x \in V(M)$, and let $P = v_0 v_1 \dots v_\ell$ be an $(x, M)$-path of length $\ell \ge 1$ ending at $r = v_\ell$. Then:*
1. *$r' \notin V(P)$ (`IsXMPath.end_mate_not_mem`);*
2. *$r \notin \{x, x'\}$, and hence the edge $rr' \in M$ is distinct from $xx' \in M$ (`IsXMPath.end_ne_start_and_mate`, `IsXMPath.end_edge_ne_start_edge`).*

*Proof.*
1. Suppose for contradiction that $r' \in V(P)$. Since $r' \neq r$ and $rr' \in M$, condition (P3) gives $rr' \in E(P)$. Because $P$ is a simple path with final vertex $v_\ell = r$, the unique edge of $P$ incident to $r$ is its last edge $v_{\ell-1} v_\ell$. Hence $v_{\ell-1} v_\ell = rr' \in M$, contradicting (P2).
2. Since $\ell \ge 1$ and $P$ is simple, $r = v_\ell \neq v_0 = x$. If $r = x'$, then $r' = (x')' = x = v_0 \in V(P)$, contradicting (1). Thus $r \notin \{x, x'\}$, so $rr' \neq xx'$ by Proposition 1.2(2). $\square$

**Proposition 3.2 (Structure of $x$-Special Matchings & Equivalence with CCKP `lines 562–564`).** *Let $M$ be a matching of $G$ of size $m \ge 1$ and $x \in V(M)$. Suppose $M$ is $x$-special (Definition 1.1(7)), with $A_x := A_x(M) = \{u \in V(M \setminus \{xx'\}) : xu \in E(G)\}$ and $A_x' := \{u' : u \in A_x\}$. Then:*
1. *The map $u \mapsto uu'$ is a bijection from $A_x$ onto $M \setminus \{xx'\}$, so $|A_x| = m - 1$ (`specialA_card`).*
2. *The three sets $\{x, x'\}$, $A_x$, and $A_x'$ are pairwise disjoint and partition $V(M)$ (`specialA_disjoint_mates`).*
3. *Conditions (S1)–(S4) are equivalent to CCKP's indexed definition (`Main_2020_3_22.tex:562–564`).*

*Proof.*
1. First, for any $u \in A_x$, we have $e := uu' \in M \setminus \{xx'\}$ and $xu \in E(G)$; by (S2) applied to $e = \{u, u'\}$, there exists $w \in \{u, u'\}$ with $xw \in E(G)$ and $xw' \notin E(G)$, which cannot be $u'$ (else $xu = xw' \notin E(G)$, contradiction), forcing $w = u$ and hence $xu' \notin E(G)$ (so $u' \notin A_x$). By (S2), every $e \in M \setminus \{xx'\}$ contains some $u \in e$ with $xu \in E(G)$ (so $u \in A_x$ and $uu' = e$, proving surjectivity). If $u, v \in A_x$ satisfy $uu' = vv'$, then $v \in \{u, u'\}$; since $u' \notin A_x$, we get $v = u$ (proving injectivity). Thus $|A_x| = |M \setminus \{xx'\}| = m - 1$.
2. By definition $A_x \subseteq V(M \setminus \{xx'\}) = V(M) \setminus \{x, x'\}$, so $A_x \cap \{x, x'\} = \emptyset$ and hence $A_x' \cap \{x, x'\} = \emptyset$. If $u = v'$ for $u, v \in A_x$, then $xv' = xu \in E(G)$, contradicting $xv' \notin E(G)$ proved in (1). Thus $A_x \cap A_x' = \emptyset$. Since $|A_x| = |A_x'| = m - 1$, $|\{x, x'\} \sqcup A_x \sqcup A_x'| = 2m = |V(M)|$, so they partition $V(M)$.
3. Labelling $x_1 = x$, $x_1' = x'$, and $A_x = \{x_2, \dots, x_m\}$ (so $A_x' = \{x_2', \dots, x_m'\}$):
   - Given (S1)–(S4): for $1 \le i < j \le m$, $x_1 x_j \in E(G)$ by definition of $A_x$, and for $2 \le i < j \le m$, $x_i x_j \notin E(G)$ by (S3) (as $x_j \notin \{x_1, x_i'\}$); for $1 \le i < j \le m$, $x_1' x_j' \notin E(G)$ by (S1), and for $2 \le i < j \le m$, $x_i' x_j' \in E(G)$ by (S4); for $1 \le i \neq j \le m$, $x_1 x_j' \notin E(G)$ by (1) (from (S2)), $x_i x_1' \notin E(G)$ by (S1), and for $i, j \ge 2$ with $i \neq j$, $x_i x_j' \notin E(G)$ by (S3) (as $x_j' \notin \{x_1, x_i'\}$).
   - Conversely, CCKP's edge list determines all adjacencies in $G[V(M)]$ and immediately satisfies (S1)–(S4) with $A_x = \{x_2, \dots, x_m\}$. $\square$

---

### Step 4: Observation 4.1 (`obs:special`, `Main_2020_3_22.tex:575–584` — Repair L4c) (`Special.lean`)

*(In CCKP, Observation 4.1 is stated without proof; we prove both parts in full.)*

**Observation 4.1(a) (`obs41_a`).**  
*Let $M$ be a matching and strong clique of $G$ with $|M| = m \ge 3$, and let $x \in V(M)$. Then there is no $(x, M)$-path of length $2$ if and only if $M$ is $x$-special.*

*Proof.*
- $(\Rightarrow)$ Assume that no $(x, M)$-path of length $2$ exists. We verify (S1)–(S4) in order:
  1. **Verify (S1) (`mate_isolated`):** Suppose $u \in V(M)$ satisfies $x'u \in E(G)$ and $u \neq x$. By looplessness $u \neq x'$, so $u \in V(M \setminus \{xx'\})$ and hence $u' \notin \{x, x', u\}$. Consider $P = x x' u$: its three vertices are distinct in $V(M)$, $xx' \in M \subseteq E(G)$, $x'u \in E(G)$, its last edge $x'u \notin M$ (since $x'$'s unique $M$-mate is $x \neq u$), and the only $M$-mate pair in $\{x, x', u\}$ is $\{x, x'\}$, which is in $E(P)$. Thus $P$ is an $(x, M)$-path of length $2$, contradiction! Therefore $x'u \in E(G) \implies u = x$.
  2. **Verify (S3) (`a_deg_two`):** Let $u \in A_x(M)$ (so $u \in V(M \setminus \{xx'\})$ and $xu \in E(G)$) and let $v \in V(M)$ satisfy $uv \in E(G)$. Suppose for contradiction that $v \neq x$ and $v \neq u'$. Also $v \neq u$ (looplessness) and $v \neq x'$ (by Step 1, since $x'u \notin E(G)$). Thus $x, u, v$ lie on three pairwise distinct edges of $M$ ($xx', uu', vv'$), so no two vertices in $\{x, u, v\}$ are $M$-mates! Consequently $P = x u v$ has $3$ distinct vertices in $V(M)$, edges $xu, uv \in E(G)$, last edge $uv \notin M$, and satisfies (P3) vacuously. Thus $P$ is an $(x, M)$-path of length $2$, contradiction! Hence $v = x$ or $v = u'$.
  3. **Verify (S2) (`unique_nbr_per_edge`) — uses $m \ge 3$:** Let $e = yy' \in M \setminus \{xx'\}$. By Proposition 1.2(5) on $xx'$ and $yy'$, there is an edge between $\{x, x'\}$ and $\{y, y'\}$. By Step 1, $x'y, x'y' \notin E(G)$, so at least one of $xy, xy'$ is in $E(G)$; relabel $e$ so that $xy \in E(G)$ (thus $y \in A_x(M)$). Suppose for contradiction that $xy' \in E(G)$ also holds; then $y' \in A_x(M)$ as well. Since $|M| = m \ge 3$, there exists a third edge $f = zz' \in M \setminus \{xx', yy'\}$. By Proposition 1.2(5) on $yy'$ and $zz'$, there exists an edge $pq \in E(G)$ with $p \in \{y, y'\}$ and $q \in \{z, z'\}$. Then $p \in A_x(M)$ is adjacent to $q \in V(M) \setminus \{x, p'\}$, contradicting Step 2! Therefore $xy' \notin E(G)$.
     *(Note: $m \ge 3$ is genuinely required here: at $m = 2$, $M = \{xx', yy'\}$ with $xy, xy' \in E(G)$ and $x'y, x'y' \notin E(G)$ has no $(x, M)$-path of length $2$ yet is not $x$-special.)*
  4. **Verify (S4) (`b_clique`):** Let $u, v \in A_x(M)$ be distinct. By Step 3, $A_x(M)$ contains at most one endpoint of each edge in $M \setminus \{xx'\}$, so $uu' \neq vv'$. By Proposition 1.2(5), at least one of $uv, uv', u'v, u'v'$ lies in $E(G)$. Since $v, v' \notin \{x, u'\}$, Step 2 for $u \in A_x(M)$ gives $uv, uv' \notin E(G)$; since $u' \notin \{x, v'\}$, Step 2 for $v \in A_x(M)$ gives $vu' \notin E(G)$. Therefore $u'v' \in E(G)$.

  Thus $M$ is $x$-special.

- $(\Leftarrow)$ Assume $M$ is $x$-special, and suppose for contradiction that $P = x a b$ is an $(x, M)$-path of length $2$. Then $x, a, b \in V(M)$ are pairwise distinct, $xa, ab \in E(G)$, and $ab \notin M$.
  - If $a = x'$, then $x'b \in E(G)$ with $b \neq x$ contradicts (S1).
  - If $a \neq x'$, then $a \in V(M \setminus \{xx'\})$ and $xa \in E(G)$, so $a \in A_x(M)$. Then $ab \in E(G)$ with $b \neq x$ forces $b = a'$ by (S3), whence $ab = aa' \in M$, contradicting (P2).
  Hence no $(x, M)$-path of length $2$ exists. $\square$

**Observation 4.1(b) (`obs41_b`).**  
*Let $M$ be a matching of $G$ with $|M| = m \ge 3$ and $x \in V(M)$. If $M$ is $x$-special, then for every $\ell \in \{1, \dots, m\} \setminus \{2\}$, there exists an $(x, M)$-path of length $\ell$.*

*Proof.* By Proposition 3.2(1)–(2), $|A_x| = m - 1 \ge 2$, and $\{x, x'\}, A_x, A_x'$ are pairwise disjoint.
- *Case $\ell = 1$:* Pick any $u_2 \in A_x$. Then $P = x u_2$ has length $1$, $x \neq u_2$, $xu_2 \in E(G)$, last edge $xu_2 \notin M$ (since $u_2 \neq x'$), and $\{x, u_2\}$ contains no $M$-mate pair. Thus $P$ is an $(x, M)$-path of length $1$.
- *Case $3 \le \ell \le m$:* Then $2 \le \ell - 1 \le m - 1 = |A_x|$. Pick $\ell - 1$ pairwise distinct vertices $u_2, u_3, \dots, u_\ell \in A_x$, and set
  $$P := x\, u_2\, u_2'\, u_3'\, u_4'\, \cdots\, u_\ell'.$$
  We verify all conditions:
  - *Length & distinctness:* $P$ has $1 + 1 + (\ell - 1) = \ell + 1$ vertices (length $\ell$). They are pairwise distinct because $x \in \{x, x'\}$, $u_2 \in A_x$, $u_2', \dots, u_\ell' \in A_x'$ are pairwise distinct (by injectivity of $u \mapsto u'$), and $\{x, x'\}, A_x, A_x'$ are pairwise disjoint.
  - *Edges in $G$:* $xu_2 \in E(G)$ (since $u_2 \in A_x$); $u_2 u_2' \in M \subseteq E(G)$; and $u_i' u_{i+1}' \in E(G)$ for $2 \le i \le \ell - 1$ by (S4) (`b_clique`).
  - *Last edge $\notin M$:* Since $\ell \ge 3$, the last edge is $u_{\ell-1}' u_\ell'$. Since $u_{\ell-1}' \neq u_\ell'$ both lie in $A_x'$, we have $u_\ell' \neq u_{\ell-1} \in A_x$ (as $A_x \cap A_x' = \emptyset$), so $u_{\ell-1}' u_\ell' \notin M$.
  - *Condition (P3):* The edges of $M$ meeting $V(P)$ are $xx'$ (only $x \in V(P)$), $u_2 u_2'$ (both in $V(P)$ and $u_2 u_2' \in E(P)$), and $u_j u_j'$ for $3 \le j \le \ell$ (only $u_j' \in V(P)$, since $u_j \in A_x \setminus \{u_2\}$ is not in $V(P)$). Thus every $M$-mate pair in $V(P)$ is an edge of $P$.

  Hence $P$ is an $(x, M)$-path of length $\ell$. $\square$

---

### Step 5: Special Matchings of Sizes $4$ and $5$ (Repair L4c) (`Special.lean`)

**Lemma 5.1 (Size-$4$ Special Matching Contains $C_6$, `special_card4_has_C6`).**  
*Let $M'$ be a matching of $G$ with $|M'| = 4$, and let $z \in V(M')$. If $M'$ is $z$-special, then $G[V(M')]$ contains a $C_6$.*

*Proof.* By Proposition 3.2(1)–(2), $|A_z(M')| = 4 - 1 = 3$, and $\{z, z'\}, A_z(M'), A_z'(M')$ are pairwise disjoint. Write $A_z(M') = \{a, b, c\}$ with $a, b, c$ pairwise distinct. Then the $6$ vertices $z, a, a', b', c', c$ are pairwise distinct, and $za \in E(G)$ ($a \in A_z$), $aa' \in M'$, $a'b' \in E(G)$ (by (S4)), $b'c' \in E(G)$ (by (S4)), $c'c \in M'$, and $cz \in E(G)$ ($c \in A_z$). Thus $z a a' b' c' c z$ is a $C_6$ in $G[V(M')]$. $\square$

**Lemma 5.2 (Size-$5$ Special Matching Contains a $3$-Edge Triangle, `special_card5_has_triangle`).**  
*Let $M'$ be a matching of $G$ with $|M'| = 5$, and let $w \in V(M')$. If $M'$ is $w$-special, then there exist three vertices $a', b', c' \in V(M')$ lying on three pairwise distinct edges of $M'$ such that $a'b', b'c', a'c' \in E(G)$.*

*Proof.* By Proposition 3.2(1), $|A_w(M')| = 5 - 1 = 4 \ge 3$, so we may pick three pairwise distinct vertices $a, b, c \in A_w(M')$. Their mates $a', b', c'$ lie on three pairwise distinct edges $aa', bb', cc' \in M'$ (by Proposition 3.2(1)), and by (S4) (`b_clique`), $a'b', b'c', a'c' \in E(G)$. $\square$

---

## 5. Path Existence and Failure Dichotomy (Steps 6–8) (`PathLemma.lean`)

### Step 6: Path-Prepending and Mate-Lifting Helpers (Repair L4a)

**Lemma 6.1 (Prepending a Non-Matching Edge, `xmPath_prepend_nonM`).**  
*Let $M$ be a matching of $G$, $x \in V(M)$, $M' := M \setminus \{xx'\}$, and $y \in V(M')$ with $xy \in E(G)$. If $Q = v_0 v_1 \dots v_\ell$ is a $(y, M')$-path of length $\ell \ge 1$ ending at $r = v_\ell$, then $P := x v_0 v_1 \dots v_\ell$ is an $(x, M)$-path of length $\ell + 1$ ending at $r$.*

*Proof.* Since $V(Q) \subseteq V(M') = V(M) \setminus \{x, x'\}$, we have $x, x' \notin V(Q)$. Hence $P$ has $\ell + 2$ pairwise distinct vertices in $V(M)$, starts at $x$, ends at $r$, and is a path in $G[V(M)]$ (since $x v_0 = xy \in E(G)$ and $Q$ is a path in $G[V(M')]$). Because $\ell \ge 1$, the last edge of $P$ is $v_{\ell-1} v_\ell$, which does not lie in $M'$ and has neither endpoint in $\{x, x'\}$ (so it is not $xx'$), hence does not lie in $M$. Finally, for distinct $u, v \in V(P)$ with $uv \in M$: neither $u$ nor $v$ can be $x$ (since $x' \notin V(Q)$), so $u, v \in V(Q)$ and $uv \in M'$, whence $uv \in E(Q) \subseteq E(P)$. $\square$

**Lemma 6.2 (Mate-Lifting Helper — Repair L4a, `xmPath_lift_from_mate`).**  
*Let $M$ be a matching of $G$ and $v \in V(M)$. Assume that $v$ has no neighbor in $V(M \setminus \{vv'\})$, i.e.,*
$$\forall u \in V(M \setminus \{vv'\}),\quad vu \notin E(G).$$
*If $Q = v_0 v_1 \dots v_\ell$ is a $(v', M)$-path of length $\ell \ge 1$ ending at $r = v_\ell$, then $v \notin V(Q)$, and $P := v v_0 v_1 \dots v_\ell$ is a $(v, M)$-path of length $\ell + 1$ ending at $r$.*

*(Note: strong-cliquehood of $M$ is NOT needed in Lemma 6.2 itself — only in Lemma 6.3 below; see Section 7.2 for the minor signature note versus [PLAN.md:345](file:///workspace/research/STRC6/cckp43/PLAN.md#L345).)*

*Proof.* First we show $v \notin V(Q)$. Suppose for contradiction that $v \in V(Q)$. Since $v_0 = v' \in V(Q)$, $v \neq v'$, and $v'v \in M$, condition (P3) for $Q$ implies $v'v \in E(Q)$. Because $Q$ is a simple path starting at $v_0 = v'$, the unique edge of $Q$ incident to $v'$ is the first edge $v_0 v_1$, forcing $v_1 = v$.
- If $\ell = 1$, then the last edge of $Q$ is $v_0 v_1 = v'v \in M$, contradicting (P2) for $Q$.
- If $\ell \ge 2$, then $v_2 \in V(Q) \subseteq V(M)$ is distinct from $v_0 = v'$ and $v_1 = v$, so $v_2 \in V(M \setminus \{vv'\})$ and $v v_2 = v_1 v_2 \in E(G)$, contradicting our hypothesis on $v$.

Thus $v \notin V(Q)$. Now check all conditions for $P = v v_0 v_1 \dots v_\ell$:
- *Length & distinctness:* $v \notin V(Q)$ and $Q$ is simple, so $P$ has $\ell + 2$ pairwise distinct vertices in $V(M)$, starts at $v$, and ends at $r$.
- *Edges in $G$:* $v v_0 = v v' \in M \subseteq E(G)$, and all edges of $Q$ lie in $E(G)$.
- *Last edge $\notin M$:* Since $\ell \ge 1$, the last edge of $P$ equals the last edge of $Q$, which is not in $M$.
- *Condition (P3):* Let $a, b \in V(P)$ be distinct with $ab \in M$. If $a, b \in V(Q)$, then $ab \in E(Q) \subseteq E(P)$ by (P3) for $Q$. If one of $\{a, b\}$ equals $v$, then the other must be $v' = v_0$ (unique $M$-mate of $v$), and $v v_0$ is the first edge of $P$, so $ab \in E(P)$.

Hence $P$ is a $(v, M)$-path of length $\ell + 1$. $\square$

**Lemma 6.3 (Isolated-Endpoint Mate Neighbor, `mate_has_nbr_of_isolated`).**  
*Let $M$ be a matching and strong clique of $G$ and $v \in V(M)$. Suppose $\forall u \in V(M \setminus \{vv'\}),\; vu \notin E(G)$. Then:*
1. *(Per-edge form)* *For every edge $e \in M \setminus \{vv'\}$, there exists $u \in e$ such that $v'u \in E(G)$.*
2. *(Existential form)* *If $|M| \ge 2$, there exists $u \in V(M \setminus \{vv'\})$ such that $v'u \in E(G)$.*

*Proof.* For any $e = ww' \in M \setminus \{vv'\}$, Proposition 1.2(5) yields an edge between $\{v, v'\}$ and $\{w, w'\}$. Since $vw, vw' \notin E(G)$ by hypothesis, either $v'w \in E(G)$ or $v'w' \in E(G)$, proving (1). If $|M| \ge 2$, then $M \setminus \{vv'\} \neq \emptyset$, so picking any $e \in M \setminus \{vv'\}$ gives (2). $\square$

---

### Step 7: Lemma 4.2 (`lem:path1`, `Main_2020_3_22.tex:587–631` — with Repair L4a)

**Lemma 7.1 (CCKP Lemma 4.2, `lem_path1`).**  
*Let $G$ be a simple graph, let $M$ be a matching and strong clique of $G$ with $|M| = m \ge 2$, and let $x \in V(M)$. Suppose that:*
1. *$M$ is not $x$-special, and*
2. *$x$ has a neighbor in $V(M \setminus \{xx'\})$.*

*Then for every $\ell \in \{1, \dots, m - 1\}$, there exists an $(x, M)$-path of length $\ell$.*

*Proof.* We proceed by **strong induction on $\ell \ge 1$** (simultaneously over all matchings $M$ of size $m \ge \ell + 1$ and vertices $x \in V(M)$ satisfying (1)–(2)). Strong induction is required because Case 2 invokes the induction hypothesis at length $\ell - 2$.

Fix $\ell \ge 1$, $M$ with $|M| = m \ge \ell + 1 \ge 2$, and $x \in V(M)$ satisfying (1)–(2). By (2), fix a neighbor $y \in V(M \setminus \{xx'\})$ of $x$ ($xy \in E(G)$).

- **Base case $\ell = 1$:** Consider $P := xy$. Since $y \in V(M \setminus \{xx'\})$, we have $y \notin \{x, x'\}$, so $P$ has $2$ distinct vertices in $V(M)$, edge $xy \in E(G)$, last edge $xy \notin M$, and no $M$-mate pair in $\{x, y\}$. Thus $P$ is an $(x, M)$-path of length $1$.

- **Base case $\ell = 2$:** Since $2 = \ell \le m - 1$, we have $m \ge 3$. Because $M$ is not $x$-special, Observation 4.1(a) immediately yields an $(x, M)$-path of length $2$.

- **Inductive step ($\ell \ge 3$):** Since $\ell \le m - 1$, we have $m \ge \ell + 1 \ge 4$. Set $M' := M \setminus \{xx'\}$. Then $M'$ is a matching and strong clique of $G$ of size $|M'| = m - 1 \ge 3$, $y \in V(M')$, and $2 \le \ell - 1 \le m - 2 = |M'| - 1$.
  - If there exists a $(y, M')$-path $Q$ of length $\ell - 1$, then Lemma 6.1 (`xmPath_prepend_nonM`) produces the $(x, M)$-path $x Q$ of length $\ell$, and we are done.
  - Assume therefore that **no $(y, M')$-path of length $\ell - 1$ exists**. Since $1 \le \ell - 1 < \ell$ and $\ell - 1 \le |M'| - 1$, the strong induction hypothesis applied to $(M', y, \ell - 1)$ forces either $M'$ to be $y$-special, or $y$ to have no neighbor in $V(M' \setminus \{yy'\})$.

  - **Case 1: $M'$ is $y$-special.**  
    Since $|M'| \ge 3$ and $1 \le \ell - 1 \le |M'| - 1 < |M'|$, if $\ell - 1 \neq 2$ then Observation 4.1(b) applied to $(M', y)$ would give a $(y, M')$-path of length $\ell - 1$, contradiction. Hence $\ell - 1 = 2$, i.e., **$\ell = 3$** (with $m \ge 4$, $|M'| = m - 1 \ge 3$).  
    By Proposition 3.2(1), $|A_y(M')| = |M'| - 1 \ge 2$. Pick two distinct vertices $z, w \in A_y(M')$. Then $xx', yy', zz', ww'$ are $4$ pairwise distinct edges of $M$ (so $x, x', y, y', z, z', w, w'$ are $8$ pairwise distinct vertices in $V(M)$), with $xy \in E(G)$, $yz, yw \in E(G)$ (definition of $A_y(M')$), and $z'w' \in E(G)$ (by (S4) `b_clique`).  
    By Proposition 1.2(5) applied to the distinct matching edges $xx'$ and $zz'$, at least one of $xz, xz', x'z, x'z'$ belongs to $E(G)$. Each case gives an explicit $(x, M)$-path of length $3 = \ell$:

    | Edge in $E(G)$ | $(x, M)$-path $P$ of length $3$ | Distinct edges of $M$ touched | $M$-mate pairs in $V(P)$ (all in $E(P)$) | Last edge ($\notin M$) |
    |---|---|---|---|---|
    | $xz \in E(G)$ | $x z z' w'$ | $e_x, e_z, e_w$ | $\{z, z'\}$ ($zz' \in E(P)$) | $z'w'$ ($e_z \neq e_w$) |
    | $xz' \in E(G)$ | $x z' z y$ | $e_x, e_z, e_y$ | $\{z, z'\}$ ($z'z \in E(P)$) | $zy$ ($e_z \neq e_y$) |
    | $x'z \in E(G)$ | $x x' z y$ | $e_x, e_z, e_y$ | $\{x, x'\}$ ($xx' \in E(P)$) | $zy$ ($e_z \neq e_y$) |
    | $x'z' \in E(G)$ | $x x' z' w'$ | $e_x, e_z, e_w$ | $\{x, x'\}$ ($xx' \in E(P)$) | $z'w'$ ($e_z \neq e_w$) |

    Every consecutive pair in each row is in $E(G)$ ($xx', zz' \in M$; $yz, z'w'$ from $y$-specialness; plus the case edge). Thus an $(x, M)$-path of length $3$ exists in all $4$ subcases.

  - **Case 2: $M'$ is not $y$-special, so $y$ has no neighbor in $V(M' \setminus \{yy'\})$.**  
    *(Repair of compressed step L4a at `Main_2020_3_22.tex:607–609`.)*  
    Since $\ell \ge 3$ and $\ell \le m - 1 = |M'|$, we have $1 \le \ell - 2 < \ell$ and $\ell - 2 \le |M'| - 2 < |M'| - 1$. By Lemma 6.3(2) applied to $(M', y)$ (since $|M'| \ge 3 \ge 2$), $y'$ has a neighbor in $V(M' \setminus \{yy'\})$. If there existed a $(y', M')$-path $Q'$ of length $\ell - 2$, then by Lemma 6.2 (`xmPath_lift_from_mate`), $y Q'$ would be a $(y, M')$-path of length $\ell - 1$, contradicting our assumption.  
    Therefore **no $(y', M')$-path of length $\ell - 2$ exists**. By the strong induction hypothesis applied to $(M', y', \ell - 2)$ (using $1 \le \ell - 2 < \ell$, $\ell - 2 \le |M'| - 1$, and that $y'$ has a neighbor in $V(M' \setminus \{yy'\})$), **$M'$ must be $y'$-special**.  
    By Observation 4.1(b) applied to $(M', y')$ (since $|M'| \ge 3$ and $1 \le \ell - 2 \le |M'| - 2 < |M'|$), we must have $\ell - 2 = 2$, i.e., **$\ell = 4$**. Consequently $m \ge \ell + 1 = 5$, $|M'| = m - 1 \ge 4$, and $|A_{y'}(M')| = |M'| - 1 \ge 3$ by Proposition 3.2(1).  
    Pick three pairwise distinct vertices $z', w', r' \in A_{y'}(M')$, and let $z := (z')', w := (w')', r := (r')'$ be their $M'$-mates. Then $xx', yy', zz', ww', rr'$ are $5$ pairwise distinct edges of $M$ ($10$ pairwise distinct vertices), with $y'z', y'w', y'r' \in E(G)$ (definition of $A_{y'}(M')$) and $zw, wr, zr \in E(G)$ (by (S4) `b_clique` for $y'$-special $M'$).  
    By Proposition 1.2(5) applied to $xx'$ and $zz'$, at least one of $xz, xz', x'z, x'z'$ belongs to $E(G)$. Each case gives an explicit $(x, M)$-path of length $4 = \ell$:

    | Edge in $E(G)$ | $(x, M)$-path $P$ of length $4$ | Distinct edges of $M$ touched | $M$-mate pairs in $V(P)$ (all in $E(P)$) | Last edge ($\notin M$) |
    |---|---|---|---|---|
    | $xz \in E(G)$ | $x z w w' y'$ | $e_x, e_z, e_w, e_y$ | $\{w, w'\}$ ($ww' \in E(P)$) | $w'y'$ ($e_w \neq e_y$) |
    | $xz' \in E(G)$ | $x z' z w r$ | $e_x, e_z, e_w, e_r$ | $\{z, z'\}$ ($z'z \in E(P)$) | $wr$ ($e_w \neq e_r$) |
    | $x'z \in E(G)$ | $x x' z w r$ | $e_x, e_z, e_w, e_r$ | $\{x, x'\}$ ($xx' \in E(P)$) | $wr$ ($e_w \neq e_r$) |
    | $x'z' \in E(G)$ | $x x' z' z w$ | $e_x, e_z, e_w$ | $\{x, x'\}, \{z, z'\}$ ($xx', z'z \in E(P)$) | $zw$ ($e_z \neq e_w$) |

    Every consecutive pair in each row is in $E(G)$ ($xx', zz', ww' \in M$; $y'w', zw, wr$ from $y'$-specialness; plus the case edge). Thus an $(x, M)$-path of length $4$ exists in all $4$ subcases.

This completes the strong induction and proves Lemma 7.1. $\square$

---

### Step 8: Three-Case Failure Corollary (Bundling Repair L4a)

*(This corollary makes explicit the repeated argument used five times in Claims 4.4–4.6 at `Main_2020_3_22.tex:665, 688, 723, 765, 780`.)*

**Corollary 8.1 (`xmPath_failure_cases`).**  
*Let $M^*$ be a matching and strong clique of $G$ with $|M^*| \ge 3$, let $v \in V(M^*)$, and let $L$ be an integer satisfying $1 \le L \le |M^*| - 1$. If there is NO $(v, M^*)$-path of length $L$, then exactly one of the following three cases holds:*
- **(i)** *$L = 1$ and $\forall u \in V(M^* \setminus \{vv'\}),\; vu \notin E(G)$;*
- **(ii)** *$L = 2$ and $M^*$ is $v$-special;*
- **(iii)** *$L = 3$ and $M^*$ is $v'$-special.*

*Proof.* Mutual exclusivity is immediate because $L$ takes distinct values $1, 2, 3$. For exhaustiveness, split on whether $v$ has a neighbor in $V(M^* \setminus \{vv'\})$:
- **Subcase A: $v$ has a neighbor in $V(M^* \setminus \{vv'\})$.**  
  Since $|M^*| \ge 3 \ge 2$, $1 \le L \le |M^*| - 1$, and no $(v, M^*)$-path of length $L$ exists, Lemma 7.1 implies that $M^*$ is $v$-special. By Observation 4.1(b) applied to $(M^*, v)$ (as $1 \le L \le |M^*| - 1 < |M^*|$), $L = 2$, yielding **(ii)**.
- **Subcase B: $\forall u \in V(M^* \setminus \{vv'\}),\; vu \notin E(G)$.**
  - If $L = 1$, this is **(i)**.
  - If $L \ge 2$, then $1 \le L - 1 \le |M^*| - 2 < |M^*| - 1$. By Lemma 6.3(2) (since $|M^*| \ge 3 \ge 2$), $v'$ has a neighbor in $V(M^* \setminus \{vv'\})$. By Lemma 6.2 (`xmPath_lift_from_mate`), any $(v', M^*)$-path of length $L - 1$ lifts to a $(v, M^*)$-path of length $L$, so no $(v', M^*)$-path of length $L - 1$ exists. Applying Lemma 7.1 to $(M^*, v', L - 1)$ forces $M^*$ to be $v'$-special, and Observation 4.1(b) applied to $(M^*, v')$ forces $L - 1 = 2$, i.e., $L = 3$, yielding **(iii)**. $\square$

---

## 6. Proof of Corrected CCKP Lemma 4.3 (Steps 9–15)

Throughout Steps 9–15, fix an integer **$k \ge 3$**, a simple graph $G = (V, E)$, and a finite matching $M \subseteq E(G)$ that is also a strong clique of $G$, with **$|M| = 2k$** (so $|M| \ge 6$).

> **How Defect L2 is eliminated:** Rather than fixing an arbitrary maximum transversal $W(v)$ per vertex $v \in V(M)$ (which fails at `Main_2020_3_22.tex:686, 706, 745`), we state and prove Claims 4.4, 4.5, and 4.6 directly in **transversal-free** form on $3$ or $4$ pairwise distinct edges of $M$, and deduce their **universal-over-all-valid-transversals** corollaries immediately afterwards. Every vertex choice in every step is explicit and fixed locally within that step.

---

### Step 9: Claim 4.4(a) — $4$-Edge Fan with a $P_3$ (`Claims44_45.lean`: `claim44_P3`)

*(Corresponds to the first half of CCKP Claim 4.4, `Main_2020_3_22.tex:651–674`.)*

**Lemma 9.1 (Claim 4.4(a), `claim44_P3`).**  
*Suppose $x, y, z, w \in V(M)$ lie on $4$ pairwise distinct edges $xx', yy', zz', ww' \in M$, and satisfy*
$$xy, xz, xw \in E(G) \qquad \text{and} \qquad yz, zw \in E(G).$$
*Then $G$ contains a $C_{2k}$.*

*Proof.* Set $M' := M \setminus \{xx', yy', zz'\}$. Since $xx', yy', zz'$ are $3$ pairwise distinct edges of $M$, $M'$ is a matching and strong clique of $G$ of size
$$|M'| = 2k - 3 \ge 6 - 3 = 3,$$
and $ww' \in M'$ (so $w \in V(M')$). Set $L := 2k - 4$. Since $k \ge 3$, $L$ satisfies $2 \le L = |M'| - 1$.

- **Branch 9.1 (Path exists):** Suppose there exists a $(w, M')$-path $P$ of length $2k - 4$ ending at $r \in V(M')$.  
  Then $|V(P)| = (2k - 4) + 1 = 2k - 3 \ge 3$, $V(P) \subseteq V(M') = V(M) \setminus \{x, x', y, y', z, z'\}$, and by Proposition 3.1, $r' \notin V(P)$ and $rr' \in M' \setminus \{ww'\}$. In particular, the $4$ edges $xx', yy', zz', rr' \in M$ are pairwise distinct (so $x, x', y, y', z, z', r, r'$ are $8$ pairwise distinct vertices), and $\{x, x', y, y', z, z', r'\} \cap V(P) = \emptyset$.  
  By Proposition 1.2(5) applied to $xx'$ and $rr'$, at least one of $rx, rx', r'x, r'x'$ belongs to $E(G)$. In each of the $4$ cases, Proposition 1.3 (`glue_path_cycle`) applied to $P$ (from $w$ to $r$, length $2k - 4$) and the $3$-vertex closing tail $Q$ below yields a simple cycle of length $(2k - 4) + 1 + 3 = 2k$:

  | Edge in $E(G)$ | Closing tail $Q$ (3 distinct vertices $\notin V(P)$) | Resulting $C_{2k}$ | Edge verification for $r \to Q \to w$ |
  |---|---|---|---|
  | $rx \in E(G)$ | $(x, y, z)$ | $w \xrightarrow{P} r - x - y - z - w$ | $rx$ (case), $xy$ (hyp), $yz$ (hyp), $zw$ (hyp) |
  | $rx' \in E(G)$ | $(x', x, z)$ | $w \xrightarrow{P} r - x' - x - z - w$ | $rx'$ (case), $x'x \in M$, $xz$ (hyp), $zw$ (hyp) |
  | $r'x \in E(G)$ | $(r', x, z)$ | $w \xrightarrow{P} r - r' - x - z - w$ | $rr' \in M$, $r'x$ (case), $xz$ (hyp), $zw$ (hyp) |
  | $r'x' \in E(G)$ | $(r', x', x)$ | $w \xrightarrow{P} r - r' - x' - x - w$ | $rr' \in M$, $r'x'$ (case), $x'x \in M$, $xw$ (hyp) |

- **Branch 9.2 (No such path exists):** Assume no $(w, M')$-path of length $L = 2k - 4$ exists.  
  Apply Corollary 8.1 (`xmPath_failure_cases`) to $(M', w, L = 2k - 4)$ (valid since $|M'| \ge 3$ and $1 \le 2 \le L = |M'| - 1$):
  - Case (i) requires $2k - 4 = 1$: impossible since $2k - 4$ is even (and $\ge 2$).
  - Case (iii) requires $2k - 4 = 3$: impossible since $2k - 4$ is even.
  - Hence Case (ii) MUST hold: $2k - 4 = 2$ (so **$k = 3$** and $|M'| = 3$) and **$M'$ is $w$-special**.

  By Proposition 3.2(1)–(2), $|A_w(M')| = |M'| - 1 = 2$. Write $A_w(M') = \{s, r\}$ with $s \neq r$. Then $M' = \{ww', ss', rr'\}$, with $ws, wr \in E(G)$ and $s'r' \in E(G)$ (by (S4)). The $6$ edges $xx', yy', zz', ww', ss', rr'$ are all $6$ distinct edges of $M$, so all $12$ vertices $x, x', y, y', z, z', w, w', s, s', r, r'$ are pairwise distinct.  
  By Proposition 1.2(5) applied to $xx'$ and $rr'$, at least one of $xr, xr', x'r, x'r'$ belongs to $E(G)$. Each case gives an explicit $C_6 = C_{2k}$:

  | Edge in $E(G)$ | Explicit $C_6$ (`list_to_isCycle`) | Edge verification |
  |---|---|---|
  | $xr \in E(G)$ | $x - r - r' - s' - s - w - x$ | $xr$ (case), $rr' \in M$, $r's'$ ((S4)), $s's \in M$, $sw$ ($s \in A_w$), $wx$ (hyp) |
  | $xr' \in E(G)$ | $x - r' - s' - s - w - z - x$ | $xr'$ (case), $r's'$ ((S4)), $s's \in M$, $sw$ ($s \in A_w$), $wz$ (hyp), $zx$ (hyp) |
  | $x'r \in E(G)$ | $x - x' - r - w - z - y - x$ | $xx' \in M$, $x'r$ (case), $rw$ ($r \in A_w$), $wz$ (hyp), $zy$ (hyp), $yx$ (hyp) |
  | $x'r' \in E(G)$ | $x - x' - r' - s' - s - w - x$ | $xx' \in M$, $x'r'$ (case), $r's'$ ((S4)), $s's \in M$, $sw$ ($s \in A_w$), $wx$ (hyp) |

In every case $G$ contains a $C_{2k}$. $\square$

---

### Step 10: Claim 4.4(b) — $3$-Edge Triangle & Universal Corollary 4.4 (`Claims44_45.lean`: `claim44_triangle`, `claim44_transversal_indep`)

*(Corresponds to the second half of CCKP Claim 4.4, `Main_2020_3_22.tex:678–695`; repairs Defect L2 at `line 686` and compressed symmetry L4b.)*

**Sub-step 10.1 (Symmetric Edge-Forcing Helper — Repair L4b, `claim44_part2_forces_adj`).**  
*Suppose $G$ is $C_{2k}$-free, $a, b, z, r \in V(M)$ lie on $4$ pairwise distinct edges $aa', bb', zz', rr' \in M$, $ab, az, bz \in E(G)$, and $P$ is a simple path of length $2k - 4$ in $G$ from $z$ to $r$ such that $\{a, a', b, b', r'\} \cap V(P) = \emptyset$. Then $ra \in E(G)$.*

*Proof.* By Proposition 1.2(5) applied to $aa'$ and $rr'$, at least one of $ra, ra', r'a, r'a'$ belongs to $E(G)$. If any of the three edges $ra', r'a, r'a'$ belongs to $E(G)$, then Proposition 1.3 (`glue_path_cycle`) applied to $P$ (length $2k - 4$, from $z$ to $r$) and the corresponding $3$-vertex tail $Q$ below (pairwise distinct vertices disjoint from $V(P)$) yields a $C_{2k}$, contradicting $C_{2k}$-freeness:

| Edge in $E(G)$ | Closing tail $Q$ (3 distinct vertices $\notin V(P)$) | Resulting $C_{2k}$ | Edge verification for $r \to Q \to z$ |
|---|---|---|---|
| $ra' \in E(G)$ | $(a', a, b)$ | $z \xrightarrow{P} r - a' - a - b - z$ | $ra'$ (case), $a'a \in M$, $ab$ (hyp), $bz$ (hyp) |
| $r'a \in E(G)$ | $(r', a, b)$ | $z \xrightarrow{P} r - r' - a - b - z$ | $rr' \in M$, $r'a$ (case), $ab$ (hyp), $bz$ (hyp) |
| $r'a' \in E(G)$ | $(r', a', a)$ | $z \xrightarrow{P} r - r' - a' - a - z$ | $rr' \in M$, $r'a'$ (case), $a'a \in M$, $az$ (hyp) |

Hence none of $ra', r'a, r'a'$ lies in $E(G)$, forcing **$ra \in E(G)$**. $\square$

**Lemma 10.2 (Claim 4.4(b), `claim44_triangle`).**  
*Suppose $x, y, z \in V(M)$ lie on $3$ pairwise distinct edges $xx', yy', zz' \in M$, and satisfy*
$$xy, xz, yz \in E(G).$$
*Then $G$ contains a $C_{2k}$.*

*Proof.* Suppose for contradiction that $G$ is $C_{2k}$-free. Set $M' := M \setminus \{xx', yy'\}$. Since $xx' \neq yy'$, $M'$ is a matching and strong clique of $G$ of size
$$|M'| = 2k - 2 \ge 6 - 2 = 4 \ge 3,$$
and $zz' \in M'$ (so $z \in V(M')$). Set $L := 2k - 4$. Since $k \ge 3$, $L$ satisfies $2 \le L = |M'| - 2 < |M'| - 1$.

- **Branch 10.1 (Path exists):** Suppose there exists a $(z, M')$-path $P$ of length $2k - 4$ ending at $r \in V(M')$.  
  Then $V(P) \subseteq V(M') = V(M) \setminus \{x, x', y, y'\}$, and by Proposition 3.1, $r' \notin V(P)$ and $rr' \in M' \setminus \{zz'\}$. Thus $xx', yy', zz', rr' \in M$ are $4$ pairwise distinct edges of $M$, and $\{x, x', y, y', r'\} \cap V(P) = \emptyset$.
  - Applying Sub-step 10.1 with $(a, b) = (x, y)$ gives **$rx \in E(G)$**.
  - Applying Sub-step 10.1 with $(a, b) = (y, x)$ gives **$ry \in E(G)$** *(explicit justification of CCKP `line 686`'s "By symmetry": swapping $x \leftrightarrow y$ preserves all hypotheses of Sub-step 10.1)*.

  Now check the $4$-tuple $(x, r, y, z)$ against Lemma 9.1 (Claim 4.4(a)):
  - $xx', rr', yy', zz' \in M$ are $4$ pairwise distinct edges of $M$;
  - $xr \in E(G)$ (just proved), $xy \in E(G)$ (hyp), $xz \in E(G)$ (hyp);
  - $ry \in E(G)$ (just proved) and $yz \in E(G)$ (hyp).

  By Lemma 9.1 applied to $(x, r, y, z)$, $G$ contains a $C_{2k}$, contradiction!  
  *(Notice how Defect L2 at `line 686` is eliminated completely: we never ask whether $r$ belongs to a pre-chosen $W(x)$.)*

- **Branch 10.2 (No such path exists):** Assume no $(z, M')$-path of length $L = 2k - 4$ exists.  
  Apply Corollary 8.1 (`xmPath_failure_cases`) to $(M', z, L = 2k - 4)$ ($|M'| \ge 4 \ge 3$, $2 \le L \le |M'| - 2 < |M'| - 1$):
  - Cases (i) ($L = 1$) and (iii) ($L = 3$) are impossible since $L = 2k - 4$ is even.
  - Hence Case (ii) MUST hold: $2k - 4 = 2$ (so **$k = 3$** and $|M'| = 4$) and **$M'$ is $z$-special**.

  By Lemma 5.1 (`special_card4_has_C6`), $G[V(M')]$ contains a $C_6 = C_{2k}$, contradiction! $\square$

**Corollary 10.3 (Universal Claim 4.4, `claim44_transversal_indep`).**  
*For every $x \in V(M)$ and every valid $x$-transversal $W$, if $W$ is not an independent set of $G$, then $G$ contains a $C_{2k}$.*

*Proof.* Let $y, z \in W$ satisfy $yz \in E(G)$. By looplessness $y \neq z$. By (T1), $xy, xz \in E(G)$ and $y, z \in V(M \setminus \{xx'\})$, so $yy' \neq xx'$ and $zz' \neq xx'$; by (T2), $y \neq z \implies yy' \neq zz'$. Thus $x, y, z$ lie on $3$ pairwise distinct edges of $M$ with $xy, xz, yz \in E(G)$, so Lemma 10.2 yields a $C_{2k}$. $\square$

---

### Step 11: Claim 4.5 — $4$-Edge Fan with a Mate-$P_3$ & Universal Corollary 4.5 (`Claims44_45.lean`: `claim45_P3_primes`, `claim45_transversal_no_P3`)

*(Corresponds to CCKP Claim 4.5, `Main_2020_3_22.tex:697–729`; repairs Defect L2 at `line 706`.)*

**Sub-step 11.1 (Oriented Auxiliary Lemma for $k \ge 4$, `claim45_aux`).**  
*Assume $k \ge 4$. Suppose $x, y, z, w \in V(M)$ lie on $4$ pairwise distinct edges $xx', yy', zz', ww' \in M$, and satisfy*
$$xy, xz, xw \in E(G), \qquad y'z', z'w' \in E(G), \qquad \text{and} \qquad yw' \in E(G).$$
*Then $G$ contains a $C_{2k}$.*

*Proof.* Set $M' := M \setminus \{xx', yy', zz'\}$. Since $k \ge 4$ and $xx', yy', zz'$ are distinct edges of $M$, $M'$ is a matching and strong clique of $G$ of size
$$|M'| = 2k - 3 \ge 8 - 3 = 5 \ge 3,$$
and $ww' \in M'$ (so $w' \in V(M')$). Set $L := 2k - 5$. Since $k \ge 4$, $L$ satisfies $3 \le L = |M'| - 2 < |M'| - 1$.

- **Branch 11.1 (Path exists):** Suppose there exists a $(w', M')$-path $P$ of length $2k - 5$ ending at $r \in V(M')$.  
  Then $|V(P)| = (2k - 5) + 1 = 2k - 4 \ge 4$, $V(P) \subseteq V(M') = V(M) \setminus \{x, x', y, y', z, z'\}$, and by Proposition 3.1, $r' \notin V(P)$ and $rr' \in M' \setminus \{ww'\}$. Hence $xx', yy', zz', ww', rr' \in M$ are $5$ pairwise distinct edges of $M$, and $\{x, x', y, y', z, z', r'\} \cap V(P) = \emptyset$.  
  By Proposition 1.2(5) applied to $xx'$ and $rr'$, at least one of $rx, rx', r'x, r'x'$ belongs to $E(G)$. In each of the $4$ cases, Proposition 1.3 (`glue_path_cycle`) applied to $P$ (from $w'$ to $r$, length $2k - 5$) and the $4$-vertex closing tail $Q$ below yields a simple cycle of length $(2k - 5) + 1 + 4 = 2k$:

  | Edge in $E(G)$ | Closing tail $Q$ (4 distinct vertices $\notin V(P)$) | Resulting $C_{2k}$ | Edge verification for $r \to Q \to w'$ |
  |---|---|---|---|
  | $rx \in E(G)$ | $(x, y, y', z')$ | $w' \xrightarrow{P} r - x - y - y' - z' - w'$ | $rx$ (case), $xy$ (hyp), $yy' \in M$, $y'z'$ (hyp), $z'w'$ (hyp) |
  | $rx' \in E(G)$ | $(x', x, z, z')$ | $w' \xrightarrow{P} r - x' - x - z - z' - w'$ | $rx'$ (case), $x'x \in M$, $xz$ (hyp), $zz' \in M$, $z'w'$ (hyp) |
  | $r'x \in E(G)$ | $(r', x, z, z')$ | $w' \xrightarrow{P} r - r' - x - z - z' - w'$ | $rr' \in M$, $r'x$ (case), $xz$ (hyp), $zz' \in M$, $z'w'$ (hyp) |
  | $r'x' \in E(G)$ | $(r', x', x, y)$ | $w' \xrightarrow{P} r - r' - x' - x - y - w'$ | $rr' \in M$, $r'x'$ (case), $x'x \in M$, $xy$ (hyp), $yw'$ (hyp) |

- **Branch 11.2 (No such path exists):** Assume no $(w', M')$-path of length $L = 2k - 5$ exists.  
  Apply Corollary 8.1 (`xmPath_failure_cases`) to $(M', w', L = 2k - 5)$ ($|M'| \ge 5 \ge 3$, $3 \le L \le |M'| - 2 < |M'| - 1$):
  - Since $L \ge 3$, Cases (i) ($L = 1$) and (ii) ($L = 2$) are impossible.
  - Hence Case (iii) MUST hold: $2k - 5 = 3$ (so **$k = 4$** and $|M'| = 5$) and **$M'$ is $(w')'$-special $= w$-special**.

  By Lemma 5.2 (`special_card5_has_triangle`), $M'$ (hence $M$) contains three vertices on three pairwise distinct edges of $M$ forming a triangle. Applying Lemma 10.2 (Claim 4.4(b)) yields a $C_8 = C_{2k}$. $\square$

**Lemma 11.2 (Claim 4.5, `claim45_P3_primes`).**  
*Suppose $x, y, z, w \in V(M)$ lie on $4$ pairwise distinct edges $xx', yy', zz', ww' \in M$, and satisfy*
$$xy, xz, xw \in E(G) \qquad \text{and} \qquad y'z', z'w' \in E(G).$$
*Then $G$ contains a $C_{2k}$.*

*Proof.*
- **Case $k = 3$:** Consider $x - y - y' - z' - w' - w - x$. Since $xx', yy', zz', ww'$ are $4$ pairwise distinct edges of $M$, the $6$ vertices $x, y, y', z', w', w$ are pairwise distinct, and $xy$ (hyp), $yy' \in M$, $y'z'$ (hyp), $z'w'$ (hyp), $w'w \in M$, $wx$ (hyp) all lie in $E(G)$. This is a $C_6 = C_{2k}$.
- **Case $k \ge 4$:** Suppose for contradiction that $G$ is $C_{2k}$-free.
  1. $yw \notin E(G)$: otherwise $(x, y, w)$ forms a triangle on the $3$ distinct edges $xx', yy', ww' \in M$, contradicting Lemma 10.2 (Claim 4.4(b)).
  2. $y'w' \notin E(G)$: otherwise $(y', z', w')$ forms a triangle on the $3$ distinct edges $yy', zz', ww' \in M$ ($y'z', z'w', y'w' \in E(G)$), contradicting Lemma 10.2 (Claim 4.4(b)).  
     *(Repair of Defect L2 at `Main_2020_3_22.tex:706`: the triangle $(y', z', w')$ triggers Claim 4.4(b) directly without invoking any pre-chosen $W(y')$!)*
  3. By Proposition 1.2(5) applied to $yy'$ and $ww'$, since $yw, y'w' \notin E(G)$, we must have $yw' \in E(G)$ or $wy' \in E(G)$.
     - If $yw' \in E(G)$, apply Sub-step 11.1 (`claim45_aux`) to $(x, y, z, w)$ to get $C_{2k}$, contradiction.
     - If $wy' \in E(G)$, note that swapping $y \leftrightarrow w$ preserves all hypotheses of Lemma 11.2 ($xx', ww', zz', yy'$ distinct; $xw, xz, xy \in E(G)$; $w'z', z'y' \in E(G)$) and turns $wy' \in E(G)$ into the oriented edge needed by Sub-step 11.1; applying Sub-step 11.1 to $(x, w, z, y)$ gives $C_{2k}$, contradiction! $\square$

**Corollary 11.3 (Universal Claim 4.5, `claim45_transversal_no_P3`).**  
*For every $x \in V(M)$ and every valid $x$-transversal $W$, if $G[W']$ contains a $P_3$ (i.e., $y'z', z'w' \in E(G)$ for pairwise distinct $y', z', w' \in W'$), then $G$ contains a $C_{2k}$.*

*Proof.* By (T1)–(T2) and injectivity of $u \mapsto u'$, the mates $y, z, w \in W$ are pairwise distinct and satisfy $xy, xz, xw \in E(G)$, with $xx', yy', zz', ww'$ pairwise distinct edges of $M$. Lemma 11.2 immediately yields a $C_{2k}$. $\square$

---

### Step 12: Claim 4.6 Subcases 1 and 2 (`Claim46_Main.lean`: `claim46_subcase1`, `claim46_subcase2`)

*(Corresponds to CCKP Claim 4.6, `Main_2020_3_22.tex:748–791`; repairs Defect L3 at `line 748`, L4a, L4c, and `line 784`.)*

Before proving Claim 4.6 as a whole (Step 13), we factor out its two oriented subcases cleanly so every hypothesis and range inequality is explicit. In both lemmas, $x, y, z, w \in V(M)$ lie on $4$ pairwise distinct edges $xx', yy', zz', ww' \in M$, and we set
$$M' := M \setminus \{yy', zz', ww'\}.$$
Since $yy', zz', ww'$ are $3$ distinct edges of $M$, **$M'$ is a matching and strong clique of $G$ of size $|M'| = 2k - 3 \ge 3$** (fixing Defect L3 at `line 748`), and $xx' \in M'$ (so $x \in V(M')$).

**Lemma 12.1 (Claim 4.6 Subcase 1 — $wz' \in E(G)$, `claim46_subcase1`).**  
*Suppose $x, y, z, w \in V(M)$ lie on $4$ pairwise distinct edges of $M$, with*
$$xy, xz, xw \in E(G), \qquad y'z' \in E(G), \qquad yw' \in E(G), \qquad \text{and} \qquad wz' \in E(G).$$
*Then $G$ contains a $C_{2k}$.*

*Proof.*
- **Case $k = 3$:** Consider $x - y - w' - w - z' - z - x$. Since $e_x, e_y, e_z, e_w$ are $4$ distinct edges of $M$, the $6$ vertices $x, y, w', w, z', z$ are pairwise distinct, and $xy$ (hyp), $yw'$ (hyp), $w'w \in M$, $wz'$ (hyp), $z'z \in M$, $zx$ (hyp) all lie in $E(G)$. This is a $C_6 = C_{2k}$.
- **Case $k \ge 4$:** Now $|M'| = 2k - 3 \ge 8 - 3 = 5 \ge 3$, and $L := 2k - 5$ satisfies $3 \le L = |M'| - 2 < |M'| - 1$.
  - **Branch 12.1a (Path exists):** Suppose there exists an $(x, M')$-path $P$ of length $2k - 5$ ending at $r \in V(M')$.  
    Then $|V(P)| = 2k - 4 \ge 4$, $V(P) \subseteq V(M') = V(M) \setminus \{y, y', z, z', w, w'\}$, and by Proposition 3.1, $r' \notin V(P)$ and $rr' \in M' \setminus \{xx'\}$. Hence $xx', yy', zz', ww', rr' \in M$ are $5$ pairwise distinct edges of $M$, and $\{y, y', z, z', w, w', r'\} \cap V(P) = \emptyset$.  
    By Proposition 1.2(5) applied to $rr'$ and $zz'$, at least one of $rz, rz', r'z, r'z'$ lies in $E(G)$. In each of the $4$ cases, Proposition 1.3 (`glue_path_cycle`) applied to $P$ (from $x$ to $r$, length $2k - 5$) and the $4$-vertex tail $Q$ below yields a simple cycle of length $(2k - 5) + 1 + 4 = 2k$:

    | Edge in $E(G)$ | Closing tail $Q$ (4 distinct vertices $\notin V(P)$) | Resulting $C_{2k}$ | Edge verification for $r \to Q \to x$ |
    |---|---|---|---|
    | $rz \in E(G)$ | $(z, z', y', y)$ | $x \xrightarrow{P} r - z - z' - y' - y - x$ | $rz$ (case), $zz' \in M$, $z'y'$ (hyp), $y'y \in M$, $yx$ (hyp) |
    | $rz' \in E(G)$ | $(z', w, w', y)$ | $x \xrightarrow{P} r - z' - w - w' - y - x$ | $rz'$ (case), $z'w$ (hyp), $ww' \in M$, $w'y$ (hyp), $yx$ (hyp) |
    | $r'z \in E(G)$ | $(r', z, z', w)$ | $x \xrightarrow{P} r - r' - z - z' - w - x$ | $rr' \in M$, $r'z$ (case), $zz' \in M$, $z'w$ (hyp), $wx$ (hyp) |
    | $r'z' \in E(G)$ | $(r', z', y', y)$ | $x \xrightarrow{P} r - r' - z' - y' - y - x$ | $rr' \in M$, $r'z'$ (case), $z'y'$ (hyp), $y'y \in M$, $yx$ (hyp) |

  - **Branch 12.1b (No such path exists):** Assume no $(x, M')$-path of length $L = 2k - 5$ exists.  
    Apply Corollary 8.1 (`xmPath_failure_cases`) to $(M', x, L = 2k - 5)$ ($|M'| \ge 5 \ge 3$, $3 \le L \le |M'| - 2 < |M'| - 1$): since $L \ge 3$, Cases (i) and (ii) are impossible, so Case (iii) MUST hold: $2k - 5 = 3$ (**$k = 4$**, $|M'| = 5$) and **$M'$ is $x'$-special**.  
    By Lemma 5.2 (`special_card5_has_triangle`), $M'$ contains a triangle on $3$ pairwise distinct edges of $M$; by Lemma 10.2 (Claim 4.4(b)), $G$ contains a $C_8 = C_{2k}$. $\square$

**Lemma 12.2 (Claim 4.6 Subcase 2 — $w'z \in E(G)$, uniform for ALL $k \ge 3$, `claim46_subcase2`).**  
*Suppose $x, y, z, w \in V(M)$ lie on $4$ pairwise distinct edges of $M$, with*
$$xy, xz, xw \in E(G), \qquad y'z' \in E(G), \qquad yw' \in E(G), \qquad \text{and} \qquad w'z \in E(G).$$
*Then $G$ contains a $C_{2k}$.*

*Proof.* Recall $|M'| = 2k - 3 \ge 3$ and $x \in V(M')$. Set $L := 2k - 5$. For **every $k \ge 3$**, $L$ satisfies
$$1 \le L = |M'| - 2 < |M'| - 1.$$
(Specifically, at $k = 3$ we have $|M'| = 3$ and $L = 1 \le 2$; at $k \ge 4$ we have $|M'| \ge 5$ and $L \ge 3$.)

- **Branch 12.2a (Path exists):** Suppose there exists an $(x, M')$-path $P$ of length $2k - 5$ ending at $r \in V(M')$.  
  Then $|V(P)| = 2k - 4 \ge 2$ (when $k = 3$, $P = xr$ is a single edge of length $1$!), $V(P) \subseteq V(M') = V(M) \setminus \{y, y', z, z', w, w'\}$, and by Proposition 3.1, $r' \notin V(P)$ and $rr' \in M' \setminus \{xx'\}$. Hence $xx', yy', zz', ww', rr' \in M$ are $5$ pairwise distinct edges of $M$, and $\{y, y', z, z', w, w', r'\} \cap V(P) = \emptyset$.  
  By Proposition 1.2(5) applied to $rr'$ and $zz'$, at least one of $rz, rz', r'z, r'z'$ lies in $E(G)$. In each of the $4$ cases, Proposition 1.3 (`glue_path_cycle`) applied to $P$ (from $x$ to $r$, length $2k - 5 \ge 1$) and the $4$-vertex tail $Q$ below yields a simple cycle of length $(2k - 5) + 1 + 4 = 2k \ge 6$:

  | Edge in $E(G)$ | Closing tail $Q$ (4 distinct vertices $\notin V(P)$) | Resulting $C_{2k}$ (at $k = 3$: $P = x - r$) | Edge verification for $r \to Q \to x$ |
  |---|---|---|---|
  | $rz \in E(G)$ | $(z, z', y', y)$ | $x \xrightarrow{P} r - z - z' - y' - y - x$ | $rz$ (case), $zz' \in M$, $z'y'$ (hyp), $y'y \in M$, $yx$ (hyp) |
  | $rz' \in E(G)$ | $(z', z, w', w)$ | $x \xrightarrow{P} r - z' - z - w' - w - x$ | $rz'$ (case), $z'z \in M$, $zw'$ (hyp), $w'w \in M$, $wx$ (hyp) |
  | $r'z \in E(G)$ | $(r', z, w', w)$ | $x \xrightarrow{P} r - r' - z - w' - w - x$ | $rr' \in M$, $r'z$ (case), $zw'$ (hyp), $w'w \in M$, $wx$ (hyp) |
  | $r'z' \in E(G)$ | $(r', z', y', y)$ | $x \xrightarrow{P} r - r' - z' - y' - y - x$ | $rr' \in M$, $r'z'$ (case), $z'y'$ (hyp), $y'y \in M$, $yx$ (hyp) |

- **Branch 12.2b (No such path exists):** Assume no $(x, M')$-path of length $L = 2k - 5$ exists.  
  Apply Corollary 8.1 (`xmPath_failure_cases`) to $(M', x, L = 2k - 5)$ ($|M'| \ge 3$, $1 \le L \le |M'| - 2 < |M'| - 1$):
  - Case (ii) requires $2k - 5 = 2$, which is impossible since $2k - 5$ is odd.
  - Thus either Case (i) or Case (iii) holds:

  - **Subcase 12.2b(i): $L = 2k - 5 = 1$ (so $k = 3$, $|M'| = 3$) and $\forall u \in V(M' \setminus \{xx'\}),\; xu \notin E(G)$.**  
    Since $|M' \setminus \{xx'\}| = 3 - 1 = 2$, let $e_a, e_b$ be the two distinct edges of $M' \setminus \{xx'\}$. By Lemma 6.3(1) applied to $(M', x)$, $x'$ has a neighbor in $e_a$ and a neighbor in $e_b$. Fix endpoints $a' \in e_a$ and $b' \in e_b$ such that $x'a' \in E(G)$ and $x'b' \in E(G)$, and let $a := (a')'$, $b := (b')'$ be their $M$-mates.  
    *(This explicit choice replaces CCKP `line 784`'s informal `\{a', b'\} = W(x') \setminus \{y, y', z, z', w, w'\}` and avoids any non-uniqueness of $W(x')$.)*  
    Note that $xx', yy', zz', ww', aa', bb'$ are all $6$ distinct edges of $M$, so all $12$ vertices $x, x', y, y', z, z', w, w', a, a', b, b'$ are pairwise distinct.
    - **If $ya \in E(G)$ and $yb \in E(G)$:** Then $y - a - a' - x' - b' - b - y$ has $6$ distinct vertices and edges $ya$ (case), $aa' \in M$, $a'x'$ (choice), $x'b'$ (choice), $b'b \in M$, $by$ (case), forming a $C_6 = C_{2k}$.
    - **Otherwise, $ya \notin E(G)$ or $yb \notin E(G)$:** Observe that the hypotheses on $(a, a')$ and $(b, b')$ are identical ($e_a, e_b$ are distinct edges of $M' \setminus \{xx'\}$ with $x'a', x'b' \in E(G)$); in fact, the argument below uses only a single edge $cc' \in M' \setminus \{xx'\}$ with $x'c' \in E(G)$ and $yc \notin E(G)$. Fix $c \in \{a, b\}$ with $yc \notin E(G)$ (so $x'c' \in E(G)$ and $cc' \in M' \setminus \{xx'\}$).  
      By Proposition 1.2(5) applied to $yy'$ and $cc'$, since $yc \notin E(G)$, at least one of $c'y, c'y', cy'$ belongs to $E(G)$. Each of the $3$ cases gives an explicit $C_6 = C_{2k}$ (on $6$ pairwise distinct vertices among $\{x, x', y, y', z, z', w, w', c, c'\}$):

      | Edge in $E(G)$ | Explicit $C_6$ (`list_to_isCycle`) | Edge verification |
      |---|---|---|
      | $c'y \in E(G)$ | $x - x' - c' - y - w' - w - x$ | $xx' \in M$, $x'c'$ (choice), $c'y$ (case), $yw'$ (hyp), $w'w \in M$, $wx$ (hyp) |
      | $c'y' \in E(G)$ | $x - x' - c' - y' - z' - z - x$ | $xx' \in M$, $x'c'$ (choice), $c'y'$ (case), $y'z'$ (hyp), $z'z \in M$, $zx$ (hyp) |
      | $cy' \in E(G)$ | $x - x' - c' - c - y' - y - x$ | $xx' \in M$, $x'c'$ (choice), $c'c \in M$, $cy'$ (case), $y'y \in M$, $yx$ (hyp) |

  - **Subcase 12.2b(iii): $L = 2k - 5 = 3$ (so $k = 4$, $|M'| = 5$) and $M'$ is $x'$-special.**  
    By Lemma 5.2 (`special_card5_has_triangle`), $M'$ contains a triangle on $3$ pairwise distinct edges of $M$; by Lemma 10.2 (Claim 4.4(b)), $G$ contains a $C_8 = C_{2k}$.  
    *(Minor simplification over CCKP `line 789`, which invoked Claim 4.5 on $G[W'(x')] \supseteq P_3$; using `special_card5_has_triangle` + Claim 4.4(b) is equally valid, completely transversal-free, uniform with Steps 11 and 12.1, and matches [PLAN.md:461](file:///workspace/research/STRC6/cckp43/PLAN.md#L461).)* $\square$

---

### Step 13: Claim 4.6 — $4$-Edge Fan with a Mate-Edge & Universal Corollary 4.6 (`Claim46_Main.lean`: `claim46_edge_primes`, `claim46_transversal_indep`)

*(Corresponds to CCKP Claim 4.6 setup, `Main_2020_3_22.tex:737–748`; repairs Defect L2 at `line 745`.)*

**Lemma 13.1 (Claim 4.6, `claim46_edge_primes`).**  
*Suppose $x, y, z, w \in V(M)$ lie on $4$ pairwise distinct edges $xx', yy', zz', ww' \in M$, and satisfy*
$$xy, xz, xw \in E(G) \qquad \text{and} \qquad y'z' \in E(G).$$
*Then $G$ contains a $C_{2k}$.*

*Proof.* Suppose for contradiction that $G$ is $C_{2k}$-free.
1. **$\{y, z, w\}$ is an independent set:** For any two distinct vertices $u, v \in \{y, z, w\}$, if $uv \in E(G)$ then $(x, u, v)$ forms a triangle on $3$ pairwise distinct edges of $M$, contradicting Lemma 10.2 (Claim 4.4(b)). Thus $yz, yw, zw \notin E(G)$.
2. **$w'y' \notin E(G)$ and $w'z' \notin E(G)$:**
   - If $w'y' \in E(G)$, then $(x, w, y, z)$ satisfies Lemma 11.2 (Claim 4.5: $4$ distinct edges, $xw, xy, xz \in E(G)$, and $w'y', y'z' \in E(G)$), contradiction.
   - If $w'z' \in E(G)$, then $(x, y, z, w)$ satisfies Lemma 11.2 (Claim 4.5: $4$ distinct edges, $xy, xz, xw \in E(G)$, and $y'z', z'w' \in E(G)$), contradiction.
3. **Not both $wy' \in E(G)$ and $wz' \in E(G)$:** If both $wy' \in E(G)$ and $wz' \in E(G)$, then $(z', y', w)$ forms a triangle on the $3$ pairwise distinct edges $zz', yy', ww' \in M$ ($y'z', wy', wz' \in E(G)$), contradicting Lemma 10.2 (Claim 4.4(b)).  
   *(Repair of Defect L2 at `Main_2020_3_22.tex:745`: the triangle $(z', y', w)$ triggers Claim 4.4(b) directly without invoking any pre-chosen $W(z')$!)*
4. **Explicit symmetry reduction ($wy' \notin E(G)$):** By (3), at least one of $wy', wz'$ is not in $E(G)$. Notice that all hypotheses of Lemma 13.1 ($e_x, e_y, e_z, e_w$ distinct; $xy, xz, xw \in E(G)$; $y'z' \in E(G)$) and conclusions (1)–(3) are completely symmetric under swapping $(y, y') \leftrightarrow (z, z')$. Therefore, relabelling $y \leftrightarrow z$ if $wy' \in E(G)$ and $wz' \notin E(G)$, we may assume without loss of generality that **$wy' \notin E(G)$**.
5. **Forcing $yw' \in E(G)$:** By Proposition 1.2(5) applied to $yy'$ and $ww'$, since $yw \notin E(G)$ (by 1), $y'w' \notin E(G)$ (by 2), and $wy' \notin E(G)$ (by 4), we MUST have **$yw' \in E(G)$**.
6. **Dispatch to Subcase 1 or Subcase 2:**
   - If **$wz' \in E(G)$**, Lemma 12.1 (`claim46_subcase1`) yields a $C_{2k}$, contradiction.
   - If **$wz' \notin E(G)$**, then by Proposition 1.2(5) applied to $zz'$ and $ww'$, since $zw \notin E(G)$ (by 1), $z'w' \notin E(G)$ (by 2), and $wz' \notin E(G)$, we MUST have **$w'z \in E(G)$**; then Lemma 12.2 (`claim46_subcase2`) yields a $C_{2k}$, contradiction!

Hence $G$ contains a $C_{2k}$. $\square$

**Corollary 13.2 (Universal Claim 4.6 for Transversals of Size $\ge 3$, `claim46_transversal_indep`).**  
*For every $x \in V(M)$ and every valid $x$-transversal $W$ with **$|W| \ge 3$**, if $W'$ is not an independent set of $G$, then $G$ contains a $C_{2k}$.*

*Proof.* Let $y', z' \in W'$ satisfy $y'z' \in E(G)$, with $y, z \in W$. By looplessness $y' \neq z'$, so $y \neq z$. Since $|W| \ge 3$, $|W \setminus \{y, z\}| = |W| - 2 \ge 1$, so we may pick a third vertex $w \in W \setminus \{y, z\}$. Because $W$ is a valid $x$-transversal, (T1)–(T2) imply that $xx', yy', zz', ww'$ are $4$ pairwise distinct edges of $M$ and $xy, xz, xw \in E(G)$. Since $y'z' \in E(G)$, Lemma 13.1 immediately yields a $C_{2k}$. $\square$

---

### Step 14: Existence of a Valid Transversal of Size $k$ (Repair L4d) (`Claim46_Main.lean`: `exists_large_transversal`)

*(Replaces CCKP `lines 732–733`: global maximality of $|W(x)|$ is unnecessary; pigeonhole on a single arbitrary edge of $M$ suffices!)*

**Lemma 14.1 (`exists_large_transversal`).**  
*Since $k \ge 3$ and $|M| = 2k$, there exist a vertex $x \in V(M)$ and a valid $x$-transversal $W$ such that $|W| = k$.*

*Proof.* Since $|M| = 2k \ge 6 \ge 1$, pick any edge $e_0 = x_0 x_0' \in M$, and set $M_{\mathrm{rest}} := M \setminus \{e_0\}$, so $|M_{\mathrm{rest}}| = 2k - 1$. Define
$$S_0 := \{e \in M_{\mathrm{rest}} : \exists u \in e,\; x_0 u \in E(G)\}, \qquad S_1 := \{e \in M_{\mathrm{rest}} : \exists u \in e,\; x_0' u \in E(G)\}.$$
For every $e \in M_{\mathrm{rest}}$, Proposition 1.2(5) applied to $e_0$ and $e$ implies that there is an edge between $\{x_0, x_0'\}$ and $e$, so $e \in S_0 \cup S_1$. Thus $M_{\mathrm{rest}} = S_0 \cup S_1$, whence
$$|S_0| + |S_1| \ge |S_0 \cup S_1| = |M_{\mathrm{rest}}| = 2k - 1.$$
If both $|S_0| \le k - 1$ and $|S_1| \le k - 1$, then $|S_0| + |S_1| \le 2k - 2 < 2k - 1$, impossible. Hence at least one of $|S_0|, |S_1|$ is $\ge k$. Fix $x \in \{x_0, x_0'\}$ whose corresponding edge set $S_x \subseteq M \setminus \{xx'\}$ satisfies $|S_x| \ge k$.

Choose any subset $T \subseteq S_x$ of exact cardinality $|T| = k$. For each edge $e \in T$, pick one endpoint $f(e) \in e$ such that $x f(e) \in E(G)$ (such an endpoint exists by definition of $S_x$), and set
$$W := \{f(e) : e \in T\}.$$
We verify that $W$ is a valid $x$-transversal of size $k$:
- Because $M$ is a matching, distinct edges $e_1, e_2 \in T$ are disjoint, so $f : T \to V(M \setminus \{xx'\})$ is injective; hence $|W| = |T| = k$.
- For every $u = f(e) \in W$, $e \in T \subseteq M \setminus \{xx'\}$ gives $u \in V(M \setminus \{xx'\})$, and $xu = x f(e) \in E(G)$ by choice of $f$, establishing (T1).
- If $u = f(e_1) \in W$ and $v = f(e_2) \in W$ satisfy $uu' = vv'$, then $e_1 = uu' = vv' = e_2$, whence $u = f(e_1) = f(e_2) = v$, establishing (T2). $\square$

---

### Step 15: Final Assembly of Corrected CCKP Lemma 4.3 (`Claim46_Main.lean`: `cckp_lemma43`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`)

**Proof of Theorem (Corrected CCKP Lemma 4.3 — Positive Form, `cckp_lemma43`).**  
Suppose for contradiction that $G$ contains no $C_{2k}$.
1. By Lemma 14.1 (`exists_large_transversal`), fix $x \in V(M)$ and a valid $x$-transversal $W$ of size $|W| = k$. Note that $|W| = k \ge 3$.
2. By Corollary 10.3 (`claim44_transversal_indep`), since $G$ is $C_{2k}$-free, **$W$ is an independent set of $G$**.
3. By Corollary 13.2 (`claim46_transversal_indep`, applicable since $|W| = k \ge 3$), since $G$ is $C_{2k}$-free, **$W' = \{u' : u \in W\}$ is an independent set of $G$**.
4. By Corollary 2.3 (`bipartite_matching_cycle`, using Theorem 2.1 + Lemma 2.2 on the valid $x$-transversal $W$ of size $k \ge 3$ with both $W$ and $W'$ independent), **$G$ contains a $C_{2k}$**, contradicting our assumption!

Therefore $G$ contains a $C_{2k}$. $\blacksquare$

**Proof of Corollary (Contrapositive Bound for Strong Cliques, `cckp_lemma43_card_le` / `cckp_lemma43_mathlib` / `cckp_lemma43_subgraph`).**  
Let $k \ge 3$, let $G$ be a $C_{2k}$-free simple graph, let $C \subseteq E(G)$ be a finite strong clique of $G$ (under either $\operatorname{StrongAdj}_G$ or $\operatorname{dist}_{L(G)} \le 2$, equivalent by Proposition 1.1), and let $M \subseteq C$ be a matching of $G$. Suppose for contradiction that $|M| \ge 2k$. Choose any subset $M_0 \subseteq M$ with $|M_0| = 2k$. By strong-clique heredity (§1.1(3), since $M_0 \subseteq M \subseteq C$) and Proposition 1.2(3) (since $M_0 \subseteq M$), $M_0$ is both a strong clique of $G$ and a matching of $G$. By the Positive Form (`cckp_lemma43`), $G$ contains a $C_{2k}$, contradicting $C_{2k}$-freeness. Hence $|M| \le 2k - 1$. $\blacksquare$

---

## 7. Step-to-Lean Mapping Table and Disagreements with `PLAN.md`

### 7.1 Complete Step-by-Step Mapping to [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md)

| Proof Step / Section | Mathematical Content | Planned Lean Module (`CCKP43/`) | Planned Lean Declaration Name(s) in `PLAN.md` | Alignment Status |
|---|---|---|---|---|
| **§1.1(1–3)** | `StrongAdj`, strong clique, ordinary matching | `Defs.lean` | `StrongAdj`, `IsStrongCliqueSet`, `IsMatchingSet` | Exact match |
| *(Lean-API bridge)* | Equivalence between `IsMatchingSet` and Mathlib `Subgraph.IsMatching` | `Defs.lean` | `isMatchingSet_of_subgraph_isMatching`, `exists_subgraph_isMatching_of_isMatchingSet` | Lean-API wrapper (not proved in prose §1.1(1–3); matches `PLAN.md:97–107, 238`) |
| **Step 1 (Prop. 1.1)** | $\operatorname{StrongAdj}_G(e_1, e_2) \iff \operatorname{dist}_{L(G)}(e_1, e_2) \le 2$ | `Defs.lean` | `strongAdj_iff_lineGraph_edist_le_two` | Exact match |
| **Step 1 (Prop. 1.2)** | $V(M)$, mate involution $v'$, subsets, disjoint-edge strong adjacency | `Defs.lean` | `MVerts`, `mem_MVerts_iff`, `mate`, `mate_spec`, `mate_adj`, `mate_ne`, `mate_mem_MVerts`, `mate_eq_iff`, `mate_mate`, `mate_injOn`, `same_edge_iff`, `mate_of_subset`, `IsMatchingSet.subset`, `IsStrongCliqueSet.subset`, `mem_MVerts_erase_iff`, `strongAdj_matching_edges` | Exact match |
| **Step 1 (Props. 1.3–1.4)** | List-based paths, `list_to_isCycle`, cycle gluing `P ++ Q`, cycle degree $\ge 2$ | `Defs.lean` | `pathEdges`, `pathEdges_append_cons`, `mem_pathEdges_endpoints`, `listToWalk`, `list_to_isCycle`, `glue_path_cycle`, `isCycle_exists_two_adj` | Exact match |
| **Step 2 (Thm. 2.1)** | Rédei's theorem for semicomplete relations (proved in full) | `BipartitePath.lean` | `insertChain_spec`, `redei_hamiltonian_path` | Exact match |
| **Step 2 (Lemma 2.2 & Cor. 2.3)** | CCKP Lemma 2.1 Part 1 ($P_{2t}$) + closing with $x$ to $C_{2k}$ | `BipartitePath.lean` | `altList` (+ length/head/last/chain/nodup), `bipartite_matching_cycle` | **Note D1** (packaged together; see §7.2) |
| **Step 3 (Prop. 3.1)** | $(x, M)$-path definition, $r' \notin V(P)$, $r \notin \{x, x'\}$ | `Special.lean` | `IsXMPath`, `IsXMPath.end_mate_not_mem`, `IsXMPath.end_ne_start_and_mate`, `IsXMPath.end_edge_ne_start_edge` | Exact match |
| **Step 3 (Prop. 3.2)** | Coordinate-free $x$-special, $|A_x| = m - 1$, partition of $V(M)$ | `Special.lean` | `specialA`, `IsXSpecial`, `specialA_card`, `specialA_disjoint_mates` | **Note D2** (indexed equivalence proved here, not needed in Lean) |
| **Step 4 (Obs. 4.1(a))** | Observation 4.1(a): no length-$2$ $(x, M)$-path $\iff x$-special | `Special.lean` | `obs41_a` | Exact match |
| **Step 4 (Obs. 4.1(b))** | Observation 4.1(b): $x$-special $\implies$ paths of all lengths $\ell \in \{1,\dots,m\}\setminus\{2\}$ | `Special.lean` | `obs41_b` | Exact match |
| **Step 5 (Lemma 5.1)** | Size-$4$ special matching contains $C_6$ (L4c) | `Special.lean` | `special_card4_has_C6` | Exact match |
| **Step 5 (Lemma 5.2)** | Size-$5$ special matching contains $3$-edge triangle (L4c) | `Special.lean` | `special_card5_has_triangle` | Exact match |
| **Step 6 (Lemma 6.1)** | Prepending non-matching edge $xy$ to $(y, M')$-path | `PathLemma.lean` | `xmPath_prepend_nonM` | Exact match |
| **Step 6 (Lemma 6.2)** | Mate-lifting helper from $(v', M)$-path when $v$ isolated in $M \setminus \{vv'\}$ (L4a) | `PathLemma.lean` | `xmPath_lift_from_mate` | **Note D3** (unused `hS` param in `PLAN.md`) |
| **Step 6 (Lemma 6.3)** | Isolated endpoint $v \implies v'$ hits every edge of $M \setminus \{vv'\}$ | `PathLemma.lean` | `mate_has_nbr_of_isolated` | **Note D4** (per-edge vs existential form) |
| **Step 7 (Lemma 7.1)** | CCKP Lemma 4.2 (`lem:path1`) by strong induction on $\ell$ | `PathLemma.lean` | `lem_path1` | Exact match |
| **Step 8 (Cor. 8.1)** | Three-case Failure Corollary (L4a bundled) | `PathLemma.lean` | `xmPath_failure_cases` | Exact match |
| **§1.1(8)** | L1-corrected valid $x$-transversal predicate | `Claims44_45.lean` | `IsTransversal` | Exact match |
| **Step 9 (Lemma 9.1)** | Claim 4.4(a): $4$-edge fan with $P_3 \implies C_{2k}$ | `Claims44_45.lean` | `claim44_P3` | Exact match |
| **Step 10 (Sub-step 10.1)** | Symmetric edge-forcing helper ($r \sim a$) (L4b) | `Claims44_45.lean` | `claim44_part2_forces_adj` | Exact match |
| **Step 10 (Lemma 10.2 & Cor. 10.3)** | Claim 4.4(b) ($3$-edge triangle) + universal Claim 4.4 (L2-fixed) | `Claims44_45.lean` | `claim44_triangle`, `claim44_transversal_indep` | Exact match |
| **Step 11 (Sub-step 11.1, Lemma 11.2, Cor. 11.3)** | Claim 4.5 (oriented aux, $4$-edge mate-$P_3$, universal Claim 4.5, L2-fixed) | `Claims44_45.lean` | `claim45_aux`, `claim45_P3_primes`, `claim45_transversal_no_P3` | Exact match |
| **Step 12 (Lemmas 12.1 & 12.2)** | Claim 4.6 Subcase 1 ($wz'$) and Subcase 2 ($w'z$, uniform $k \ge 3$, L3-fixed) | `Claim46_Main.lean` | `claim46_subcase1`, `claim46_subcase2` | Exact match |
| **Step 13 (Lemma 13.1 & Cor. 13.2)** | Claim 4.6 ($4$-edge mate-edge) + universal Claim 4.6 for $|W| \ge 3$ (L2-fixed) | `Claim46_Main.lean` | `claim46_edge_primes`, `claim46_transversal_indep` | **Note D5** (explicit `3 ≤ W.card` required) |
| **Step 14 (Lemma 14.1)** | Existence of valid transversal of exact size $k$ (L4d) | `Claim46_Main.lean` | `exists_large_transversal` | Exact match |
| **Step 15 (Main Theorem & Cor.)** | Corrected CCKP Lemma 4.3 (positive, contrapositive, Mathlib, `Fin N`, `Subgraph`) | `Claim46_Main.lean` | `cckp_lemma43`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`, `cckp_lemma43_fin`, `cckp_lemma43_subgraph` | Exact match |
| **§2.1** | $k = 2$ counterexample ($x_1$-special matching of size $4$ on $8$ vertices) | `Sanity.lean` | `k2_counterexample` | **Note D6** (minor wording slip in `PLAN.md` sketch) |
| **§2.2** | Sharpness example for all $k \ge 3$ (hairy $K_{2k-1}$ on $4k - 2$ vertices) + anti-vacuity | `Sanity.lean` | `hairyK_tight`, `hairyK5_matching_decide`, `positive_nonvacuity_k3`, `subgraph_nonvacuity_k3` (S5) | **Note D7** (S5 missing from Module 7 list in `PLAN.md`) |

### 7.2 Flagged Disagreements, Refinements, and Minor Inconsistencies with `PLAN.md`

There are **zero mathematical conflicts** between this proof and [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md): every theorem statement, definition, and proof route aligns. In addition to the two `Subgraph.IsMatching` bridges in `Defs.lean` (`isMatchingSet_of_subgraph_isMatching`, `exists_subgraph_isMatching_of_isMatchingSet`; `PLAN.md:97–107, 238`), which are Lean-API wrappers rather than prose results in §1.1(1–3), we flag eight minor packaging or specification details (`D1–D8`) for the Lean builder and verifier:

- **D1 (`BipartitePath.lean`, `PLAN.md:396–411`):** In `PLAN.md`, `altList` directly produces the truncated $(2k - 1)$-vertex path $u_1 u_1' \dots u_{k-1} u_{k-1}' u_k$ (omitting $u_k'$ via `altList f [u] = [u]`) and `bipartite_matching_cycle` directly produces $C_{2k}$ without exporting CCKP Lemma 2.1 Part 1 ($P_{2t}$) as a standalone lemma. Our proof proves Lemma 2.1 Part 1 explicitly (Lemma 2.2) and derives `bipartite_matching_cycle` as Corollary 2.3; in Lean, `PLAN.md`'s direct `altList` packaging is equivalent and shorter. Notice also that `BipartitePath.lean` inlines the two conjuncts of `IsTransversal` in `bipartite_matching_cycle` because `IsTransversal` is defined downstream in `Claims44_45.lean`.
- **D2 (`Special.lean`, `PLAN.md:298–305`):** `PLAN.md` defines `IsXSpecial` coordinate-free and does not formalize the equivalence to CCKP's indexed definition (`Main_2020_3_22.tex:562–564`), since `IsXSpecial` is purely internal to the proof. Proposition 3.2(3) proves exact equivalence on paper so fidelity to CCKP is documented.
- **D3 (`PathLemma.lean`, `PLAN.md:345`):** `PLAN.md` includes `(hS : IsStrongCliqueSet G M)` in the signature of `xmPath_lift_from_mate`. As shown in Lemma 6.2, `hS` is **not used** in `xmPath_lift_from_mate` (only `hM : IsMatchingSet G M` is needed; `hS` is used in `mate_has_nbr_of_isolated`). Dropping `hS` from `xmPath_lift_from_mate` is slightly cleaner, though keeping it is harmless.
- **D4 (`PathLemma.lean`, `PLAN.md:352`):** `PLAN.md`'s one-line summary of `mate_has_nbr_of_isolated` omits the required `hM : IsMatchingSet G M` and `hS : IsStrongCliqueSet G M` hypotheses (obviously intended) and states only the existential conclusion `∃ u ∈ MVerts (M.erase s(v, mate M v)), G.Adj (mate M v) u`. Proving the slightly stronger per-edge lemma (Lemma 6.3(1): `∀ e ∈ M.erase s(v, mate M v), ∃ u ∈ e, G.Adj (mate M v) u`) also directly serves Step 12.2b(i) (`claim46_subcase2` Case (i)) without repeating the strong-cliquehood argument.
- **D5 (`Claim46_Main.lean`, `PLAN.md:462, 468`):** `PLAN.md:462` names `claim46_transversal_indep` without writing its full type. As proved in Corollary 13.2, `claim46_transversal_indep` **requires the hypothesis `3 ≤ W.card`** (needed to extract $w \in W \setminus \{y, z\}$; satisfied in `cckp_lemma43` since `W.card = k ≥ 3`).
- **D6 (`Sanity.lean`, `PLAN.md:489`):** In `PLAN.md:489`, the informal prose sketch for `k2_counterexample` reads *"2, 4, 6 have deg 2 with non-adjacent second neighbors to 0 except via 3, 5, 7"*, which is slightly garbled; the exact mathematical reason (proved cleanly in §2.1) is that any two distinct $x_i, x_j \in \{2, 4, 6\}$ have distinct second neighbors $x_i' \neq x_j'$ in $\{3, 5, 7\}$, so they share no common neighbor other than $0$ (`decide` over `Fin 8` or our 6-line degree proof both work cleanly in Lean).
- **D7 (`Sanity.lean`, `PLAN.md:477–492` vs. `521` & `613`):** `PLAN.md §3.1` (`line 521`) lists five anti-vacuity checks including **S5: `subgraph_nonvacuity_k3`**, whereas `PLAN.md §2.3 Module 7` (`lines 477–492`) and `PLAN.md §5 item 3` (`line 613`) list only the first four (`hairyK_tight`, `hairyK5_matching_decide`, `k2_counterexample`, `positive_nonvacuity_k3`). The Hydrogen builder should make sure to include `subgraph_nonvacuity_k3` in `Sanity.lean` so S5 is satisfied.
- **D8 (`AuditTypes.lean` & `cckp_lemma43_subgraph`, `PLAN.md:172–181, 608–613`):** Two verifier-specification nuances in `PLAN.md`: (a) `PLAN.md:608–613` instructs `AuditTypes.lean` to assert *"the exact types in §1.3"* for the 20 listed theorems, whereas `PLAN.md §1.3` only writes Lean signatures for `Defs.lean` (the 3 bridge theorems) and the 5 main theorems in `Claim46_Main.lean`; the Lean signatures for `obs41_a`, `obs41_b`, `lem_path1`, `xmPath_failure_cases`, and `redei_hamiltonian_path` appear in `PLAN.md §2.3`, while `claim44_transversal_indep`, `claim45_transversal_no_P3`, `claim46_transversal_indep`, and the `Sanity.lean` theorems are prose-described in `§2.3`; (b) `cckp_lemma43_subgraph` (`PLAN.md:181`) writes `(C.filter fun e => e ∈ S.edgeSet).card`, whose implicit `DecidablePred` instance is synthesized from `open scoped Classical`, so both `Claim46_Main.lean` and `AuditTypes.lean` must use the same `open scoped Classical` instance for their types to match definitionally.

---

## 8. Master Table of Departures from `Main_2020_3_22.tex` & Supporting Notes

### 8.1 Summary of All Departures from CCKP arXiv `2003.10139v1`

| ID | Preprint Location (`Main_2020_3_22.tex`) | Audit Reference | What Changed in This Proof and Why |
|---|---|---|---|
| **Notation** | `lines 577, 589, 637` | `PLAN.md §1.1` | Renamed Lemma 4.3's parameter $m \ge 3$ to $k \ge 3$ ($|M| = 2k \ge 6$, $C_{2k}$) to avoid colliding with $|M| = m$ in Obs. 4.1 and Lemma 4.2. |
| **Scope** | `line 81, 636` | `D2_AUDIT §1.2`, `PLAN.md §1.1` | Dropped unnecessary finiteness assumption on $V(G)$ (only $M$ finite is needed); confirmed no $\Delta(G)$, connectivity, maximality, or $E(H)$-minimality assumptions are needed. |
| **L1** | `lines 641–643` | `D2_AUDIT:156–163`, `D2B_AUDIT:71` | Excluded $x'$ from valid $x$-transversals ($W \subseteq V(M \setminus \{xx'\}) \cap N_G(x)$ instead of $V(M) \cap N_G(x)$), restoring disjointness of $\{x, x'\}$, $W$, and $W'$. |
| **L2** | `lines 642, 686, 706, 745` | `D2_AUDIT:165–171`, `D2B_AUDIT:72–76, 420–422` | Eliminated fixed per-vertex choice $W(v)$ (refuted by the 12-vertex counterexample to literal `line 706`). Proved Claims 4.4–4.6 in transversal-free form on $3$/$4$ distinct edges of $M$, with universal-over-all-valid-transversals corollaries. |
| **L3** | `line 748` | `D2_AUDIT:173–175`, `D2B_AUDIT:76` | Corrected `$|M'| = 2m - 3 \ge 5$` to `$|M'| = 2k - 3 \ge 3$` before branching into Claim 4.6 Subcases 1 and 2; restricted to $k \ge 4$ ($|M'| \ge 5$) only after handling $k = 3$ in Subcase 1. |
| **L4a** | `lines 607, 665, 688, 723, 765, 780` | `D2_AUDIT:145–147, 178`, `D2B_AUDIT:61–67` | Proved explicit Mate-Lifting Helper (Lemma 6.2) and 3-Case Failure Corollary (Corollary 8.1) covering all six implicit lifts from $v'$ to $v$. |
| **L4b** | `line 686` | `D2_AUDIT:179`, `D2B_AUDIT:74` | Replaced compressed *"By symmetry"* with explicit symmetric helper Sub-step 10.1 (`claim44_part2_forces_adj`) invoked on $(x, y)$ and $(y, x)$. |
| **L4c** | `lines 575–584, 692, 725, 767, 789` | `D2_AUDIT:135–140, 179–183`, `D2B_AUDIT:49–55` | Proved Observation 4.1(a)–(b) (Step 4) and size-$4$/size-$5$ special-matching consequences (Step 5) in full; uniformly closed Claim 4.6 Subcase 2 Case (iii) (`line 789`) via Lemma 5.2 + Claim 4.4(b) instead of Claim 4.5. |
| **L4d** | `lines 732–733, 784` | `D2_AUDIT:181`, `PLAN.md:464–466` | Replaced global maximization of $|W(x)|$ with 6-line pigeonhole on a single edge $e_0 \in M$ (Step 14); replaced informal `\{a', b'\} = W(x') \setminus \dots` (`line 784`) with direct selection from the $2$ edges of $M' \setminus \{xx'\}$ (Step 12.2b(i)). |
| **Self-contained** | `lines 299, 284–311` | `PLAN.md:388–412` | Proved Rédei's theorem in full (Theorem 2.1, also citing Rédei 1934) and omitted unused CCKP Lemma 2.1 Part 2. |

### 8.2 Supporting Computational Evidence (Non-Claim Context Only)

As supporting sanity checks only (not part of the mathematical proof):
- [D2_AUDIT.md §1.3–1.4](file:///workspace/research/STRC6/D2_AUDIT.md#L140-L212) reports exhaustive verification of Observation 4.1 and Lemma 4.2 on all $20{,}250$ pairs at $m = 3$ (`§1.3`, `lines 140, 150`), and (`§1.4`, `lines 186–212`) $0/10{,}000$ failures of Lemma 4.3 at $k = 3$ ($|M| = 6$), $0/1{,}000$ at $k = 4$ ($|M| = 8$), and `544 / 4,096` $C_4$-free minimal strong-clique matchings at $k = 2$.
- [RESULTS.md](file:///workspace/research/STRC6/d2b_runs/RESULTS.md) reports heuristic stress tests (`attack_step_counterexamples.py`: $1{,}500$ adversarial instances at $k = 3$ and $400$ at $k = 4$, all containing $C_{2k}$; `0` counterexamples).
- Symbolic check scripts (`/tmp/cpw/check_proof.py` via `run_low_d5.sh 50`, and re-checked in `/tmp/cpfix/check_v2.py`) verified all $8$ explicit paths in Lemma 7.1, all $30$ explicit cycles/glued tails ($19$ glued tails + $11$ explicit $C_6$'s; note `PLAN.md:49` splits the same $30$ cases as `16 + 14`) across Steps 5 and 9–12, the $12$-vertex L2 counterexample and its $k \ge 4$ lift (§3.2), the $8$-vertex $k = 2$ counterexample (§2.1), and $H_k$ for $k \in \{3, 4, 5\}$ (§2.2).

STATUS: V2 READY
