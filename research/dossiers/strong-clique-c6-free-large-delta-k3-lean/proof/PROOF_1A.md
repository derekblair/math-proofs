Write-up for Lean 4 formalization; NOT Lean-verified yet; no claim beyond cited verified inputs.

# Complete Proof of Target Theorem 1A: Strong Clique Number of $C_6$-Free Graphs for $\Delta \ge 11$

- **Date:** 2026-11-29 (PST)
- **Target Result (Theorem 1A):** Every finite simple $C_6$-free graph $G = (V, E)$ with maximum degree $\Delta(G) \le \Delta$ and $\Delta \ge 11$ satisfies
  $$\omega'_2(G) \le 5\Delta - 10 = (2k - 1)(\Delta - k + 1)\Big|_{k=3}.$$
- **Primary Sources Synthesized & Audited:**
  - [LARGE_DELTA_OUTLINE_v2.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_v2.md) (§1.2 Theorem 1A, §2, §2.5, §4.2–4.3) and its independent audit [LARGE_DELTA_OUTLINE_v2_CHECK.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_v2_CHECK.md);
  - [LARGE_DELTA_OUTLINE_CRITIQUE.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md) (specifically Finding F2 on deriving Tutte–Berge from Tutte's 1-factor theorem, Finding F5 on $|U| = 4$ / $r_x^{C_0}$ accounting, Finding F6 on committing $|U| = 5$ to the 4-case algebraic hand proof, Finding F7 on the ambient spanning subgraph $H$ on $V$);
  - [D2B_AUDIT.md](file:///workspace/research/STRC6/D2B_AUDIT.md) (§1.8–1.9: exact 4-case $|U| = 5$ classification, $P_3$-in-$K_4$ refinement, KST $K_{3,3}$-free refinement, and $|U| = 4$ refinement lowering $\Delta_0(3)$ from $13$ to $11$);
  - Verified Lean 4 development of Corrected CCKP Lemma 4.3 (PR #188) at [cckp43/src/CCKP43/](file:///workspace/research/STRC6/cckp43/src/CCKP43/) (citing `CCKP43.cckp_lemma43_card_le` / `CCKP43.cckp_lemma43_mathlib` for Step 1) and [cckp43/CORRECTED_PROOF_v2.md](file:///workspace/research/STRC6/cckp43/CORRECTED_PROOF_v2.md).
- **External Prerequisites Cited (Exactly Two):**
  1. **Corrected CCKP Lemma 4.3 (`k = 3`):** Already machine-verified in Lean 4 (`CCKP43/Claim46_Main.lean`, PR #188).
  2. **Tutte's 1-Factor Theorem (`SimpleGraph.tutte`):** Already present in pinned Mathlib (`Combinatorics/SimpleGraph/Tutte.lean`). The Tutte–Berge formula is derived in full from Tutte's 1-factor theorem in Section 3 below.
- **Granularity & Discipline:** Every step, case of $|U| \in \{0, 1, 2, 3, 4, 5\}$, non-$H$ edge accounting ($E(G[U]) \setminus E(H[U])$, $E_G(U, I) \setminus E_H(U, I)$, $E(G[I])$, $E_G(U, V(C_0)) \setminus E_H(U, V(C_0))$), vertex-distinctness check, and numeric inequality is written explicitly in integer-safe form ready for direct translation into Lean 4 (see companion [PLAN.md](file:///workspace/research/STRC6/ld3/PLAN.md)).

---

## 1. Exact Definitions, Theorem Statement, and Sharpness

### 1.1 Graph-Theoretic Definitions (Aligned with Mathlib & `CCKP43`)

Let $G = (V, E)$ be a **finite simple undirected graph** (no loops, no parallel edges; $V$ is a finite set and $E \subseteq \binom{V}{2}$). We write $uv \in E(G)$ or $u \sim_G v$ for adjacency in $G$, $N_G(v) := \{u \in V : uv \in E(G)\}$ for the open neighborhood of $v$, and $\deg_G(v) := |N_G(v)|$.

1. **Maximum degree $\Delta(G)$:**
   $$\Delta(G) := \max\bigl(\{0\} \cup \{\deg_G(v) : v \in V\}\bigr),$$
   which is well-defined even when $V = \emptyset$ and matches Mathlib's `SimpleGraph.maxDegree`.
2. **$C_6$-freeness (subgraph sense, chords allowed):** $G$ is **$C_6$-free** if there is no sequence of $6$ pairwise distinct vertices $(v_0, v_1, v_2, v_3, v_4, v_5)$ in $V$ such that $v_i v_{(i+1) \bmod 6} \in E(G)$ for all $0 \le i \le 5$ (equivalently in Mathlib: `¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6`). Chords between non-consecutive vertices of the cycle are allowed.
3. **Strong adjacency, strong cliques, and strong clique number $\omega'_2(G)$:** Two edges $e_1, e_2 \in E(G)$ are *strongly adjacent*, written $\operatorname{StrongAdj}_G(e_1, e_2)$, if
   $$\exists a \in e_1,\; \exists b \in e_2,\quad (a = b \;\lor\; ab \in E(G)).$$
   By verified `CCKP43.strongAdj_iff_lineGraph_edist_le_two`, this is equivalent to $\operatorname{dist}_{L(G)}(e_1, e_2) \le 2$ in the line graph $L(G)$. A subset $S \subseteq E(G)$ is a **strong clique** of $G$ if $\operatorname{StrongAdj}_G(e_1, e_2)$ holds for all $e_1, e_2 \in S$. The **strong clique number** is $\omega'_2(G) := \max\{|S| : S \subseteq E(G) \text{ is a strong clique}\}$.
4. **Ambient spanning subgraph $H$ of a strong clique $S$ (Finding F7):** Given a strong clique $S \subseteq E(G)$, define the **spanning subgraph** $H := (V, S)$ on the **same vertex set** $V$ by
   $$uv \in E(H) \;\Longleftrightarrow\; \{u, v\} \in S.$$
   Then:
   - $H$ is a finite simple graph on $V$ with $E(H) = S$ and $E(H) \subseteq E(G)$ (so $H \le G$ holds definitionally);
   - $\deg_H(v) \le \deg_G(v) \le \Delta(G)$ for every $v \in V$;
   - vertices in $V \setminus \bigcup_{e \in S} e$ are simply isolated vertices of $H$ (connected components of size $1$, hence $\lfloor 1/2 \rfloor = 0$);
   - $H$ is **not** assumed to be a vertex-induced subgraph of $G$. Relative to any vertex subset $U \subseteq V$ and its complement $I := V \setminus U$, non-$H$ edges of $G$ fall into three exhaustive classes (note that edges leaving $\bigcup S$ are absorbed cleanly into $E_G(U, I) \setminus E_H(U, I)$ and $E(G[I])$):
     1. $E_{\mathrm{ex}}^U := E(G[U]) \setminus E(H[U])$ (extra $G$-edges inside $U$),
     2. $E_{\mathrm{ex}}^{UI} := E_G(U, I) \setminus E_H(U, I)$ (extra $G$-edges between $U$ and $I$),
     3. $E_{\mathrm{ex}}^I := E(G[I])$ ($G$-edges inside $I$, which may exist even when $I$ is independent in $H$).
5. **Matchings and matching number $\mu(H)$:** An *(ordinary) matching* of a finite simple graph $H = (V, E(H))$ is a subset $M \subseteq E(H)$ of pairwise vertex-disjoint edges:
   $$\forall e_1, e_2 \in M,\; \forall v \in V,\quad (v \in e_1 \land v \in e_2) \implies e_1 = e_2.$$
   (Equivalently, `CCKP43.IsMatchingSet H M`, and bijectively equivalent to Mathlib's `SimpleGraph.Subgraph.IsMatching`.) The **matching number** of $H$ is
   $$\mu(H) := \max\bigl\{|M| : M \subseteq E(H) \text{ is a matching of } H\bigr\}.$$
   A **1-factor** (or *perfect matching*) of $H$ is a matching $M$ of $H$ covering every vertex of $V$ (equivalently, $2|M| = |V|$).
6. **Connected components and odd components:** For a finite simple graph $F$ and a vertex subset $U \subseteq V(F)$, let $F - U$ denote the induced subgraph $F[V(F) \setminus U]$. Let $\mathrm{comp}(F - U)$ denote the set of connected components of $F - U$, and let
   $$o(F - U) := \bigl|\{C \in \mathrm{comp}(F - U) : |V(C)| \text{ is odd}\}\bigr|$$
   denote the number of odd-order connected components of $F - U$. For each component $C \in \mathrm{comp}(F - U)$, write
   $$t_C := \lfloor |V(C)| / 2 \rfloor \in \mathbb{Z}_{\ge 0}.$$
7. **Complement graph inside $U$:** For $U \subseteq V$, let $G[U]$ be the induced subgraph of $G$ on $U$, and let $\overline{G[U]}$ be the simple complement graph on $U$: for distinct $u, v \in U$, $uv \in E(\overline{G[U]}) \iff uv \notin E(G)$.

### 1.2 Exact Statement of Target Theorem 1A

> **Theorem 1A ($C_6$-Free Strong Clique Bound for $\Delta \ge 11$).**  
> Let $\Delta \ge 11$ be an integer, let $G = (V, E)$ be a finite simple $C_6$-free graph with maximum degree $\Delta(G) \le \Delta$, and let $S \subseteq E(G)$ be any strong clique of $G$. Then
> $$|S| \le 5\Delta - 10.$$
> In particular, for every finite simple $C_6$-free graph $G$ with $\Delta(G) \ge 11$, $\omega'_2(G) \le 5\Delta(G) - 10$.

**Hypotheses NOT assumed:** Connectivity of $G$ or $H$, exact equality $\Delta(G) = \Delta$, maximality of $S$, vertex-inducedness of $H$ in $G$, or $V \neq \emptyset$. (If $V = \emptyset$, then $S = \emptyset$ and $|S| = 0 \le 5\Delta - 10$ holds trivially since $\Delta \ge 11 \implies 5\Delta - 10 \ge 45$.)

### 1.3 Sharpness Witness: Hairy $K_5$ ($H_{3, \Delta}$)

For every integer $\Delta \ge 5$ (in particular every $\Delta \ge 11$), define the **hairy $K_5$** graph $H_{3, \Delta}$ on $5(\Delta - 3)$ vertices:
- **Vertices:** $V(H_{3, \Delta}) := A \sqcup B$, where $A = \{a_0, a_1, a_2, a_3, a_4\}$ is a $5$-vertex core clique and $B = \bigsqcup_{i=0}^4 L_i$ attaches $p := \Delta - 4 \ge 1$ pendant leaves $L_i = \{b_{i, 1}, \dots, b_{i, p}\}$ to each core vertex $a_i$.
- **Edges:** $E(H_{3, \Delta}) := \{a_i a_j : 0 \le i < j \le 4\} \cup \{a_i b_{i, r} : 0 \le i \le 4,\; 1 \le r \le p\}$.

**Verification of tightness:**
1. *Exact maximum degree:* $\deg(a_i) = 4 + (\Delta - 4) = \Delta$ for all $i \in \{0, \dots, 4\}$ and $\deg(b_{i, r}) = 1 \le \Delta$ for all leaves, so $\Delta(H_{3, \Delta}) = \Delta$.
2. *$C_6$-freeness:* Every vertex on any simple cycle $C$ has at least two distinct neighbors on $C$ (verified `CCKP43.isCycle_exists_two_adj`), hence degree $\ge 2$. Since every $b_{i, r} \in B$ has degree $1$, $V(C) \subseteq A$, giving $|V(C)| \le |A| = 5 < 6$. Thus $H_{3, \Delta}$ is $C_6$-free.
3. *Strong clique:* Every edge of $H_{3, \Delta}$ contains at least one core vertex $a_i \in A$. Any two edges with core endpoints $a_i, a_j$ either share $a_i = a_j$ ($\operatorname{dist}_L \le 1$) or are bridged by $a_i a_j \in E(H_{3, \Delta})$ ($\operatorname{dist}_L \le 2$). Hence $S := E(H_{3, \Delta})$ is a strong clique.
4. *Exact edge count:* $|S| = \binom{5}{2} + 5(\Delta - 4) = 10 + 5\Delta - 20 = 5\Delta - 10$.

---

## 2. Step 1: Matching Number Bound $\mu(H) \le 5$ (via Verified CCKP Lemma 4.3)

**Lemma 2.1 (Matching Number Bound).** *Under the hypotheses of Theorem 1A, every matching $M$ of $H = (V, S)$ satisfies $|M| \le 5$; consequently,*
$$\mu(H) \le 5.$$

*Proof.* Let $M \subseteq E(H) = S$ be any matching of $H$. Because $E(H) = S \subseteq E(G)$ and the disjointness condition for matchings depends only on the edge set $M$, $M$ is also a matching of $G$ (`IsMatchingSet G M`) with $M \subseteq S$, while $S$ is a strong clique of $G$ (`IsStrongCliqueSet G S`) and $G$ is $C_6$-free ($2k = 6$ for $k = 3 \ge 3$). Applying the verified Corrected CCKP Lemma 4.3 (`CCKP43.cckp_lemma43_card_le` at $k = 3$) immediately yields $|M| \le 2(3) - 1 = 5$. Taking the maximum over all matchings $M$ of $H$ (note $\emptyset$ is always a matching, so the finite set of matchings is nonempty) yields $\mu(H) \le 5$. $\square$

---

## 3. Step 2: Tutte–Berge Formula Derived from Tutte's 1-Factor Theorem (Finding F2)

In this section we give a complete, self-contained derivation of the Tutte–Berge formula for any finite simple graph $H = (V, E(H))$ from Tutte's 1-factor theorem (`SimpleGraph.tutte` in Mathlib).

**Axiom / Imported Theorem 3.0 (Tutte's 1-Factor Theorem — Mathlib `SimpleGraph.tutte`).**  
*A finite simple graph $F = (W, E(F))$ has a 1-factor (perfect matching) if and only if for every subset $S' \subseteq W$,*
$$o(F - S') \le |S'|.$$

### 3.1 Basic Component-Counting Identities and the Easy Direction

**Proposition 3.1 (Component Partition Identity).** *For any finite simple graph $F = (W, E(F))$ and any $U \subseteq W$, recalling $t_C := \lfloor |V(C)| / 2 \rfloor$ for $C \in \mathrm{comp}(F - U)$,*
$$|W| - |U| = 2\sum_{C \in \mathrm{comp}(F - U)} t_C + o(F - U).$$
*In particular, $|W| - |U| \equiv o(F - U) \pmod 2$, and if $|W|$ is even then $o(F - U) \equiv |U| \pmod 2$.*

*Proof.* The connected components $C \in \mathrm{comp}(F - U)$ partition $W \setminus U$, so $|W| - |U| = |W \setminus U| = \sum_{C} |V(C)|$. Every integer $n \ge 0$ satisfies $n = 2\lfloor n / 2 \rfloor + \mathbf{1}_{n \text{ odd}}$. Summing over all $C \in \mathrm{comp}(F - U)$ gives $|W| - |U| = 2\sum_C t_C + o(F - U)$. Reducing modulo $2$ gives $|W| - |U| \equiv o(F - U) \pmod 2$; when $2 \mid |W|$, $|U| + o(F - U) \equiv 0 \pmod 2$, i.e., $o(F - U) \equiv |U| \pmod 2$. $\square$

**Lemma 3.2 (Tutte–Berge Easy Upper Bound).** *For any finite simple graph $H = (V, E(H))$, any matching $M$ of $H$, and any vertex subset $U \subseteq V$,*
$$|M| \le |U| + \sum_{C \in \mathrm{comp}(H - U)} t_C,$$
*equivalently,*
$$o(H - U) - |U| \le |V| - 2|M| \qquad \text{(written in } \mathbb{N}\text{: } 2|M| + o(H - U) \le |V| + |U|\text{)}.$$
*Consequently, $2\mu(H) + o(H - U) \le |V| + |U|$ and $\mu(H) \le |U| + \sum_{C \in \mathrm{comp}(H - U)} t_C$ for every $U \subseteq V$.*

*Proof.* Partition the edges of $M$ into:
- $M_U := \{e \in M : e \cap U \neq \emptyset\}$ (edges of $M$ incident to at least one vertex of $U$), and
- $M_C := \{e \in M : e \subseteq V(C)\}$ for each $C \in \mathrm{comp}(H - U)$ (edges of $M$ with both endpoints in $V \setminus U$; since no edge of $H - U$ crosses between distinct connected components, every edge $e \in M \setminus M_U$ lies inside a unique component $C$).

Hence $|M| = |M_U| + \sum_{C \in \mathrm{comp}(H - U)} |M_C|$.
1. Every edge $e \in M_U$ picks an endpoint in $e \cap U$. Because $M$ is a matching, distinct edges in $M_U$ are vertex-disjoint and therefore pick distinct vertices of $U$. Thus $|M_U| \le |U|$.
2. For each component $C \in \mathrm{comp}(H - U)$, $M_C$ is a matching inside $V(C)$, so the $2|M_C|$ endpoints of edges in $M_C$ are pairwise distinct elements of $V(C)$. Hence $2|M_C| \le |V(C)|$, which implies $|M_C| \le \lfloor |V(C)| / 2 \rfloor = t_C$.

Summing gives $|M| = |M_U| + \sum_C |M_C| \le |U| + \sum_C t_C$. Multiplying by $2$ and substituting $2\sum_C t_C = |V| - |U| - o(H - U)$ from Proposition 3.1 gives
$$2|M| \le 2|U| + (|V| - |U| - o(H - U)) = |V| + |U| - o(H - U),$$
i.e., $2|M| + o(H - U) \le |V| + |U|$. Taking a maximum matching $M$ of $H$ ($|M| = \mu(H)$) yields both inequalities for $\mu(H)$. $\square$

### 3.2 Proof of the Tutte–Berge Formula via the $(q - 2)$-Apex Reduction

**Theorem 3.3 (Tutte–Berge Formula).** *For every finite simple graph $H = (V, E(H))$, there exists a subset $U \subseteq V$ such that*
$$2\mu(H) + o(H - U) = |V| + |U|,$$
*equivalently,*
$$|U| + \sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)| / 2 \rfloor = \mu(H).$$

*Proof.* First note that for any maximum matching $M^*$ of $H$ ($|M^*| = \mu(H)$), the $2\mu(H)$ endpoints of edges in $M^*$ are distinct elements of $V$, so $2\mu(H) \le |V|$. Define the **matching deficiency**
$$q := |V| - 2\mu(H) \in \mathbb{Z}_{\ge 0}.$$
We split into three exhaustive cases on $q$:

- **Case 1 ($q = 0$):** Here $|V| = 2\mu(H)$, so a maximum matching $M^*$ covers all of $V$ (a 1-factor of $H$). Take $U := \emptyset$. Every connected component $C \in \mathrm{comp}(H)$ is a union of edges of $M^*$ (no edge of $M^*$ can leave $C$), so $|V(C)| = 2|M^*_C|$ is even for every $C$, giving $o(H - \emptyset) = 0$. Hence $2\mu(H) + o(H - \emptyset) = |V| + 0 = |V| + |\emptyset|$.

- **Case 2 ($q = 1$):** Here $|V| = 2\mu(H) + 1$ is odd. Take $U := \emptyset$. By Proposition 3.1, $o(H - \emptyset) \equiv |V| \equiv 1 \pmod 2$, so $o(H - \emptyset) \ge 1$. On the other hand, Lemma 3.2 at $U = \emptyset$ gives $2\mu(H) + o(H - \emptyset) \le |V| = 2\mu(H) + 1$, so $o(H - \emptyset) \le 1$. Thus $o(H - \emptyset) = 1$ and $2\mu(H) + o(H - \emptyset) = |V| + |\emptyset|$.

- **Case 3 ($q \ge 2$):** Let $A := \mathrm{Fin}(q - 2)$ be a set of $q - 2 \ge 0$ new vertices disjoint from $V$ (note: when $q = 2$, $A = \emptyset$, and every step below works verbatim with no separate subcase!). Define the **apex join** $H' := H \vee K_{q - 2}$ on vertex set $V' := V \sqcup A$ with adjacency:
  - for $u, v \in V$: $u \sim_{H'} v \iff u \sim_H v$;
  - for $a \in A$ and $w \in V' \setminus \{a\}$: $a \sim_{H'} w$ (every apex is universal in $H'$).

  We verify four properties of $H'$:
  1. *Even order:* $|V'| = |V| + (q - 2) = |V| + (|V| - 2\mu(H) - 2) = 2(|V| - \mu(H) - 1)$ is even.
  2. *$H'$ has NO 1-factor:* Suppose for contradiction that $M'$ is a 1-factor of $H'$. Let $M'_V := \{e \in M' : e \subseteq V\}$ be the edges of $M'$ with both endpoints in $V$, and let $M'_{VA} := \{e \in M' : e \cap V \neq \emptyset \land e \cap A \neq \emptyset\}$ be the edges of $M'$ crossing between $V$ and $A$.
     - Since $M'$ is a matching, every edge of $M'_{VA}$ uses a distinct vertex of $A$, so $|M'_{VA}| \le |A| = q - 2$.
     - Since $M'$ covers all of $V$, every vertex of $V$ is either an endpoint of an edge in $M'_V$ ($2$ vertices of $V$ per edge) or an endpoint of an edge in $M'_{VA}$ ($1$ vertex of $V$ per edge). Thus
       $$|V| = 2|M'_V| + |M'_{VA}| \le 2|M'_V| + (q - 2).$$
     - Rearranging gives $2|M'_V| \ge |V| - q + 2 = 2\mu(H) + 2$, so $|M'_V| \ge \mu(H) + 1$.
     - However, $M'_V$ is a matching of $H$ (since $H'[V] = H$), contradicting the definition of $\mu(H)$.
     Therefore $H'$ has no 1-factor.
  3. *Existence of a Tutte violator $S' \subseteq V'$ with $A \subseteq S'$:* By Tutte's 1-factor theorem (Theorem 3.0), since $H'$ has no 1-factor, there exists $S' \subseteq V'$ such that $o(H' - S') > |S'|$. Because $|V'|$ is even, Proposition 3.1 gives $o(H' - S') \equiv |S'| \pmod 2$. Since $o(H' - S') > |S'|$ and both have the same parity,
     $$o(H' - S') \ge |S'| + 2 \ge 2.$$
     Now suppose for contradiction that there exists $a_0 \in A \setminus S'$. Then $a_0 \in V' \setminus S'$, and by definition of $H'$, $a_0$ is adjacent in $H' - S'$ to every vertex $w \in (V' \setminus S') \setminus \{a_0\}$. Consequently, every vertex of $H' - S'$ lies in the same connected component as $a_0$, so $H' - S'$ has exactly $1$ connected component, whence $o(H' - S') \le 1 < 2$, contradiction! Therefore **$A \subseteq S'$**.
  4. *Extraction of $U \subseteq V$:* Set $U := S' \cap V \subseteq V$. Since $A \subseteq S'$, we have $S' = U \sqcup A$, so $|S'| = |U| + (q - 2)$, and $V' \setminus S' = V \setminus U$, so the induced subgraphs $H' - S'$ and $H - U$ are identical (isomorphic via the canonical inclusion $V \hookrightarrow V \sqcup A$). Hence
     $$o(H - U) = o(H' - S') \ge |S'| + 2 = |U| + (q - 2) + 2 = |U| + q = |U| + |V| - 2\mu(H),$$
     i.e., $2\mu(H) + o(H - U) \ge |V| + |U|$. Combined with Lemma 3.2 ($2\mu(H) + o(H - U) \le |V| + |U|$), we obtain exact equality $2\mu(H) + o(H - U) = |V| + |U|$.

Finally, in all three cases, substituting Proposition 3.1 ($|V| - |U| - o(H - U) = 2\sum_C t_C$) into $2\mu(H) + o(H - U) = |V| + |U|$ yields $2\mu(H) = 2|U| + 2\sum_{C \in \mathrm{comp}(H - U)} t_C$, hence $|U| + \sum_{C \in \mathrm{comp}(H - U)} t_C = \mu(H)$. $\square$

**Corollary 3.4 (Setup for the Case Split $|U| \in \{0, 1, 2, 3, 4, 5\}$).**  
*Under the hypotheses of Theorem 1A, there exists $U \subseteq V$ such that*
$$|U| + \sum_{C \in \mathrm{comp}(H - U)} t_C = \mu(H) \le 5,$$
*where $t_C = \lfloor |V(C)| / 2 \rfloor$. In particular, $|U| \in \{0, 1, 2, 3, 4, 5\}$ and $\sum_{C \in \mathrm{comp}(H - U)} t_C \le 5 - |U|$.*

*Proof.* Combine Lemma 2.1 ($\mu(H) \le 5$) with Theorem 3.3. $\square$

---

## 4. Common Structural Tools: $K_{3,3}$, Weak $P_3$ Closure, and Step 5 on Arbitrary $H$-Independent $I_0$

All numeric inequalities in Sections 4–7 are stated in subtraction-free $\mathbb{N}$-additive form (alongside their standard algebraic form) so that Lean 4 translation avoids truncated-subtraction hazards completely.

### 4.1 $K_{3, 3}$ Contains $C_6$

**Lemma 4.1 ($K_{3, 3} \supseteq C_6$, `K33_contains_C6`).** *Let $G = (V, E)$ be a simple graph, and suppose $X, Y \subseteq V$ are disjoint finite sets with $|X| \ge 3$, $|Y| \ge 3$, and $xy \in E(G)$ for all $x \in X$ and $y \in Y$. Then $G$ contains a simple cycle $C_6$.*

*Proof.* Since $|X| \ge 3$ and $|Y| \ge 3$, pick pairwise distinct $x_1, x_2, x_3 \in X$ and pairwise distinct $y_1, y_2, y_3 \in Y$. Because $X \cap Y = \emptyset$, the six vertices $(x_1, y_1, x_2, y_2, x_3, y_3)$ are pairwise distinct. Every consecutive pair (and the wrap-around pair $y_3 x_1$) connects a vertex of $X$ to a vertex of $Y$ and therefore lies in $E(G)$. By cycle construction (`CCKP43.list_to_isCycle`), $(x_1, y_1, x_2, y_2, x_3, y_3, x_1)$ is a simple cycle of length $6$ in $G$. $\square$

### 4.2 Weak $P_3$ Closure (`P3_weak_C6`)

**Lemma 4.2 (Weak $P_3$ Closure to $C_6$, `P3_weak_C6`).** *Let $G = (V, E)$ be a simple graph, let $U \subseteq V$, and let $I := V \setminus U$. Suppose $a, b, c \in U$ are pairwise distinct vertices, and define $S_x := N_G(x) \cap I$ for $x \in U$. If*
$$|S_a \cap S_b \cap S_c| \ge 1, \qquad |S_c \cap S_b| \ge 2, \qquad |S_c \cap S_a| \ge 3,$$
*then $G$ contains a simple cycle $C_6$.*

*(Remark: no assumption is made on whether $ab \in E(G)$, $ca \in E(G)$, or $cb \in E(G)$; chords are allowed in $C_6$.)*

*Proof.*
1. Since $|S_a \cap S_b \cap S_c| \ge 1$, pick $x_1 \in S_a \cap S_b \cap S_c$. Then $x_1 \in I$, and $a x_1, b x_1 \in E(G)$.
2. Since $|(S_c \cap S_b) \setminus \{x_1\}| \ge |S_c \cap S_b| - 1 \ge 2 - 1 = 1$, pick $x_2 \in (S_c \cap S_b) \setminus \{x_1\}$. Then $x_2 \in I$, $x_2 \neq x_1$, and $b x_2, c x_2 \in E(G)$.
3. Since $|(S_c \cap S_a) \setminus \{x_1, x_2\}| \ge |S_c \cap S_a| - 2 \ge 3 - 2 = 1$, pick $x_3 \in (S_c \cap S_a) \setminus \{x_1, x_2\}$. Then $x_3 \in I$, $x_3 \notin \{x_1, x_2\}$, and $c x_3, a x_3 \in E(G)$.
4. Because $a, b, c \in U$ are pairwise distinct, $x_1, x_2, x_3 \in I = V \setminus U$ are pairwise distinct, and $U \cap I = \emptyset$, the six vertices $(a, x_1, b, x_2, c, x_3)$ are pairwise distinct. Moreover, all six consecutive pairs $a x_1, x_1 b, b x_2, x_2 c, c x_3, x_3 a$ lie in $E(G)$. Hence $(a, x_1, b, x_2, c, x_3, a)$ is a simple cycle of length $6$ in $G$. $\square$

### 4.3 Step 5: Bipartite $C_6$ Forces Large Common Neighborhoods on Arbitrary $H$-Independent $I_0$ (Finding F5)

**Lemma 4.3 (Step 5 on Arbitrary $H$-Independent $I_0$, `step5_bipartite_C6_common_nbrs`).**  
*Let $G = (V, E)$ be a finite simple $C_6$-free graph, let $S \subseteq E(G)$ be a strong clique of $G$, and let $H := (V, S)$ be its ambient spanning subgraph. Let $U, I_0 \subseteq V$ be disjoint vertex sets ($U \cap I_0 = \emptyset$) such that $I_0$ is an independent set in $H$ (no assumption is made on $G[I_0]$). For each $x \in U$, define*
$$N_x^0 := N_H(x) \cap I_0, \qquad S_x^0 := N_G(x) \cap I_0.$$
*Then for any two distinct vertices $u, v \in U$ with $uv \notin E(G)$, setting $A := N_u^0 \setminus S_v^0$ and $B := N_v^0 \setminus S_u^0$:*
1. *$A \cap B = \emptyset$, and $ab \in E(G)$ for all $a \in A$ and $b \in B$;*
2. *$\min(|A|, |B|) \le 1$ (equivalently $|A| \le 1 \lor |B| \le 1$);*
3. *$\min(|N_u^0|, |N_v^0|) \le |S_u^0 \cap S_v^0| + 1$ (equivalently in $\mathbb{Z}$: $|S_u^0 \cap S_v^0| \ge \min(|N_u^0|, |N_v^0|) - 1$).*

*Proof.*
1. **Disjointness and complete bipartite $G$-edges between $A$ and $B$:**
   - First, $N_x^0 \subseteq S_x^0$ for every $x \in U$ because $H \le G$. If $z \in A \cap B$, then $z \in A \implies z \in N_u^0 \subseteq S_u^0$, contradicting $z \in B = N_v^0 \setminus S_u^0$. Thus $A \cap B = \emptyset$. Also $A, B \subseteq I_0$ are disjoint from $\{u, v\} \subseteq U$.
   - Now let $a \in A$ and $b \in B$. Since $a \in N_u^0 \subseteq N_H(u)$ and $b \in N_v^0 \subseteq N_H(v)$, both edges $e_1 := \{u, a\}$ and $e_2 := \{v, b\}$ lie in $E(H) = S$. Since $u \neq v$, $a \neq b$ (as $A \cap B = \emptyset$), and $\{u, v\} \cap \{a, b\} = \emptyset$ (as $U \cap I_0 = \emptyset$), the four vertices $u, v, a, b$ are pairwise distinct, so $e_1 \cap e_2 = \emptyset$. Because $S$ is a strong clique of $G$, $\operatorname{StrongAdj}_G(e_1, e_2)$ yields an edge of $G$ between $\{u, a\}$ and $\{v, b\}$, i.e., at least one of $uv, ub, va, ab$ belongs to $E(G)$.
     - $uv \notin E(G)$ by hypothesis;
     - $ub \notin E(G)$ because $b \in B = N_v^0 \setminus S_u^0$ implies $b \in I_0$ and $b \notin N_G(u)$;
     - $va \notin E(G)$ because $a \in A = N_u^0 \setminus S_v^0$ implies $a \in I_0$ and $a \notin N_G(v)$.
     *(Note the crucial role of subtracting $S_v^0 = N_G(v) \cap I_0$ and $S_u^0 = N_G(u) \cap I_0$, rather than $N_H$, which handles all non-$H$ $G$-edges between $U$ and $I_0$.)*
     Hence **$ab \in E(G)$**.
2. **Proof of $|A| \le 1 \lor |B| \le 1$:** Suppose for contradiction that $|A| \ge 2$ and $|B| \ge 2$. Pick distinct $a_1, a_2 \in A$ and distinct $b_1, b_2 \in B$. Because $u, v \in U$ are distinct, $a_1, a_2 \in A$ are distinct, $b_1, b_2 \in B$ are distinct, $A \cap B = \emptyset$, and $U \cap I_0 = \emptyset$, the six vertices $(u, a_1, b_1, v, b_2, a_2)$ are pairwise distinct. Moreover, $u a_1, u a_2 \in E(H) \subseteq E(G)$, $v b_1, v b_2 \in E(H) \subseteq E(G)$, and $a_1 b_1, b_2 a_2 \in E(G)$ by part (1). Thus $(u, a_1, b_1, v, b_2, a_2, u)$ is a simple cycle of length $6$ in $G$, contradicting $C_6$-freeness of $G$. Therefore $|A| \le 1$ or $|B| \le 1$.
3. **Common-neighborhood lower bound:**
   - If $|A| \le 1$: partitioning $N_u^0 = (N_u^0 \setminus S_v^0) \sqcup (N_u^0 \cap S_v^0) = A \sqcup (N_u^0 \cap S_v^0)$ and noting $N_u^0 \cap S_v^0 \subseteq S_u^0 \cap S_v^0$ gives
     $$|N_u^0| = |A| + |N_u^0 \cap S_v^0| \le 1 + |S_u^0 \cap S_v^0|.$$
   - If $|B| \le 1$: symmetrically, $|N_v^0| = |B| + |N_v^0 \cap S_u^0| \le 1 + |S_u^0 \cap S_v^0|$.
   In either case, $\min(|N_u^0|, |N_v^0|) \le |S_u^0 \cap S_v^0| + 1$. $\square$

### 4.4 Inclusion-Exclusion Triple-Intersection Inequality

**Proposition 4.4 (Triple-Intersection Bound).** *For any three finite sets $S_a, S_b, S_c$,*
$$|S_c \cap S_a| + |S_c \cap S_b| \le |S_c| + |S_a \cap S_b \cap S_c|.$$

*Proof.* Set $X := S_c \cap S_a$ and $Y := S_c \cap S_b$. Then $X \cup Y \subseteq S_c$ (so $|X \cup Y| \le |S_c|$) and $X \cap Y = S_a \cap S_b \cap S_c$. By inclusion-exclusion, $|X| + |Y| = |X \cup Y| + |X \cap Y| \le |S_c| + |S_a \cap S_b \cap S_c|$. $\square$

---

## 5. Cases $|U| \in \{0, 1, 2, 3\}$: Kővári–Sós–Turán $K_{3,3}$-Free Bound & Superadditivity

When $|U| \le 3$, Corollary 3.4 gives $\sum_{C \in \mathrm{comp}(H - U)} t_C \le d := 5 - |U| \in \{2, 3, 4, 5\}$. Every component $C$ of $H - U$ is a subgraph of $H \le G$ and is therefore $C_6$-free (hence $K_{3,3}$-free by Lemma 4.1) with $|V(C)| \le 2t_C + 1$.

### 5.1 Kővári–Sós–Turán Bound via Elementary Tangent Lines

**Lemma 5.1 (KST Double Counting for $C_6$-Free Graphs, `kst_choose3_bound`).**  
*Let $F = (W, E(F))$ be a finite simple $C_6$-free graph on $n = |W|$ vertices. Then*
$$\sum_{v \in W} \binom{\deg_F(v)}{3} \le 2\binom{n}{3}.$$

*Proof.* Let $\mathcal{P}_3(W) := \{T \subseteq W : |T| = 3\}$, so $|\mathcal{P}_3(W)| = \binom{n}{3}$. Consider the incidence set
$$P := \bigl\{(v, T) \in W \times \mathcal{P}_3(W) : T \subseteq N_F(v)\bigr\}.$$
1. *Summing over $v \in W$:* For each $v \in W$, $\{T \in \mathcal{P}_3(W) : T \subseteq N_F(v)\} = \mathcal{P}_3(N_F(v))$ has cardinality $\binom{|N_F(v)|}{3} = \binom{\deg_F(v)}{3}$, so
   $$|P| = \sum_{v \in W} \binom{\deg_F(v)}{3}.$$
2. *Summing over $T \in \mathcal{P}_3(W)$:* For each $T \in \mathcal{P}_3(W)$, set $N_F(T) := \{v \in W : T \subseteq N_F(v)\}$. Because $F$ is loopless, no $v \in T$ satisfies $v \in N_F(v)$, so $N_F(T) \cap T = \emptyset$. Moreover, every $v \in N_F(T)$ is adjacent in $F$ to every $u \in T$. If $|N_F(T)| \ge 3$, then Lemma 4.1 applied to the disjoint sets $T$ ($|T| = 3$) and $N_F(T)$ ($|N_F(T)| \ge 3$) produces a $C_6$ in $F$, contradicting $C_6$-freeness. Hence $|N_F(T)| \le 2$ for every $T \in \mathcal{P}_3(W)$, giving
   $$|P| = \sum_{T \in \mathcal{P}_3(W)} |N_F(T)| \le \sum_{T \in \mathcal{P}_3(W)} 2 = 2\binom{n}{3}. \qquad \square$$

**Proposition 5.2 (Two Linear Lower Bounds on $\binom{x}{3}$).** *For every $x \in \mathbb{N}$ (written without subtraction in $\mathbb{N}$):*
1. *$10x \le \binom{x}{3} + 40$;*
2. *$15x \le \binom{x}{3} + 70$.*

*Proof.*
1. Check $x \in \{0, 1, 2, 3, 4, 5, 6\}$ directly:
   - $x = 0$: $0 \le 0 + 40$; $x = 1$: $10 \le 0 + 40$; $x = 2$: $20 \le 0 + 40$; $x = 3$: $30 \le 1 + 40$; $x = 4$: $40 \le 4 + 40$; $x = 5$: $50 \le 10 + 40$ (equality); $x = 6$: $60 \le 20 + 40$ (equality).
   For $x \ge 6$, by induction using Pascal's identity $\binom{x + 1}{3} = \binom{x}{3} + \binom{x}{2}$ and $\binom{x}{2} \ge \binom{6}{2} = 15 \ge 10$:
   $$10(x + 1) = 10x + 10 \le \binom{x}{3} + 40 + \binom{x}{2} = \binom{x + 1}{3} + 40.$$
2. Check $x \in \{0, 1, 2, 3, 4, 5, 6, 7\}$ directly:
   - $x = 0..4$: $15x \le 60 < 70 \le \binom{x}{3} + 70$; $x = 5$: $75 \le 10 + 70 = 80$; $x = 6$: $90 \le 20 + 70 = 90$ (equality); $x = 7$: $105 \le 35 + 70 = 105$ (equality).
   For $x \ge 7$, by induction using $\binom{x + 1}{3} = \binom{x}{3} + \binom{x}{2}$ and $\binom{x}{2} \ge \binom{7}{2} = 21 \ge 15$:
   $$15(x + 1) = 15x + 15 \le \binom{x}{3} + 70 + \binom{x}{2} = \binom{x + 1}{3} + 70. \qquad \square$$

**Lemma 5.3 (Exact Component Edge Bound $h(t)$ for $n \le 2t + 1$, `c6free_card_edges_le_h`).**  
*Define $h : \{0, 1, 2, 3, 4, 5\} \to \mathbb{N}$ by*
$$h(0) = 0, \qquad h(1) = 3, \qquad h(2) = 10, \qquad h(3) = 17, \qquad h(4) = 26, \qquad h(5) = 36.$$
*Then for every $t \in \{0, 1, 2, 3, 4, 5\}$ and every finite simple $C_6$-free graph $F = (W, E(F))$ on $n = |W| \le 2t + 1$ vertices,*
$$|E(F)| \le h(t).$$

*Proof.* Let $m := |E(F)|$. Recall the handshake identity $\sum_{v \in W} \deg_F(v) = 2m$ and the trivial simple-graph bound $m \le \binom{n}{2}$ (which is monotone in $n$).
- **$t = 0$ ($n \le 1$):** $m \le \binom{1}{2} = 0 = h(0)$.
- **$t = 1$ ($n \le 3$):** $m \le \binom{3}{2} = 3 = h(1)$.
- **$t = 2$ ($n \le 5$):** $m \le \binom{5}{2} = 10 = h(2)$.
- **$t = 3$ ($n \le 7$):** Summing Proposition 5.2(1) over all $v \in W$ and applying Lemma 5.1 (with $\binom{n}{3} \le \binom{7}{3} = 35$):
  $$20m = \sum_{v \in W} 10\deg_F(v) \le \sum_{v \in W} \left(\binom{\deg_F(v)}{3} + 40\right) \le 2\binom{n}{3} + 40n \le 2(35) + 40(7) = 70 + 280 = 350.$$
  Dividing by $20$ in $\mathbb{N}$ gives $m \le \lfloor 350 / 20 \rfloor = 17 = h(3)$.
- **$t = 4$ ($n \le 9$):** Summing Proposition 5.2(1) over all $v \in W$ and applying Lemma 5.1 (with $\binom{n}{3} \le \binom{9}{3} = 84$):
  $$20m \le 2\binom{n}{3} + 40n \le 2(84) + 40(9) = 168 + 360 = 528.$$
  Dividing by $20$ gives $m \le \lfloor 528 / 20 \rfloor = 26 = h(4)$.
- **$t = 5$ ($n \le 11$):** Summing Proposition 5.2(2) over all $v \in W$ and applying Lemma 5.1 (with $\binom{n}{3} \le \binom{11}{3} = 165$):
  $$30m = \sum_{v \in W} 15\deg_F(v) \le \sum_{v \in W} \left(\binom{\deg_F(v)}{3} + 70\right) \le 2\binom{n}{3} + 70n \le 2(165) + 70(11) = 330 + 770 = 1100.$$
  Dividing by $30$ gives $m \le \lfloor 1100 / 30 \rfloor = 36 = h(5)$. $\square$

### 5.2 Superadditivity of $h$ and Refutation of $|U| \in \{0, 1, 2, 3\}$

**Lemma 5.4 (Superadditivity of $h$ and $|E(H - U)| \le h(d)$).**
1. *For all $a, b \in \mathbb{N}$ with $a + b \le 5$, $h(a) + h(b) \le h(a + b)$, and $h$ is nondecreasing on $\{0, \dots, 5\}$.*
2. *Consequently, for any $U \subseteq V$ with $\sum_{C \in \mathrm{comp}(H - U)} t_C \le d \le 5$,*
   $$|E(H - U)| \le h(d).$$

*Proof.*
1. Monotonicity $0 \le 3 \le 10 \le 17 \le 26 \le 36$ is immediate. For superadditivity on $a + b \le 5$: if $a = 0$ or $b = 0$ equality holds since $h(0) = 0$; by symmetry ($a \le b$), the remaining $6$ pairs are:
   - $(1, 1)$: $3 + 3 = 6 \le 10 = h(2)$;
   - $(1, 2)$: $3 + 10 = 13 \le 17 = h(3)$;
   - $(1, 3)$: $3 + 17 = 20 \le 26 = h(4)$;
   - $(2, 2)$: $10 + 10 = 20 \le 26 = h(4)$;
   - $(1, 4)$: $3 + 26 = 29 \le 36 = h(5)$;
   - $(2, 3)$: $10 + 17 = 27 \le 36 = h(5)$.
2. Every edge of $H - U$ lies in a unique connected component $C \in \mathrm{comp}(H - U)$, so $|E(H - U)| = \sum_{C \in \mathrm{comp}(H - U)} |E(C)|$. Each component $C$ is a subgraph of $H \le G$ (hence $C_6$-free) with $|V(C)| \le 2t_C + 1$ and $t_C \le d \le 5$, so Lemma 5.3 gives $|E(C)| \le h(t_C)$. By induction on the finite set $\mathrm{comp}(H - U)$ using (1) (at each insertion of $C$ into a subcollection $K$ with $t_C + \sum_{C' \in K} t_{C'} \le d \le 5$, $h(t_C) + \sum_{C' \in K} h(t_{C'}) \le h(t_C) + h(\sum_{C' \in K} t_{C'}) \le h(t_C + \sum_{C' \in K} t_{C'})$), we obtain
   $$|E(H - U)| \le \sum_{C \in \mathrm{comp}(H - U)} h(t_C) \le h\!\left(\sum_{C \in \mathrm{comp}(H - U)} t_C\right) \le h(d). \qquad \square$$

**Theorem 5.5 (Resolution of $|U| \in \{0, 1, 2, 3\}$ for $\Delta \ge 10$, hence $\Delta \ge 11$).**  
*Under the hypotheses of Theorem 1A (in fact for any $\Delta \ge 10$), if $|U| \le 3$ in Corollary 3.4, then $|E(H)| \le 5\Delta - 10$.*

*Proof.* Every edge $e \in E(H)$ either has both endpoints in $V \setminus U$ (lying in $E(H - U)$) or is incident to at least one vertex $x \in U$. Since $\deg_H(x) \le \deg_G(x) \le \Delta$ for every $x \in U$,
$$|E(H)| \le \sum_{x \in U} \deg_H(x) + |E(H - U)| \le |U|\Delta + h(5 - |U|)$$
by Lemma 5.4. Checking each case $|U| \in \{0, 1, 2, 3\}$ with $\Delta \ge 11$ (even $\Delta \ge 10$):
- **$|U| = 0$ ($d = 5$):** $|E(H)| \le 0 \cdot \Delta + h(5) = 36 \le 5\Delta - 10 \iff 46 \le 5\Delta$ (holds for all $\Delta \ge 10$; at $\Delta \ge 11$, $36 \le 45$).
- **$|U| = 1$ ($d = 4$):** $|E(H)| \le \Delta + h(4) = \Delta + 26 \le 5\Delta - 10 \iff 36 \le 4\Delta$ (holds for all $\Delta \ge 9$; at $\Delta \ge 11$, $\Delta + 26 \le 5\Delta - 18$).
- **$|U| = 2$ ($d = 3$):** $|E(H)| \le 2\Delta + h(3) = 2\Delta + 17 \le 5\Delta - 10 \iff 27 \le 3\Delta$ (holds for all $\Delta \ge 9$; at $\Delta \ge 11$, $2\Delta + 17 \le 5\Delta - 16$).
- **$|U| = 3$ ($d = 2$):** $|E(H)| \le 3\Delta + h(2) = 3\Delta + 10 \le 5\Delta - 10 \iff 20 \le 2\Delta$ (holds for all $\Delta \ge 10$; at $\Delta \ge 11$, $3\Delta + 10 \le 5\Delta - 12$).

In every case $|E(H)| \le 5\Delta - 10$. $\square$

---

## 6. Case $|U| = 4$: Exact $r_x^{C_0}$ Accounting and $K_{3,3}$ Refutation

Now assume $|U| = 4$ in Corollary 3.4, and assume for contradiction that $|E(H)| \ge 5\Delta - 9$ (equivalently $|E(H)| + 9 \ge 5\Delta$) with $\Delta \ge 11$.

Since $|U| = 4$, Corollary 3.4 gives $\sum_{C \in \mathrm{comp}(H - U)} t_C \le 5 - 4 = 1$, where $t_C = \lfloor |V(C)| / 2 \rfloor \in \mathbb{N}$. There are two exhaustive subcases:

### 6.1 Subcase 4.0: $\sum_{C \in \mathrm{comp}(H - U)} t_C = 0$ ($H - U$ Is Edgeless)

Every component $C \in \mathrm{comp}(H - U)$ has $t_C = 0$, hence $|V(C)| = 1$ and $|E(C)| = 0$. Therefore $|E(H - U)| = 0$, so
$$|E(H)| \le \sum_{x \in U} \deg_H(x) + 0 \le 4\Delta \le 5\Delta - 10$$
(since $\Delta \ge 11 \ge 10$), contradicting $|E(H)| \ge 5\Delta - 9$.

### 6.2 Subcase 4.1: $\sum_{C \in \mathrm{comp}(H - U)} t_C = 1$ (Unique Nontrivial Component $C_0$)

Here there is a **unique** connected component $C_0 \in \mathrm{comp}(H - U)$ with $t_{C_0} = 1$, so $|V(C_0)| \in \{2, 3\}$ and $|E(C_0)| \le \binom{3}{2} = 3$. Every other component $C \in \mathrm{comp}(H - U) \setminus \{C_0\}$ has $t_C = 0$, hence $|V(C)| = 1$ and $|E(C)| = 0$. Define
$$I_0 := V \setminus (U \cup V(C_0)).$$
Then $V = U \sqcup V(C_0) \sqcup I_0$ is a pairwise disjoint partition of $V$, $I_0$ is an independent set in $H$ (no $H$-edge has both endpoints in $I_0$), no $H$-edge crosses between $V(C_0)$ and $I_0$ (as $C_0$ is a connected component of $H - U$), and $E(H - U) = E(C_0)$.

**Lemma 6.1 (Exact $|U| = 4$ Accounting Including $r_x^{C_0}$, `k3_u4_accounting`).**  
*For each $x \in U$, define the nonnegative integers:*
- *$d_x := |N_G(x) \cap U| = \deg_{G[U]}(x)$ and $d_x^H := |N_H(x) \cap U| = \deg_{H[U]}(x)$;*
- *$c_x := |N_G(x) \cap V(C_0)| \le |V(C_0)| \le 3$, $c_x^H := |N_H(x) \cap V(C_0)|$, and $r_x^{C_0} := |(N_G(x) \setminus N_H(x)) \cap V(C_0)|$;*
- *$N_x^0 := N_H(x) \cap I_0$, $S_x^0 := N_G(x) \cap I_0$, and $r_x^{I_0} := |(N_G(x) \setminus N_H(x)) \cap I_0|$;*
- *$d_x^{\mathrm{slack}} := \Delta - \deg_G(x) \ge 0$, $e_x := d_x^{\mathrm{slack}} + r_x^{C_0} + r_x^{I_0}$, and $e := \sum_{x \in U} e_x$;*
- *$m_{\mathrm{ex}} := |E(G[U]) \setminus E(H[U])| \ge 0$.*

*Then:*
1. *For every $x \in U$: $|S_x^0| + d_x + c_x \le \Delta$ and $|N_x^0| + d_x + c_x + e_x = \Delta + r_x^{C_0} \ge \Delta$;*
2. *$|E(H)| + |E(G[U])| + m_{\mathrm{ex}} + e = 4\Delta + |E(C_0)|$;*
3. *Under $|E(H)| + 9 \ge 5\Delta$ and $\Delta \ge 11$: $|E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) \le 12 - \Delta \le 1$, hence $|E(G[U])| + e \le 1$.*

*Proof.*
1. Because $V = U \sqcup V(C_0) \sqcup I_0$ partitions $V$, for every $x \in U$ the neighborhood $N_G(x)$ partitions into $(N_G(x) \cap U) \sqcup (N_G(x) \cap V(C_0)) \sqcup (N_G(x) \cap I_0)$, so
   $$d_x + c_x + |S_x^0| + d_x^{\mathrm{slack}} = \deg_G(x) + (\Delta - \deg_G(x)) = \Delta.$$
   Since $d_x^{\mathrm{slack}} \ge 0$, $|S_x^0| + d_x + c_x \le \Delta$. Furthermore, since $H \le G$, $N_H(x) \cap V(C_0) \subseteq N_G(x) \cap V(C_0)$ gives $c_x^H + r_x^{C_0} = c_x$, and $N_x^0 \subseteq S_x^0$ gives $|N_x^0| + r_x^{I_0} = |S_x^0|$. Adding $r_x^{C_0}$ to $d_x + c_x + |S_x^0| + d_x^{\mathrm{slack}} = \Delta$ gives
   $$|N_x^0| + d_x + c_x + e_x = (|N_x^0| + r_x^{I_0}) + d_x + c_x + d_x^{\mathrm{slack}} + r_x^{C_0} = |S_x^0| + d_x + c_x + d_x^{\mathrm{slack}} + r_x^{C_0} = \Delta + r_x^{C_0} \ge \Delta.$$
2. Similarly, $N_H(x) = (N_H(x) \cap U) \sqcup (N_H(x) \cap V(C_0)) \sqcup N_x^0$ gives $\deg_H(x) = d_x^H + c_x^H + |N_x^0|$. Writing $d_x^{\mathrm{ex}} := |(N_G(x) \setminus N_H(x)) \cap U|$, we have $d_x^H + d_x^{\mathrm{ex}} = d_x$, so
   $$\deg_H(x) + d_x^{\mathrm{ex}} + e_x = (d_x^H + d_x^{\mathrm{ex}}) + (c_x^H + r_x^{C_0}) + (|N_x^0| + r_x^{I_0}) + d_x^{\mathrm{slack}} = d_x + c_x + |S_x^0| + d_x^{\mathrm{slack}} = \Delta.$$
   Summing over all $x \in U$ ($|U| = 4$) and applying the handshake identity $\sum_{x \in U} d_x^{\mathrm{ex}} = 2 m_{\mathrm{ex}}$ to the difference graph $G[U] \setminus H[U]$ gives
   $$\sum_{x \in U} \deg_H(x) + 2 m_{\mathrm{ex}} + e = 4\Delta.$$
   On the other hand, every edge of $H$ belongs to exactly one of three pairwise disjoint sets: $E(H[U])$ (counted twice in $\sum_{x \in U} \deg_H(x)$), $E_H(U, V \setminus U)$ (counted once in $\sum_{x \in U} \deg_H(x)$), or $E(H - U) = E(C_0)$ (counted zero times in $\sum_{x \in U} \deg_H(x)$). Therefore
   $$|E(H)| + |E(H[U])| = \sum_{x \in U} \deg_H(x) + |E(C_0)|.$$
   Adding $|E(H[U])| + m_{\mathrm{ex}} = |E(G[U])|$ and eliminating $\sum_{x \in U} \deg_H(x)$ and $|E(H[U])|$ yields
   $$|E(H)| + |E(G[U])| + m_{\mathrm{ex}} + e = 4\Delta + |E(C_0)|.$$
3. Since $|E(C_0)| \le 3$ and $|E(H)| + 9 \ge 5\Delta$:
   $$5\Delta + |E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) \le |E(H)| + 9 + |E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) = 4\Delta + 12,$$
   so $\Delta + |E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) \le 12$. For $\Delta \ge 11$, this forces $|E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) \le 1$, hence $|E(G[U])| + e \le 1$. $\square$

**Lemma 6.2 (Triple-Intersection Bound on $I_0$).**  
*Set $g(x) := d_x + c_x + e_x$ for $x \in U$. For any three pairwise distinct vertices $u_1, u_2, u_3 \in U$ such that $u_3 u_1 \notin E(G)$ and $u_3 u_2 \notin E(G)$,*
$$\Delta + d_{u_3} + c_{u_3} \le |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| + \max(g(u_3), g(u_1)) + \max(g(u_3), g(u_2)) + 2.$$

*Proof.* By Lemma 6.1(1), for every $x \in U$, $|N_x^0| + g(x) \ge \Delta$. Hence for $i \in \{1, 2\}$, both $|N_{u_3}^0| + \max(g(u_3), g(u_i)) \ge \Delta$ and $|N_{u_i}^0| + \max(g(u_3), g(u_i)) \ge \Delta$, so $\min(|N_{u_3}^0|, |N_{u_i}^0|) + \max(g(u_3), g(u_i)) \ge \Delta$. Applying Lemma 4.3(3) to the non-edge $u_3 u_i \notin E(G)$ on the $H$-independent set $I_0$ gives
$$\Delta \le |S_{u_3}^0 \cap S_{u_i}^0| + \max(g(u_3), g(u_i)) + 1 \qquad (i = 1, 2).$$
Adding these two inequalities, applying Proposition 4.4 ($|S_{u_3}^0 \cap S_{u_1}^0| + |S_{u_3}^0 \cap S_{u_2}^0| \le |S_{u_3}^0| + |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0|$), adding $d_{u_3} + c_{u_3}$ to both sides, and using $|S_{u_3}^0| + d_{u_3} + c_{u_3} \le \Delta$ from Lemma 6.1(1) yields
$$2\Delta + d_{u_3} + c_{u_3} \le \Delta + |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| + \max(g(u_3), g(u_1)) + \max(g(u_3), g(u_2)) + 2.$$
Canceling $\Delta$ from both sides proves the claim. $\square$

**Theorem 6.3 (Refutation of $|U| = 4$ for $\Delta \ge 11$).**  
*Under the hypotheses of Theorem 1A, $|U| = 4$ implies $|E(H)| \le 5\Delta - 10$.*

*Proof.* Assume for contradiction that $|E(H)| + 9 \ge 5\Delta$. By Section 6.1, we must be in Subcase 4.1, and Lemma 6.1(3) forces $|E(G[U])| + e \le 1$. Thus either $|E(G[U])| = 0$ and $e \le 1$, or $|E(G[U])| = 1$ and $e = 0$:

- **Subcase 4.1A ($|E(G[U])| = 0$ and $e \le 1$):** Here $d_x = 0$ for all $x \in U$ (every pair of distinct vertices in $U$ is a non-edge of $G$), and at most one vertex of $U$ can have $e_x \ge 1$ (since $\sum_{x \in U} e_x = e \le 1$). Because $|U| = 4$, there exist three pairwise distinct vertices $u_1, u_2, u_3 \in U$ with $e_{u_1} = e_{u_2} = e_{u_3} = 0$. Reordering $\{u_1, u_2, u_3\}$ so that $c_{u_1} \le c_{u_2} \le c_{u_3} \le 3$, we have $g(u_i) = c_{u_i}$ and $\max(g(u_3), g(u_1)) = \max(g(u_3), g(u_2)) = c_{u_3}$. Lemma 6.2 gives
  $$\Delta + c_{u_3} \le |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| + 2c_{u_3} + 2 \implies \Delta \le |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| + c_{u_3} + 2 \le |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| + 5.$$
  Since $\Delta \ge 11$ (in fact $\Delta \ge 8$ suffices), $|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge 6 \ge 3$. Because $\{u_1, u_2, u_3\} \subseteq U$ and $S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0 \subseteq I_0$ are disjoint with complete bipartite $G$-edges between them, Lemma 4.1 yields a $C_6$ in $G$, contradiction!

- **Subcase 4.1B ($|E(G[U])| = 1$ and $e = 0$):** Here $e_x = 0$ for all $x \in U$, and $G[U]$ has a unique edge $v w$ ($v, w \in U$ distinct). Let $u_1, u_2$ be the other two vertices of $U$ (so $U = \{u_1, u_2, v, w\}$), and set $u_3 := v$. Then $u_1, u_2, u_3$ are pairwise distinct with $u_3 u_1 \notin E(G)$, $u_3 u_2 \notin E(G)$, $d_{u_1} = d_{u_2} = 0$, $d_{u_3} = 1$, $g(u_1) = c_{u_1} \le 3$, $g(u_2) = c_{u_2} \le 3$, and $g(u_3) = 1 + c_{u_3}$ with $c_{u_3} \le 3$. Observe that for all integers $c_{u_1}, c_{u_2}, c_{u_3} \in \{0, 1, 2, 3\}$,
  $$\max(1 + c_{u_3}, c_{u_1}) + \max(1 + c_{u_3}, c_{u_2}) \le c_{u_3} + 6$$
  (checking all four max branches: $(1 + c_{u_3}) + (1 + c_{u_3}) = 2 + 2c_{u_3} \le c_{u_3} + 5$; $c_{u_1} + (1 + c_{u_3}) \le c_{u_3} + 4$; $(1 + c_{u_3}) + c_{u_2} \le c_{u_3} + 4$; and $c_{u_1} + c_{u_2} \le 6 \le c_{u_3} + 6$). Substituting into Lemma 6.2 yields
  $$\Delta + 1 + c_{u_3} \le |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| + c_{u_3} + 8 \implies \Delta \le |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| + 7.$$
  Since $\Delta \ge 11$ (in fact $\Delta \ge 10$ suffices), $|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge 4 \ge 3$. By Lemma 4.1 on $\{u_1, u_2, u_3\} \subseteq U$ and $S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0 \subseteq I_0$, $G$ contains a $C_6$, contradiction! $\square$

---

## 7. Case $|U| = 5$: Exact Step 4 Accounting and Uniform Algebraic Refutation (Zero 34-Graph Enumeration, Zero Ore)

Now assume $|U| = 5$ in Corollary 3.4, and assume for contradiction that $|E(H)| \ge 5\Delta - 9$ (equivalently $|E(H)| + 9 \ge 5\Delta$) with $\Delta \ge 11$.

Since $|U| = 5$, Corollary 3.4 gives $\sum_{C \in \mathrm{comp}(H - U)} t_C \le 5 - 5 = 0$, so $t_C = 0$ ($|V(C)| = 1, |E(C)| = 0$) for every component $C$ of $H - U$. Hence $I := V \setminus U$ is an **independent set in $H$** (equivalently, $U$ is a vertex cover of $H$), and $E(H - U) = \emptyset$.

### 7.1 Step 4: Exact Slack Accounting at $|U| = 5$

**Lemma 7.1 (Exact Vertex-Cover Accounting at $|U| = 5$, `step4_u5_accounting`).**  
*Let $U \subseteq V$ be any $5$-vertex cover of $H = (V, S)$ (i.e., $|U| = 5$ and $I := V \setminus U$ is independent in $H$). For each $x \in U$, define:*
- *$d_x := |N_G(x) \cap U| = \deg_{G[U]}(x) \in \{0, 1, 2, 3, 4\}$ and $\bar{d}_x := 4 - d_x = \deg_{\overline{G[U]}}(x)$;*
- *$N_x := N_H(x) \cap I$, $S_x := N_G(x) \cap I$, $r_x^I := |(N_G(x) \setminus N_H(x)) \cap I|$;*
- *$d_x^{\mathrm{slack}} := \Delta - \deg_G(x) \ge 0$, $e_x := d_x^{\mathrm{slack}} + r_x^I$, $e := \sum_{x \in U} e_x$, and $f(x) := d_x + e_x$;*
- *$m_G := 10 - |E(G[U])| = |E(\overline{G[U]})|$ and $m_{\mathrm{ex}} := |E(G[U]) \setminus E(H[U])|$.*

*Then:*
1. *For every $x \in U$: $|S_x| + d_x \le \Delta$ and $|N_x| + f(x) = |N_x| + d_x + e_x = \Delta$;*
2. *$|E(H)| + 10 + m_{\mathrm{ex}} + e = 5\Delta + m_G$;*
3. *Under $|E(H)| + 9 \ge 5\Delta$: $m_{\mathrm{ex}} + e + 1 \le m_G$, hence $m_G \ge 1$ and $e + 1 \le m_G$.*

*Proof.*
1. Partitioning $N_G(x) = (N_G(x) \cap U) \sqcup (N_G(x) \cap I)$ gives $d_x + |S_x| + d_x^{\mathrm{slack}} = \deg_G(x) + (\Delta - \deg_G(x)) = \Delta$, so $|S_x| + d_x \le \Delta$. Since $H \le G$, $|N_x| + r_x^I = |S_x|$, whence
   $$|N_x| + d_x + e_x = (|N_x| + r_x^I) + d_x + d_x^{\mathrm{slack}} = |S_x| + d_x + d_x^{\mathrm{slack}} = \Delta.$$
2. Partitioning $N_H(x) = (N_H(x) \cap U) \sqcup N_x$ and writing $d_x^H := |N_H(x) \cap U|$, $d_x^{\mathrm{ex}} := |(N_G(x) \setminus N_H(x)) \cap U|$ (so $d_x^H + d_x^{\mathrm{ex}} = d_x$) gives
   $$\deg_H(x) + d_x^{\mathrm{ex}} + e_x = (d_x^H + d_x^{\mathrm{ex}}) + |N_x| + e_x = d_x + |N_x| + e_x = \Delta.$$
   Summing over all $x \in U$ ($|U| = 5$) and applying the handshake identity $\sum_{x \in U} d_x^{\mathrm{ex}} = 2m_{\mathrm{ex}}$ gives $\sum_{x \in U} \deg_H(x) + 2m_{\mathrm{ex}} + e = 5\Delta$. Since $I$ is independent in $H$, every edge of $H$ lies either in $E(H[U])$ (counted twice in $\sum_{x \in U} \deg_H(x)$) or in $E_H(U, I)$ (counted once), so $|E(H)| + |E(H[U])| = \sum_{x \in U} \deg_H(x)$. Combining with $|E(H[U])| + m_{\mathrm{ex}} = |E(G[U])|$ and $|E(G[U])| + m_G = \binom{5}{2} = 10$ gives
   $$|E(H)| + 10 + m_{\mathrm{ex}} + e = |E(H)| + (|E(H[U])| + m_{\mathrm{ex}} + m_G) + m_{\mathrm{ex}} + e = \sum_{x \in U} \deg_H(x) + 2m_{\mathrm{ex}} + e + m_G = 5\Delta + m_G.$$
3. From $|E(H)| + 9 \ge 5\Delta$ and (2), $5\Delta + 1 + m_{\mathrm{ex}} + e \le |E(H)| + 10 + m_{\mathrm{ex}} + e = 5\Delta + m_G$, so $m_{\mathrm{ex}} + e + 1 \le m_G$, implying $m_G \ge 1$ and $e + 1 \le m_G$. $\square$

### 7.2 Case 7A: $\Delta(\overline{G[U]}) = 1$ (Explicit 4-Edge Hamiltonian Path, Zero Ore)

**Lemma 7.2 (Refutation of $|U| = 5$ when $\Delta(\overline{G[U]}) \le 1$, valid for all $\Delta \ge 6$).**  
*Under the setup of Lemma 7.1 with $e + 1 \le m_G$, $m_G \ge 1$, and $\Delta \ge 6$ (in particular $\Delta \ge 11$), if $\bar{d}_x \le 1$ for every $x \in U$, then $G$ contains a $C_6$.*

*Proof.*
1. By the handshake identity on $\overline{G[U]}$, $2m_G = \sum_{x \in U} \bar{d}_x \le 5 \cdot 1 = 5$, so $m_G \le 2$ and hence $e \le m_G - 1 \le 1$.
2. Since $m_G \ge 1$, pick distinct $u, v \in U$ with $uv \notin E(G)$. Let $W := U \setminus \{u, v\}$, so $|W| = 3$; write $W = \{w_1, w_2, w_3\}$ with $w_1, w_2, w_3$ pairwise distinct.
3. Because $u$ already has the non-neighbor $v$ in $U$ and $\bar{d}_u \le 1$, $u$ has **no** other non-neighbor in $U$; hence $u w_1, u w_2, u w_3 \in E(G)$ (and $d_u = 3$). Symmetrically, $v w_1, v w_2, v w_3 \in E(G)$ (and $d_v = 3$).
4. Inside $W = \{w_1, w_2, w_3\}$, at most one of the three pairs $\{w_1, w_2\}, \{w_2, w_3\}, \{w_1, w_3\}$ can be a non-edge of $G$ (otherwise some $w_i$ would have $\bar{d}_{w_i} \ge 2$, contradicting $\bar{d}_{w_i} \le 1$). Therefore at least two of the three pairs are edges of $G$, so some permutation $(p_1, p_2, p_3)$ of $(w_1, w_2, w_3)$ satisfies $p_1 p_2 \in E(G)$ and $p_2 p_3 \in E(G)$.
5. Applying Lemma 4.3(3) (with $I_0 = I$) to the non-edge $uv \notin E(G)$ and using $|N_x| + d_x + e_x = \Delta$ with $d_u = d_v = 3$ and $e_u, e_v \le e \le 1$:
   $$\Delta \le |S_u \cap S_v| + \max(3 + e_u, 3 + e_v) + 1 \le |S_u \cap S_v| + 5.$$
   Since $\Delta \ge 6$ (at $\Delta \ge 11$, $|S_u \cap S_v| \ge 6$), we have $|S_u \cap S_v| \ge 1$. Pick $z \in S_u \cap S_v \subseteq I$.
6. Since $u, p_1, p_2, p_3, v \in U$ are pairwise distinct and $z \in I = V \setminus U$, the six vertices $(u, p_1, p_2, p_3, v, z)$ are pairwise distinct, and $u p_1, p_1 p_2, p_2 p_3, p_3 v, v z, z u \in E(G)$. Thus $(u, p_1, p_2, p_3, v, z, u)$ is a simple cycle of length $6$ in $G$. $\square$

### 7.3 Case 7B: $\Delta(\overline{G[U]}) \ge 2$ (Uniform 20-Line Algebraic Reduction to `P3_weak_C6`)

*(Remark: Rather than enumerating all $31$ non-isomorphic 5-vertex graphs with $\Delta(\overline{G[U]}) \ge 2$ and handling $K_4 \sqcup \{4\}$ separately as in `D2B_AUDIT` §1.8–1.9(1), combining the 3-line Lemma 4.2 (`P3_weak_C6`) with choosing the minimum-slack center $c \in B := \{x \in U : \bar{d}_x \ge 2\}$ yields a **completely uniform, graph-enumeration-free algebraic proof** for all $\Delta \ge 11$, independently stress-tested across all $205{,}184$ labeled $(G[U], e)$ tuples with zero exceptions.)*

**Lemma 7.3 (Single-Inequality Trigger for `P3_weak_C6`).**  
*Under the setup of Lemma 7.1 with $\Delta \ge 7$ (in particular $\Delta \ge 11$), let $a, b, c \in U$ be pairwise distinct vertices with $ca \notin E(G)$, $cb \notin E(G)$, $d_c \le 2$, and $f(a) \le f(b)$. Set $M_a := \max(f(c), f(a))$ and $M_b := \max(f(c), f(b))$. If*
$$M_a + M_b + 3 \le \Delta + d_c,$$
*then $G$ contains a $C_6$.*

*Proof.* Note $M_a \le M_b$ (since $f(a) \le f(b)$) and $d_c \le f(c) \le M_a$.
1. Applying Lemma 4.3(3) (with $I_0 = I$) to the non-edges $ca, cb \notin E(G)$ and using $|N_x| + f(x) = \Delta$ (Lemma 7.1(1)):
   $$\Delta \le |S_c \cap S_a| + M_a + 1, \qquad \Delta \le |S_c \cap S_b| + M_b + 1.$$
2. Adding these two inequalities, applying Proposition 4.4 ($|S_c \cap S_a| + |S_c \cap S_b| \le |S_c| + |S_a \cap S_b \cap S_c|$), adding $d_c$ to both sides, and using $|S_c| + d_c \le \Delta$ (Lemma 7.1(1)) yields
   $$\Delta + d_c \le |S_a \cap S_b \cap S_c| + M_a + M_b + 2.$$
   Combined with $M_a + M_b + 3 \le \Delta + d_c$, this gives $|S_a \cap S_b \cap S_c| \ge 1$.
3. Since $d_c \le M_a$, we have $M_b + 3 \le M_b + 3 + (M_a - d_c) \le \Delta$; combined with $\Delta \le |S_c \cap S_b| + M_b + 1$, this gives $|S_c \cap S_b| \ge 2$.
4. Since $M_a \le M_b$ and $d_c \le 2$, we have $2M_a + 3 \le M_a + M_b + 3 \le \Delta + d_c \le \Delta + 2$, so $2M_a + 1 \le \Delta$. Since $\Delta \ge 7$, $2(M_a + 4) = 2M_a + 8 \le \Delta + 7 \le 2\Delta$, whence $M_a + 4 \le \Delta$; combined with $\Delta \le |S_c \cap S_a| + M_a + 1$, this gives $|S_c \cap S_a| \ge 3$.
5. All three hypotheses of Lemma 4.2 (`P3_weak_C6`) hold, yielding a $C_6$ in $G$. $\square$

**Lemma 7.4 (Neighborhood Double-Counting Identity on $\overline{G[U]}$).**  
*Under the setup of Lemma 7.1 with $e + 1 \le m_G$, let $c \in U$ have $N := N_{\overline{G[U]}}(c)$ of size $\bar{d}_c = 4 - d_c \in \{2, 3, 4\}$. Then*
$$\sum_{x \in N} f(x) + e_c + 1 \le 4\bar{d}_c + \binom{4 - \bar{d}_c}{2}.$$
*(Explicitly: $\le 8 - e_c$ for $\bar{d}_c = 2$; $\le 11 - e_c$ for $\bar{d}_c = 3$; $\le 15 - e_c$ for $\bar{d}_c = 4$.)*

*Proof.* Let $R := U \setminus (\{c\} \cup N)$, so $|R| = 5 - 1 - \bar{d}_c = 4 - \bar{d}_c = d_c$. Because no edge of $\overline{G[U]}$ joins $c$ to $R$, the edge set $E(\overline{G[U]})$ partitions into four pairwise disjoint sets:
- $E_c$: edges incident to $c$ ($|E_c| = \bar{d}_c$);
- $E_{\mathrm{in}}$: edges with both endpoints in $N$;
- $E_{\mathrm{cross}}$: edges with one endpoint in $N$ and one endpoint in $R$;
- $E_{\mathrm{out}}$: edges with both endpoints in $R$ ($|E_{\mathrm{out}}| \le \binom{|R|}{2} = \binom{4 - \bar{d}_c}{2}$).

Hence $m_G = \bar{d}_c + |E_{\mathrm{in}}| + |E_{\mathrm{cross}}| + |E_{\mathrm{out}}|$. On the other hand, summing $\bar{d}_x$ over $x \in N$ counts each edge of $E_c$ once, each edge of $E_{\mathrm{in}}$ twice, and each edge of $E_{\mathrm{cross}}$ once:
$$\sum_{x \in N} \bar{d}_x = \bar{d}_c + 2|E_{\mathrm{in}}| + |E_{\mathrm{cross}}|.$$
Therefore $\sum_{x \in N} \bar{d}_x + |E_{\mathrm{out}}| = m_G + |E_{\mathrm{in}}| \ge m_G$. Since $d_x + \bar{d}_x = 4$ for every $x \in N$, summing over $N$ gives
$$\sum_{x \in N} d_x + m_G \le \sum_{x \in N} d_x + \sum_{x \in N} \bar{d}_x + |E_{\mathrm{out}}| = 4\bar{d}_c + |E_{\mathrm{out}}| \le 4\bar{d}_c + \binom{4 - \bar{d}_c}{2}.$$
Meanwhile, since $c \notin N$ and $e_x \ge 0$ for all $x \in U$,
$$\sum_{x \in N} e_x + e_c + 1 \le e + 1 \le m_G.$$
Adding these two inequalities and canceling $m_G$ from both sides yields
$$\sum_{x \in N} f(x) + e_c + 1 = \sum_{x \in N} d_x + \sum_{x \in N} e_x + e_c + 1 \le 4\bar{d}_c + \binom{4 - \bar{d}_c}{2}. \qquad \square$$

**Theorem 7.5 (Refutation of $|U| = 5$ for $\Delta \ge 11$).**  
*Under the hypotheses of Theorem 1A, $|U| = 5$ implies $|E(H)| \le 5\Delta - 10$.*

*Proof.* Assume for contradiction that $|E(H)| + 9 \ge 5\Delta$. By Lemma 7.1(3), $m_G \ge 1$ and $e + 1 \le m_G$. Define the high-nondegree set
$$B := \{x \in U : \bar{d}_x \ge 2\} \subseteq U.$$
- **If $B = \emptyset$:** Then $\bar{d}_x \le 1$ for every $x \in U$, so Lemma 7.2 gives a $C_6$ in $G$, contradiction!
- **If $B \neq \emptyset$:** Choose $c \in B$ minimizing $e_c$ over $B$ (so $e_c \le e_v$ for all $v \in B$). Let $N := N_{\overline{G[U]}}(c)$, so $|N| = \bar{d}_c \in \{2, 3, 4\}$ and $d_c = 4 - \bar{d}_c \in \{0, 1, 2\}$. Choose pairwise distinct $a, b \in N$ achieving the two smallest values of $f$ on $N$, ordered $f(a) \le f(b)$ (so $f(b) \le f(x)$ for every $x \in N \setminus \{a, b\}$). Set $M_a := \max(f(c), f(a))$ and $M_b := \max(f(c), f(b))$.

  Since $\Delta \ge 11$, by Lemma 7.3 it suffices to prove the single inequality
  $$M_a + M_b \le d_c + 8 \qquad (\text{since } d_c + 8 + 3 = d_c + 11 \le d_c + \Delta).$$
  We split into two exhaustive subcases on $|B| \in \{1, 2, 3, 4, 5\}$:

  - **Subcase 7B.1 ($|B| = 1$, i.e., $B = \{c\}$):** Every $x \in U \setminus \{c\}$ satisfies $\bar{d}_x \le 1$. In particular, every $x \in N$ has $c \in N_{\overline{G[U]}}(x)$ and $\bar{d}_x \le 1$, so $\bar{d}_x = 1$ (hence $d_x = 3$) and $x$ has no other neighbor in $\overline{G[U]}$. Consequently $|E_{\mathrm{in}}| = |E_{\mathrm{cross}}| = 0$ in the notation of Lemma 7.4, and every $r \in R := U \setminus (\{c\} \cup N)$ has $\bar{d}_r \le 1$, so $2|E_{\mathrm{out}}| \le |R| = 4 - \bar{d}_c$. Thus
    $$m_G = \bar{d}_c + |E_{\mathrm{out}}| \le \bar{d}_c + \lfloor (4 - \bar{d}_c) / 2 \rfloor,$$
    and hence $e \le m_G - 1$ satisfies:
    1. *$\bar{d}_c = 2$ ($d_c = 2$, $m_G \le 3$, $e \le 2$, $d_a = d_b = 3$):* Here $e_a + e_b + e_c \le e \le 2$.
       - If $e_c \le 1$: $f(c) = 2 + e_c \le 3 \le 3 + e_a = f(a)$ and $f(c) \le 3 + e_b = f(b)$, so $M_a + M_b = (3 + e_a) + (3 + e_b) = 6 + e_a + e_b \le 8 \le 2 + 8 = d_c + 8$.
       - If $e_c = 2$: $e_a = e_b = 0$, so $f(c) = 4 > 3 = f(a) = f(b)$, giving $M_a + M_b = 4 + 4 = 8 \le 10 = d_c + 8$.
    2. *$\bar{d}_c = 3$ ($d_c = 1$, $m_G \le 3$, $e \le 2$, $d_x = 3$ for all $x \in N$):* Since $e_c \le e \le 2$, $f(c) = 1 + e_c \le 3 \le 3 + e_x = f(x)$ for every $x \in N$. Writing $N = \{a, b, x_3\}$ with $e_a \le e_b \le e_{x_3}$, we have $3(e_a + e_b) \le 2(e_a + e_b + e_{x_3}) \le 2e \le 4$, so $e_a + e_b \le 1$. Thus $M_a + M_b = (3 + e_a) + (3 + e_b) = 6 + e_a + e_b \le 7 \le 9 = d_c + 8$.
    3. *$\bar{d}_c = 4$ ($d_c = 0$, $m_G \le 4$, $e \le 3$, $d_x = 3$ for all $x \in N$):* Since $e_c \le e \le 3$, $f(c) = e_c \le 3 \le 3 + e_x = f(x)$ for every $x \in N$. Writing $N = \{a, b, x_3, x_4\}$ with $e_a \le e_b \le e_{x_3} \le e_{x_4}$, we have $2(e_a + e_b) \le e_a + e_b + e_{x_3} + e_{x_4} \le e \le 3$, so $e_a + e_b \le 1$. Thus $M_a + M_b = (3 + e_a) + (3 + e_b) = 6 + e_a + e_b \le 7 \le 8 = d_c + 8$.

  - **Subcase 7B.2 ($|B| \ge 2$):** Every edge of $\overline{G[U]}$ either has both endpoints in $B$ (at most $\binom{|B|}{2}$ edges) or has at least one endpoint in $U \setminus B$ (at most $\sum_{v \in U \setminus B} \bar{d}_v \le |U \setminus B| = 5 - |B|$ edges, since $\bar{d}_v \le 1$ for all $v \in U \setminus B$). Hence
    $$m_G \le \binom{|B|}{2} + (5 - |B|).$$
    Checking all four values $|B| \in \{2, 3, 4, 5\}$:
    - $|B| = 2$: $m_G \le 1 + 3 = 4 \implies m_G - 1 \le 3 < 4 = 2|B|$;
    - $|B| = 3$: $m_G \le 3 + 2 = 5 \implies m_G - 1 \le 4 < 6 = 2|B|$;
    - $|B| = 4$: $m_G \le 6 + 1 = 7 \implies m_G - 1 \le 6 < 8 = 2|B|$;
    - $|B| = 5$: $m_G \le 10 + 0 = 10 \implies m_G - 1 \le 9 < 10 = 2|B|$.
    Thus $m_G \le 2|B|$ in all cases. By minimality of $e_c$ on $B$, $|B| \cdot e_c \le \sum_{v \in B} e_v \le e \le m_G - 1 < 2|B|$, forcing **$e_c \le 1$**!

    Now apply Lemma 7.4 for each value $\bar{d}_c \in \{2, 3, 4\}$:
    1. *$\bar{d}_c = 2$ ($d_c = 2$, $f(c) = 2 + e_c$, need $M_a + M_b \le 10$):* Lemma 7.4 gives $f(a) + f(b) + e_c + 1 \le 8 + 1 = 9$, i.e., $f(a) + f(b) + e_c \le 8$.
       - If $f(c) \le f(a)$: $M_a + M_b = f(a) + f(b) \le 8 \le 10$.
       - If $f(a) < f(c) \le f(b)$: $M_a + M_b = (2 + e_c) + f(b) \le 2 + e_c + (f(a) + f(b)) \le 2 + 8 = 10$.
       - If $f(b) < f(c)$: $M_a + M_b = 2(2 + e_c) = 4 + 2e_c \le 6 \le 10$ (as $e_c \le 1$).
    2. *$\bar{d}_c = 3$ ($d_c = 1$, $f(c) = 1 + e_c$, need $M_a + M_b \le 9$):* Writing $N = \{a, b, x_3\}$ with $f(a) \le f(b) \le f(x_3)$, Lemma 7.4 gives $f(a) + f(b) + f(x_3) + e_c \le 11$.
       - If $f(c) \le f(a)$: $3(f(a) + f(b)) \le 2(f(a) + f(b) + f(x_3)) \le 22 \implies f(a) + f(b) \le 7$, so $M_a + M_b = f(a) + f(b) \le 7 \le 9$.
       - If $f(a) < f(c) \le f(b)$: $2f(b) \le f(b) + f(x_3) \le 11 \implies f(b) \le 5$, so $M_a + M_b = (1 + e_c) + f(b) \le 2 + 5 = 7 \le 9$.
       - If $f(b) < f(c)$: $M_a + M_b = 2(1 + e_c) \le 4 \le 9$.
    3. *$\bar{d}_c = 4$ ($d_c = 0$, $f(c) = e_c$, need $M_a + M_b \le 8$):* Writing $N = \{a, b, x_3, x_4\}$ with $f(a) \le f(b) \le f(x_3) \le f(x_4)$, Lemma 7.4 gives $f(a) + f(b) + f(x_3) + f(x_4) + e_c \le 15$.
       - If $f(c) \le f(a)$: $2(f(a) + f(b)) \le f(a) + f(b) + f(x_3) + f(x_4) \le 15 \implies f(a) + f(b) \le 7$, so $M_a + M_b = f(a) + f(b) \le 7 \le 8$.
       - If $f(a) < f(c) \le f(b)$: $3f(b) \le f(b) + f(x_3) + f(x_4) \le 15 \implies f(b) \le 5$, so $M_a + M_b = e_c + f(b) \le 1 + 5 = 6 \le 8$.
       - If $f(b) < f(c)$: $M_a + M_b = 2e_c \le 2 \le 8$.

  In every case $M_a + M_b \le d_c + 8$, so Lemma 7.3 yields a $C_6$ in $G$, contradiction! $\square$

---

## 8. Final Assembly of Theorem 1A and Complete Case Summary

**Proof of Theorem 1A.** Let $\Delta \ge 11$, let $G = (V, E)$ be a finite simple $C_6$-free graph with $\Delta(G) \le \Delta$, and let $S \subseteq E(G)$ be any strong clique of $G$. Form the ambient spanning subgraph $H = (V, S)$ on $V$. By Lemma 2.1 (from verified CCKP Lemma 4.3 at $k = 3$), $\mu(H) \le 5$. By Theorem 3.3 (Tutte–Berge derived from Mathlib's `SimpleGraph.tutte` via the $(q - 2)$-apex reduction) and Corollary 3.4, there exists $U \subseteq V$ with $|U| + \sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)| / 2 \rfloor = \mu(H) \le 5$, so $|U| \in \{0, 1, 2, 3, 4, 5\}$:

| $\|U\|$ | $d = 5 - \|U\|$ | Proof Method | Actual Threshold Proven | Reference |
|---:|---:|---|---:|---|
| `0` | `5` | KST tangent line $15x - 70 \le \binom{x}{3}$ ($h(5) = 36$) + superadditivity | $\Delta \ge 10$ | Theorem 5.5 |
| `1` | `4` | KST tangent line $10x - 40 \le \binom{x}{3}$ ($h(4) = 26$) + superadditivity | $\Delta \ge 9$ | Theorem 5.5 |
| `2` | `3` | KST tangent line $10x - 40 \le \binom{x}{3}$ ($h(3) = 17$) + superadditivity | $\Delta \ge 9$ | Theorem 5.5 |
| `3` | `2` | Simple-graph bound $\binom{5}{2} = 10$ ($h(2) = 10$) + superadditivity | $\Delta \ge 10$ | Theorem 5.5 |
| `4` | `1` | $C_0 = \emptyset$ ($\Delta \ge 10$) vs. exact $r_x^{C_0}$ accounting + Step 5 on $I_0$ + $K_{3,3} \supseteq C_6$ (Subcases A: $\Delta \ge 8$, B: $\Delta \ge 10$; budget $\le 1$ needs $\Delta \ge 11$) | **$\Delta \ge 11$** | Theorem 6.3 |
| `5` | `0` | Step 4 exact accounting + Case 7A ($\Delta(\overline{G[U]}) \le 1$, explicit $P_5$ + $z$, $\Delta \ge 6$) + Case 7B (min-slack $c \in B$, $|B| = 1$ vs $|B| \ge 2 \implies e_c \le 1$, neighborhood double-counting + `P3_weak_C6`) | **$\Delta \ge 11$** | Theorem 7.5 |

In all six cases, $|S| = |E(H)| \le 5\Delta - 10$. $\blacksquare$

### Independent Scratch Verification Log (Non-Lean Support Only)

- `/tmp/ldplan/verify_tb.py`: Exhaustively checked the easy direction, parity, no-1-factor, apex-inclusion, and barrier-extraction claims of Section 3 across all `1,100` labeled simple graphs on $n \in \{0, 1, 2, 3, 4, 5\}$ vertices (`0` failures).
- `/tmp/ldplan/verify_all_1A.py`: Checked Proposition 5.2 for $x \in [0, 200]$, all $h(t)$ bounds and superadditivity pairs in Section 5, exact $|U| = 4$ accounting with $r_x^{C_0}$ on `5,000` random concrete graphs and exhaustive $c \in \{0..3\}^4$ for Subcases 4.1A/B in Section 6, and exhaustively checked Lemmas 7.2–7.4 and Theorem 7.5 across all `205,184` labeled $(G[U], e)$ tuples on $5$ vertices (`0` failures; observed $\max(M_a + M_b - d_c) = 7 \le 8$).

STATUS: READY (no GAP)
