# Second Independent Adversarial Audit of Direction D (`D2B_AUDIT.md`)

**Date:** 2026-11-28  
**Independence Protocol:** Sections 1–3 below were researched, proved, and written strictly **before** opening `D2_AUDIT.md`, `D1_PRIOR_WORK.md`, or `NEXT_STRC6.md` §D.4. Only `NEXT_STRC6.md` §D.2–D.3 (plus §A.1–A.2 for $G_3^{(t)}$ definitions) and `sources/2003.10139/Main_2020_3_22.tex` were read prior to writing §§1–3.

---

## §1. Complete Rigorous Reconstruction of the Proof (with Every Detail & Inequality Checked)

### Theorem Statement
Let $k \ge 3$ be an integer, and let $G = (V(G), E(G))$ be a finite simple $C_{2k}$-free graph with maximum degree $\Delta(G) \le \Delta$. Define
$$\Delta_0^{\mathrm{crude}}(k) := \max\!\Bigl(2k^2 - 3k + 4,\; 5k - 2,\; k\bigl((2k-1)(k-1) - 1\bigr) + 3k^2 - 5k + 2\Bigr) = 2k^3 - 5k + 2.$$
Explicitly, expanding the third term (which dominates for all $k \ge 3$):
$$k\bigl((2k-1)(k-1) - 1\bigr) + 3k^2 - 5k + 2 = k(2k^2 - 3k) + 3k^2 - 5k + 2 = 2k^3 - 5k + 2.$$
Check: $k=3: 54 - 15 + 2 = 41$; $k=4: 128 - 20 + 2 = 110$; $k=5: 250 - 25 + 2 = 227$; $k=6: 432 - 30 + 2 = 404$ (exact match to §D.3).

Then for every $\Delta \ge \Delta_0^{\mathrm{crude}}(k) = 2k^3 - 5k + 2$,
$$\omega'_2(G) \le (2k - 1)\Delta - \binom{2k - 1}{2}.$$
Moreover, at $k = 3$ ($C_6$-free), the bound $\omega'_2(G) \le 5\Delta - 10$ holds for all $\Delta \ge 13$ directly from the unmodified Step 3 bound + exact $|U|=5$ analysis (§1.8), and for all **$\Delta \ge 11$** with three elementary 3–5 line refinements (§1.9).

---

### §1.0 Setup, Conventions, and Non-Induced Subgraph Discipline
Let $S \subseteq E(G)$ be **any** strong clique of $G$ (note: maximality of $S$ is never actually needed in §§1.1–1.9, so the bound holds for every strong clique $S$). By definition, for any two edges $e_1, e_2 \in S$, either $e_1 = e_2$, or $e_1 \cap e_2 \neq \emptyset$, or $e_1 = ab$ and $e_2 = cd$ are vertex-disjoint and there exists an edge $f \in E(G)$ with one endpoint in $\{a, b\}$ and the other in $\{c, d\}$.

Let $H := G[S]$ denote the **edge-induced** subgraph spanned by $S$:
$$E(H) := S, \qquad V(H) := \bigcup_{e \in S} e \subseteq V(G).$$
**Crucial distinction:** $H$ is **not** assumed to be a vertex-induced subgraph of $G$. In general, $E(G)$ may contain four kinds of non-$H$ edges relative to any subset $U \subseteq V(H)$ with $I := V(H) \setminus U$:
1. Extra edges inside $U$: $E_{\mathrm{ex}}^U := E(G[U]) \setminus E(H[U])$.
2. Extra edges between $U$ and $I$: $E_{\mathrm{ex}}^{UI} := E_G(U, I) \setminus E_H(U, I)$.
3. Extra edges inside $I$: $E_{\mathrm{ex}}^I := E(G[I])$.
4. Extra edges touching $V(G) \setminus V(H)$: $E_{\mathrm{ex}}^{\mathrm{out}} := E_G(V(H), V(G) \setminus V(H)) \cup E(G - V(H))$.

*(Optional cleanup remark: replacing $G$ by $G[V(H)]$ preserves $C_{2k}$-freeness, preserves $\Delta \le \Delta(G)$, and preserves that $S$ is a strong clique because any bridging edge $f$ between disjoint $e_1, e_2 \in S$ has both endpoints in $V(S) = V(H)$. Even without this reduction, the proof below explicitly tracks $r_x^{\mathrm{out}} := |N_G(x) \cap (V(G) \setminus V(H))| \ge 0$ and remains valid.)*

Suppose for contradiction that
$$|E(H)| \ge (2k - 1)\Delta - \binom{2k - 1}{2} + 1.$$

---

### §1.1 Step 1: Matching Number Bound $\mu(H) \le 2k - 1$ (Audit & Full Repair of CCKP Lemma 4.3)
Every matching $M \subseteq E(H)$ is a subset of $S$ and hence a strong clique in $G$. If $\mu(H) \ge 2k$, then $H$ contains a matching $M$ of size $2k$ ($2k \ge 6$), and CCKP Lemma 4.3 (`lem:matching` in `Main_2020_3_22.tex:635-802`) asserts that $G$ contains a $C_{2k}$, contradicting $C_{2k}$-freeness of $G$.

Because `Main_2020_3_22.tex` is a preprint and must be independently verified line-by-line, we audited its complete dependency chain (`lem:matching:path`, `obs:special`, `lem:path1`, `lem:matching`) and **found 4 genuine typos/omissions in the preprint proof — all cleanly repairable with zero change to the statement or structure:**

1. **Lemma 2.1 (`lem:matching:path`, lines 284–311, first part only):**  
   Let $G'$ be bipartite with parts $(Y, X)$ and matching $M = \{y_1 x_1, \dots, y_n x_n\}$ ($y_i \in Y, x_i \in X$) that is a strong clique in $G'$. Form the auxiliary digraph $D$ on $\{1, \dots, n\}$ with arc $i \to j$ iff $x_i y_j \in E(G')$. Since $G'$ is bipartite, for $i \neq j$ neither $x_i x_j$ nor $y_i y_j$ lies in $E(G')$, so strong-cliquehood forces $x_i y_j \in E(G')$ or $x_j y_i \in E(G')$; thus $D$ is semicomplete (contains a tournament). By Rédei's theorem (standard 5-line induction on $n$), $D$ has a Hamiltonian directed path, WLOG $1 \to 2 \to \dots \to n$. Hence $y_1 x_1 y_2 x_2 \dots y_n x_n$ is a $P_{2n}$ in $G'[V(M)]$. **VERIFIED.**

2. **Definitions & Observation 4.1 (`obs:special`, lines 556–584):**  
   For a matching $M$ in $G$ and $x \in V(M)$, let $x'$ be the $M$-mate of $x$. An *$(x, M)$-path* is a simple path $P$ in $G[V(M)]$ starting at $x$ whose last edge is not in $M$ and such that for all distinct $u, v \in V(P)$, $uv \in M \implies uv \in E(P)$. (Consequently, if $P$ starts with an edge $xy \notin M$ then $x' \notin V(P)$; if $P$ ends at $r$, then $r' \notin V(P)$.)  
   For $|M| = m \ge 3$ and $M$ a strong clique in $G$:
   - **(a) No $(x, M)$-path of length $2 \iff M$ is $x$-special:**  
     If $x'$ has any neighbor $v \in V(M) \setminus \{x, x'\}$, then $x - x' - v$ is an $(x, M)$-path of length $2$ (last edge $x'v \notin M$). Thus no length-2 path implies $N_G(x') \cap V(M) = \{x\}$. Strong-cliquehood then gives $x$ a neighbor $x_i$ in every $e_i = x_i x_i' \in M \setminus \{xx'\}$ ($2 \le i \le m$). If any $x_i$ had a neighbor $v \in V(M) \setminus \{x, x', x_i, x_i'\}$, then $x - x_i - v$ would be a length-2 $(x, M)$-path; hence $x_i x_j \notin E(G)$ and $x_i x_j' \notin E(G)$ for $2 \le i \neq j \le m$. Strong-cliquehood between $e_i$ and $e_j$ then forces $x_i' x_j' \in E(G)$ for all $2 \le i < j \le m$. Finally, since $m \ge 3$, for each $i \ge 2$ there is $j \ge 2, j \neq i$ with $x_i' x_j' \in E(G)$, so $x x_i' \in E(G)$ would give length-2 path $x - x_i' - x_j'$; hence $x x_i' \notin E(G)$. Thus $M$ is $x$-special. The converse is immediate since $N_{G[V(M)]}(x') = \{x\}$ and $N_{G[V(M)]}(x_i) = \{x, x_i'\}$. **VERIFIED.**
   - **(b) If $M$ is $x$-special, then for every $\ell \in \{1, \dots, m\} \setminus \{2\}$, an $(x, M)$-path of length $\ell$ exists:**  
     $\ell = 1$: $x - x_2$. For $3 \le \ell \le m$: $x - x_2 - x_2' - x_3' - \dots - x_\ell'$ has $\ell + 1$ distinct vertices, length $\ell$, last edge $x_{\ell-1}' x_\ell' \notin M$, and its only pair of $M$-mates in $V(P)$ is $\{x_2, x_2'\}$ with $x_2 x_2' \in E(P)$. **VERIFIED.**

3. **Lemma 4.2 (`lem:path1`, lines 587–631) + Explicit Failure Corollary (GAP #1 repaired):**  
   *Statement:* Let $M$ be a matching that is a strong clique in $G$, $|M| = m \ge 2$, $x \in V(M)$, $M$ not $x$-special, and $N_G(x) \cap (V(M) \setminus \{x, x'\}) \neq \emptyset$. Then for every $\ell \in \{1, \dots, m - 1\}$, there is an $(x, M)$-path of length $\ell$.  
   *Proof & Repair:* Induct on $\ell$. Base cases $\ell = 1$ (use $xy$ for $y \in N_G(x) \cap (V(M) \setminus \{x, x'\})$) and $\ell = 2$ ($m \ge 3$, by Observation 4.1(a)) hold. For $\ell \ge 3$ ($m \ge 4$), set $M' = M \setminus \{xx'\}$ ($|M'| = m - 1 \ge 3$). If a $(y, M')$-path $Q$ of length $\ell - 1$ exists, prepending $xy$ gives an $(x, M)$-path of length $\ell$ (since $x, x' \notin V(M') \supseteq V(Q)$). Otherwise, by IH on $(y, M')$ (note $\ell - 1 \le |M'| - 1$), either:
   - $M'$ is $y$-special $\implies$ by Obs. 4.1(b), $\ell - 1 = 2$ ($\ell = 3$); or
   - $y$ has no neighbor in $V(M') \setminus \{y, y'\}$. **[REPAIR of CCKP line 607 omission:]** Then $y'$ has a neighbor in every edge of $M' \setminus \{yy'\}$, and any $(y', M')$-path $Q'$ of length $\ell - 2 \in \{1, \dots, |M'| - 2\}$ cannot contain $y$ (since $\deg_{G[V(M')]}(y) = 1$, so $Q'$ could only visit $y$ as its last vertex via edge $y'y \in M'$, forbidden by definition of $(y', M')$-path). Hence $x - y - y' + Q'$ would be an $(x, M)$-path of length $\ell$. Thus no $(y', M')$-path of length $\ell - 2$ exists. By IH + Obs. 4.1(b) applied to $y'$, $M'$ must be $y'$-special and $\ell - 2 = 2$ ($\ell = 4$, so $m \ge 5$).
   
   The 4 explicit length-3 paths in case 1 ($xzz'w', xz'zy, xx'zy, xx'z'w'$ for $xz, xz', x'z, x'z' \in E(G)$) and 4 explicit length-4 paths in case 2 ($xzww'y', xz'zwr, xx'zwr, xx'z'zw$ for $xz, xz', x'z, x'z' \in E(G)$) were all checked edge-by-edge and vertex-disjointness-wise: all 8 are valid $(x, M)$-paths.  
   **Failure Corollary (used 5 times in Lemma 4.3):** For $|M'| \ge 3$, $v \in V(M')$, and $1 \le L \le |M'| - 1$, if no $(v, M')$-path of length $L$ exists, then by the same $v - v' + Q'$ argument, exactly one of three cases holds:
   - (i) $L = 1$ and $N_G(v) \cap (V(M') \setminus \{v, v'\}) = \emptyset$;
   - (ii) $L = 2$ and $M'$ is $v$-special;
   - (iii) $L = 3$ and $M'$ is $v'$-special.

4. **Lemma 4.3 (`lem:matching`, lines 635–802) — 3 Preprint Bugs Repaired:**  
   *Statement:* If $M$ is a matching and strong clique of $G$ with $|M| = 2m \ge 6$, then $G$ contains $C_{2m}$.
   - **[REPAIR #2 — Line 642 definition bug:]** CCKP defines $W(x)$ as a maximum subset of $V(M) \cap N_G(x)$ containing $\le 1$ endpoint of each edge in $M \setminus \{xx'\}$. Literally read, this includes $x' \in W(x)$ (and $x \in W'(x)$), breaking vertex disjointness throughout the proof. **Correct definition:** For every $x \in V(M)$, let $\mathcal{W}(x)$ be the family of maximum-size subsets $W \subseteq (V(M) \setminus \{x, x'\}) \cap N_G(x)$ containing at most one endpoint of each edge in $M \setminus \{xx'\}$. Since each of the $2m - 1$ edges of $M \setminus \{xx'\}$ has an edge to $\{x, x'\}$, $|W(x)| + |W(x')| \ge 2m - 1$ for any $W(x) \in \mathcal{W}(x), W(x') \in \mathcal{W}(x')$, so choosing $x \in V(M)$ maximizing $|W(x)|$ gives $|W(x)| \ge m \ge 3$, with $W(x), W'(x), \{x, x'\}$ pairwise disjoint.
   - **Claim 4.4 (`claim:indep`, lines 645–695) [REPAIR #3 & #4]:** Strengthen the quantifier cleanly to: *For every $x \in V(M)$ and every choice $W(x) \in \mathcal{W}(x)$, if $W(x)$ is not independent in $G$, then $C_{2m} \subseteq G$* (equivalently: if $G[V(M)]$ contains any triangle $xyz$ on 3 distinct edges of $M$, then $C_{2m} \subseteq G$, because any $y, z \in N_G(x)$ from distinct edges of $M \setminus \{xx'\}$ can be extended independently on the remaining edges to a $W(x) \in \mathcal{W}(x)$ containing $\{y, z\}$).
     - *Part 1 ($G[W(x)]$ has a $P_3$ $y-z-w$):* $M' = M \setminus \{xx', yy', zz'\}$, $|M'| = 2m - 3 \ge 3$, $L = 2m - 4 = |M'| - 1 \ge 2$. If a $(w, M')$-path $P$ of length $2m - 4$ ends at $r \in V(M') \setminus \{w, w'\}$ (so $r' \notin V(P)$), the 4 cases $rx, rx', r'x, r'x' \in E(G)$ add paths of length 4 ($r-x-y-z-w$, $r-x'-x-z-w$, $r-r'-x-z-w$, $r-r'-x'-x-w$), giving $C_{2m}$. If no such $P$ exists, by the Failure Corollary (parity eliminates $L = 3$), $m = 3$ and $M' = \{ww', ss', rr'\}$ is $w$-special ($wr, ws, s'r' \in E(G)$); the 4 cases between $\{x, x'\}$ and $\{r, r'\}$ give explicit $C_6$'s ($xrr's'swx$, $xr's'swzx$, $xx'rwzyx$, $xx'r's'swx$). All verified.
     - *Part 2 ($G[W(x)]$ has edge $yz$ and no $P_3$):* $M' = M \setminus \{xx', yy'\}$, $|M'| = 2m - 2 \ge 4$, $L = 2m - 4 \in [2, |M'|-1]$. If a $(z, M')$-path $P$ of length $2m - 4$ ends at $r$ ($r' \notin V(P)$), then $rx', r'x, r'x' \in E(G)$ close $C_{2m}$ via $r-x'-x-y-z$, $r-r'-x-y-z$, $r-r'-x'-x-z$; hence $rx \in E(G)$ and $r'x \notin E(G)$. **[REPAIR of CCKP lines 685–686:]** Applying strong-cliquehood to $\{y, y'\}$ and $\{r, r'\}$: if $ry', r'y,$ or $r'y' \in E(G)$, then adding $r-y'-y-x-z$, $r-r'-y-x-z$, or $r-r'-y'-y-z$ to $P$ gives $C_{2m}$; hence $ry \in E(G)$. Crucially, because $r'x \notin E(G)$ and $rx \in E(G)$, maximality of $W(x) \in \mathcal{W}(x)$ **forces $r \in W(x)$** (the edge $rr' \in M \setminus \{xx'\}$ can only contribute $r$, not $r'$, to $W(x)$). Thus $r - y - z$ is a $P_3$ in $G[W(x)]$, contradiction. If no such $P$ exists, the Failure Corollary forces $m = 3$ and $M'$ $z$-special of size $4$ ($M' = \{zz', aa', bb', cc'\}$), giving $C_6$: $z - a - a' - b' - c' - c - z$. All verified.
   - **Claim 4.5 (`claim:indep2`, lines 697–729):** For $y'z', z'w' \in E(G)$ in $W'(x)$: $m = 3$ gives $C_6$ $xyy'z'w'wx$. For $m \ge 4$: $\{y, z, w\}$ is independent (Claim 4.4); $y'w' \notin E(G)$ (else triangle $y'z'w'$ on 3 edges of $M$ contradicts Claim 4.4); WLOG $yw' \in E(G)$. With $M' = M \setminus \{xx', yy', zz'\}$ ($|M'| = 2m - 3 \ge 5$) and $L = 2m - 5 \ge 3$, a $(w', M')$-path $P$ of length $2m - 5$ ending at $r$ closes $C_{2m}$ in all 4 cases ($r-x-y-y'-z'-w'$, $r-x'-x-z-z'-w'$, $r-r'-x-z-z'-w'$, $r-r'-x'-x-y-w'$). If no $P$ exists, the Failure Corollary gives $m = 4$ and $M'$ $w$-special of size 5, whose $K_4$ contains a triangle on 3 distinct edges of $M$, contradicting Claim 4.4. All verified.
   - **Claim 4.6 (`claim:indep3`, lines 737–791):** Choose $x \in V(M)$ maximizing $|W(x)| \ge m \ge 3$. Suppose $y'z' \in E(G)$ in $W'(x)$ and pick $w' \in W'(x) \setminus \{y', z'\}$. $\{y, z, w\}$ is independent (Claim 4.4) and $w'y', w'z' \notin E(G)$ (Claim 4.5). Not both $wy', wz' \in E(G)$ (else triangle $z'wy'$ contradicts Claim 4.4); WLOG $wy' \notin E(G) \implies yw' \in E(G)$. Set $M' = M \setminus \{yy', zz', ww'\}$, so $|M'| = 2m - 3 \ge 3$ *(typo fix from CCKP line 748's "$\ge 5$")*.
     - *Case 1 ($wz' \in E(G)$):* $m = 3 \implies C_6$ $x-y-w'-w-z'-z-x$. For $m \ge 4$ ($|M'| \ge 5$, $L = 2m - 5 \ge 3$): an $(x, M')$-path $P$ of length $2m - 5$ ending at $r$ closes $C_{2m}$ via the 4 edges between $\{r, r'\}$ and $\{z, z'\}$ ($r-z-z'-y'-y-x$, $r-z'-w-w'-y-x$, $r-r'-z-z'-w-x$, $r-r'-z'-y'-y-x$). If no $P$ exists, $m = 4$ and $M'$ is $x'$-special of size 5 $\implies K_4$ triangle contradicts Claim 4.4.
     - *Case 2 ($wz' \notin E(G) \implies w'z \in E(G)$):* For $m \ge 3$, $L = 2m - 5 \in [1, |M'| - 2]$: an $(x, M')$-path $P$ of length $2m - 5$ ending at $r$ closes $C_{2m}$ via ($r-z-z'-y'-y-x$, $r-z'-z-w'-w-x$, $r-r'-z-w'-w-x$, $r-r'-z'-y'-y-x$). If no $P$ exists, the Failure Corollary yields either: (iii) $m = 4$ and $M'$ $x'$-special of size 5 (triangle contradicts Claim 4.4), or (i) $m = 3$ ($|M'| = 3$, $M' = \{xx', aa', bb'\}$) and $N_G(x) \cap \{a, a', b, b'\} = \emptyset$, so WLOG $x'a', x'b' \in E(G)$. If $ya, yb \in E(G)$ then $y-a-a'-x'-b'-b-y$ is $C_6$; else WLOG $ya \notin E(G)$, and the 3 remaining edges $a'y, a'y', ay'$ give $C_6$'s $xx'a'yw'wx$, $xx'a'y'z'zx$, $xx'a'ay'yx$. All verified.
   - **Final step (lines 793–802):** Both $W(x) = \{u_1, \dots, u_n\}$ ($n \ge m \ge 3$) and $W'(x) = \{u_1', \dots, u_n'\}$ are independent in $G$ and disjoint from $\{x, x'\}$. Hence $G[W(x) \cup W'(x)]$ is bipartite with matching strong clique $\{u_1 u_1', \dots, u_n u_n'\}$. By Lemma 2.1, relabeling gives a path $u_1 u_1' u_2 u_2' \dots u_n u_n'$. Truncating to $u_1 u_1' \dots u_{m-1} u_{m-1}' u_m$ (valid since $n \ge m$) and adding $u_m - x - u_1$ yields a $C_{2m}$ in $G$. **COMPLETE.**

Thus $\mu(H) \le 2k - 1$.

---

### §1.2 Step 2: Tutte–Berge Decomposition and Convexity Bound
By the Tutte–Berge theorem applied to the finite simple graph $H$, there exists $U \subseteq V(H)$ such that
$$\mu(H) = \frac{1}{2}\Bigl(|V(H)| + |U| - o(H - U)\Bigr),$$
where $o(H - U)$ is the number of odd-order connected components of $H - U$. Writing each component $C \in \mathrm{comp}(H - U)$ as $|V(C)| = 2t_C + \mathbf{1}_{|V(C)|\text{ odd}}$ with $t_C := \lfloor |V(C)|/2 \rfloor \ge 0$, summing over all components gives $|V(H)| - |U| = 2\sum_C t_C + o(H - U)$, hence
$$|U| + \sum_{C \in \mathrm{comp}(H - U)} t_C = \mu(H) \le 2k - 1.$$
Let $d := 2k - 1 - |U| \ge \sum_C t_C \ge 0$. For each component $C$, $|V(C)| \le 2t_C + 1$ (and if $t_C = 0$ then $|V(C)| = 1, |E(C)| = 0$), so $|E(C)| \le \binom{2t_C + 1}{2} = f(t_C)$ where $f(t) := 2t^2 + t$. Since $f(0) = 0$ and $f(a + b) - f(a) - f(b) = 4ab \ge 0$ for all $a, b \ge 0$, $f$ is superadditive and increasing on $\mathbb{Z}_{\ge 0}$, so
$$|E(H - U)| = \sum_{C \in \mathrm{comp}(H - U)} |E(C)| \le \sum_C f(t_C) \le f\!\left(\sum_C t_C\right) \le f(d) = \binom{2d + 1}{2} = d(2d + 1).$$

---

### §1.3 Step 3: Case $|U| \le 2k - 2$ ($1 \le d \le 2k - 1$)
Every edge of $H$ either lies in $H - U$ or has at least one endpoint in $U$. Since $\deg_H(x) \le \deg_G(x) \le \Delta$ for every $x \in U$,
$$|E(H)| \le |U|\Delta + |E(H - U)| \le (2k - 1 - d)\Delta + d(2d + 1).$$
This is $\le (2k - 1)\Delta - \binom{2k - 1}{2} = (2k - 1)\Delta - (2k - 1)(k - 1)$ if and only if
$$d\Delta \ge d(2d + 1) + (2k - 1)(k - 1) \iff \Delta \ge g(d) := 2d + 1 + \frac{(2k - 1)(k - 1)}{d}.$$
On $(0, \infty)$, $g''(d) = \frac{2(2k-1)(k-1)}{d^3} > 0$, so $g$ is strictly convex and attains its maximum on $[1, 2k - 1]$ at an endpoint:
- $d = 1$ ($|U| = 2k - 2$): $g(1) = 3 + (2k - 1)(k - 1) = 2k^2 - 3k + 4$;
- $d = 2k - 1$ ($|U| = 0$): $g(2k - 1) = 4k - 1 + (k - 1) = 5k - 2$.

Hence for all $\Delta \ge \max(2k^2 - 3k + 4,\; 5k - 2)$, we obtain $|E(H)| \le (2k - 1)\Delta - \binom{2k-1}{2}$, contradicting our assumption!  
*Numerical check:*
- $k = 3$: $g(1) = 13, g(2) = 10, g(3) = 10.\overline{3} \to 11, g(4) = 11.5 \to 12, g(5) = 13 \implies \Delta \ge 13$.
- $k = 4$: $\max(24, 18) = 24$. $k = 5$: $\max(39, 23) = 39$. $k = 6$: $\max(58, 28) = 58$. Exact match to §D.3.

---

### §1.4 Step 4: Case $|U| = 2k - 1$ — Exact Slack Accounting with All 4 Extra-Edge Types
Now $|U| = 2k - 1$, so $d = 0$, forcing $t_C = 0$ (i.e. $|V(C)| = 1$) for every component $C$ of $H - U$. Hence $I := V(H) \setminus U$ is an **independent set in $H$** (equivalently, $U$ is a vertex cover of $H$). $I$ is **not** assumed independent in $G$.

Define for every $x \in U$:
- $s_x := \Delta - \deg_H(x) \ge 0$, $s := \sum_{x \in U} s_x$;
- $m_G := \binom{2k - 1}{2} - |E(G[U])| = |E(\overline{G[U]})| \ge 0$;
- $m_{\mathrm{ex}} := |E(G[U]) \setminus E(H[U])| \ge 0$;
- $d_x := \Delta - \deg_G(x) \ge 0$;
- $r_x^I := |(N_G(x) \setminus N_H(x)) \cap I| \ge 0$ (non-$H$ $G$-edges between $U$ and $I$);
- $r_x^{\mathrm{out}} := |N_G(x) \cap (V(G) \setminus V(H))| \ge 0$ (edges leaving $V(H)$);
- $e_x := d_x + r_x^I + r_x^{\mathrm{out}} \ge 0$, $e := \sum_{x \in U} e_x \ge 0$.

Because $U$ is a vertex cover of $H$, every edge in $H[U]$ is counted twice in $\sum_{x \in U} \deg_H(x)$ and every edge in $E_H(U, I)$ once:
$$|E(H)| = |E(H[U])| + |E_H(U, I)| = \sum_{x \in U} \deg_H(x) - |E(H[U])|.$$
Substituting $\sum_{x \in U} \deg_H(x) = (2k - 1)\Delta - s$ and $|E(H[U])| = |E(G[U])| - m_{\mathrm{ex}} = \binom{2k-1}{2} - m_G - m_{\mathrm{ex}}$ yields the exact identity:
$$|E(H)| = (2k - 1)\Delta - \binom{2k - 1}{2} + m_G + m_{\mathrm{ex}} - s.$$
For every $x \in U$, the neighborhood $N_G(x)$ partitions into four pairwise disjoint sets: $N_H(x) \cap U$, $N_H(x) \cap I$, $(N_G(x) \setminus N_H(x)) \cap U$, and $(N_G(x) \setminus N_H(x)) \setminus U$. Therefore
$$\deg_G(x) = \deg_H(x) + \deg_{G[U]\setminus H[U]}(x) + r_x^I + r_x^{\mathrm{out}},$$
which gives the exact decompositions:
$$s_x = \deg_{G[U]\setminus H[U]}(x) + e_x \ge \deg_{G[U]\setminus H[U]}(x), \qquad s = 2m_{\mathrm{ex}} + e \ge 2m_{\mathrm{ex}}.$$
Since $|E(H)| \ge (2k - 1)\Delta - \binom{2k-1}{2} + 1$, we must have
$$m_G + m_{\mathrm{ex}} - s = m_G - m_{\mathrm{ex}} - e \ge 1.$$
This immediately implies:
1. $m_G \ge m_{\mathrm{ex}} + e + 1 \ge m_{\mathrm{ex}} + 1 \ge 1$ (so $G[U]$ has at least one non-edge);
2. $e \le m_G - m_{\mathrm{ex}} - 1 \le m_G - 1 \le \binom{2k-1}{2} - 1$;
3. $s \le m_G + m_{\mathrm{ex}} - 1 = \binom{2k-1}{2} - |E(H[U])| - 1 \le \binom{2k-1}{2} - 1$.

Furthermore, we have the exact **cancellation identity** (eliminating $H[U]$ completely!):
$$|N_H(x) \cap I| = \deg_H(x) - \deg_{H[U]}(x) = \Delta - \bigl(s_x + \deg_{H[U]}(x)\bigr) = \Delta - \bigl(e_x + \deg_{G[U]}(x)\bigr),$$
and for $S_x := N_G(x) \cap I$,
$$\Delta - \deg_{G[U]}(x) - e_x = |N_H(x) \cap I| \le |S_x| = |N_H(x) \cap I| + r_x^I = \Delta - \deg_{G[U]}(x) - d_x - r_x^{\mathrm{out}} \le \Delta - \deg_{G[U]}(x).$$
Notice that **extra edges in $E(G[U]) \setminus E(H[U])$ ($m_{\mathrm{ex}} > 0$) strictly hurt a counterexample**: they shrink the budget for $e$ from $m_G - 1$ to $m_G - 1 - m_{\mathrm{ex}}$ while leaving every bound below unchanged as a function of $(G[U], (e_x)_{x \in U})$.

---

### §1.5 Step 5: Bipartite $C_{2k}$ Forces Large Common $I$-Neighborhoods for Non-Edges in $U$
Let $u, v \in U$ be distinct with $uv \notin E(G)$. Recall $S_x := N_G(x) \cap I$ and define:
$$A := (N_H(u) \cap I) \setminus N_G(v) = (N_H(u) \cap I) \setminus S_v, \qquad B := (N_H(v) \cap I) \setminus N_G(u) = (N_H(v) \cap I) \setminus S_u.$$
- **Disjointness:** $A, B \subseteq I = V(H) \setminus U$, so $A, B$ are disjoint from $\{u, v\}$. Also $A \cap B = \emptyset$, since $a \in A \implies a \in N_H(u) \subseteq N_G(u) \implies a \notin B$.
- **Complete bipartite $G$-edges between $A$ and $B$:** Let $a \in A$ and $b \in B$. Then $ua, vb \in E(H)$ are vertex-disjoint edges in the strong clique $S = E(H)$. Hence at least one of $uv, ub, va, ab$ belongs to $E(G)$. We have $uv \notin E(G)$ by choice of $u, v$; $ub \notin E(G)$ since $b \notin N_G(u)$; and $va \notin E(G)$ since $a \notin N_G(v)$. (Note how critical it is that $A$ and $B$ subtract $N_G$, **not** $N_H$!) Therefore **$ab \in E(G)$** for all $a \in A, b \in B$.
- **$C_{2k}$ contradiction if $\min(|A|, |B|) \ge k - 1$:** Suppose $|A| \ge k - 1$ and $|B| \ge k - 1$. Pick pairwise distinct $a_1, \dots, a_{k-1} \in A$ and $b_1, \dots, b_{k-1} \in B$. Since $k \ge 3$, $k - 1 \ge 2$, so $a_1 \neq a_{k-1}$ and $b_1 \neq b_2$. Consider the walk
  $$u - a_1 - b_1 - v - b_2 - a_2 - b_3 - a_3 - \cdots - b_{k-1} - a_{k-1} - u.$$
  All $2k$ vertices $u, v, a_1, \dots, a_{k-1}, b_1, \dots, b_{k-1}$ are distinct, and every consecutive pair is an edge of $G$ ($ua_1, a_{k-1}u \in E(H)$; $vb_1, vb_2 \in E(H)$; all $a_i b_j \in E(G)$). This is a $C_{2k}$ in $G$, contradiction!
- **Intersection lower bound:** Thus $\min(|A|, |B|) \le k - 2$.
  - If $|A| \le k - 2$: since $(N_H(u) \cap I) \setminus A = (N_H(u) \cap I) \cap S_v \subseteq S_u \cap S_v$, we get $|S_u \cap S_v| \ge |N_H(u) \cap I| - (k - 2)$.
  - If $|B| \le k - 2$: symmetrically, $|S_u \cap S_v| \ge |N_H(v) \cap I| - (k - 2)$.
  
  In both cases:
  $$|S_u \cap S_v| \ge \min\!\bigl(|N_H(u) \cap I|,\; |N_H(v) \cap I|\bigr) - (k - 2) = \Delta - \max\!\bigl(e_u + \deg_{G[U]}(u),\; e_v + \deg_{G[U]}(v)\bigr) - (k - 2).$$
  (Note: this inequality holds unconditionally even if the right-hand side is negative, since $|S_u \cap S_v| \ge 0$.)

---

### §1.6 Step 6: Component Size Bound in $\overline{G[U]}$ via Tree Union Bound & $K_{k, k} \supseteq C_{2k}$
Suppose the complement graph $\overline{G[U]}$ has a connected component $K$ with $|V(K)| \ge k$. Taking a spanning tree of $K$ and pruning leaves (or BFS truncation) gives a $k$-vertex subtree $T \subseteq \overline{G[U]}$ with $|E(T)| = k - 1$. Root $T$ at an arbitrary $v_1 \in V(T)$ and orient all $k - 1$ edges of $T$ away from $v_1$.

- **Tree union bound:** If $w \in S_{v_1} \setminus \bigcap_{v \in V(T)} S_v$, choose $v \in V(T)$ with $w \notin S_v$ and follow the unique path $v_1 = z_0 \to z_1 \to \dots \to z_r = v$ in $T$. Let $j$ be the first index with $w \notin S_{z_{j+1}}$; then $w \in S_{z_j} \setminus S_{z_{j+1}}$ for the oriented edge $(z_j \to z_{j+1}) \in E(T)$. Hence
  $$S_{v_1} \setminus \bigcap_{v \in V(T)} S_v \subseteq \bigcup_{(x \to y) \in E(T)} (S_x \setminus S_y) \implies \left|\bigcap_{v \in V(T)} S_v\right| \ge |S_{v_1}| - \sum_{(x \to y) \in E(T)} |S_x \setminus S_y|.$$
- **Per-edge difference bound (using the SAFE upper bound $|S_x| \le \Delta - \deg_{G[U]}(x)$!):**  
  For any oriented edge $(x \to y) \in E(T)$, we have $xy \notin E(G[U])$, so $\deg_{G[U]}(x), \deg_{G[U]}(y) \le (2k - 1) - 2 = 2k - 3$. Combining $|S_x| \le \Delta - \deg_{G[U]}(x)$ with Step 5 gives
  $$\begin{aligned}
  |S_x \setminus S_y| = |S_x| - |S_x \cap S_y| &\le \bigl(\Delta - \deg_{G[U]}(x)\bigr) - \Bigl(\Delta - \max\!\bigl(e_x + \deg_{G[U]}(x),\; e_y + \deg_{G[U]}(y)\bigr) - (k - 2)\Bigr) \\
  &= \max\!\bigl(e_x,\; e_y + \deg_{G[U]}(y) - \deg_{G[U]}(x)\bigr) + (k - 2).
  \end{aligned}$$
  Since $e_x, e_y \le e \le s$, $\deg_{G[U]}(y) \le 2k - 3$, and $\deg_{G[U]}(x) \ge 0$:
  - Branch 1: $e_x + (k - 2) \le s + k - 2 \le s + 3k - 5$ (as $2k - 3 \ge 3$).
  - Branch 2: $e_y + \deg_{G[U]}(y) - \deg_{G[U]}(x) + (k - 2) \le s + (2k - 3) - 0 + (k - 2) = s + 3k - 5 =: C$.
  
  Hence $|S_x \setminus S_y| \le C = s + 3k - 5$ for every $(x \to y) \in E(T)$ (in fact $\le e + 3k - 5$).
- **Root size bound:** Since $|V(T)| = k \ge 3$, $v_1$ has at least one neighbor in $T$, so $\deg_{G[U]}(v_1) \le 2k - 3$, giving
  $$|S_{v_1}| \ge |N_H(v_1) \cap I| = \Delta - e_{v_1} - \deg_{G[U]}(v_1) \ge \Delta - s - (2k - 3).$$
- **Combined intersection bound:**
  $$\begin{aligned}
  \left|\bigcap_{v \in V(T)} S_v\right| &\ge \bigl(\Delta - s - (2k - 3)\bigr) - (k - 1)(s + 3k - 5) \\
  &= \Delta - ks - \bigl(2k - 3 + 3k^2 - 8k + 5\bigr) \\
  &= \Delta - ks - (3k^2 - 6k + 2).
  \end{aligned}$$
  Since $s \le \binom{2k - 1}{2} - 1 = (2k - 1)(k - 1) - 1$, whenever
  $$\Delta \ge k\bigl((2k - 1)(k - 1) - 1\bigr) + 3k^2 - 5k + 2 = 2k^3 - 5k + 2,$$
  we have $\left|\bigcap_{v \in V(T)} S_v\right| \ge k$. Picking $k$ distinct vertices $w_1, \dots, w_k \in \bigcap_{v \in V(T)} S_v \subseteq I$ (disjoint from $V(T) \subseteq U$) gives $K_{k, k} \subseteq G$, which contains $C_{2k}$ ($v_1 - w_1 - v_2 - w_2 - \dots - v_k - w_k - v_1$), contradiction!

Therefore, every connected component of $\overline{G[U]}$ has size at most $k - 1$.

---

### §1.7 Step 7: Ore's Hamiltonian-Connectedness Theorem Closes $C_{2k}$
Since every component of $\overline{G[U]}$ has size $\le k - 1$, every $x \in U$ has $\deg_{\overline{G[U]}}(x) \le k - 2$, hence
$$\deg_{G[U]}(x) = (2k - 2) - \deg_{\overline{G[U]}}(x) \ge (2k - 2) - (k - 2) = k.$$
Thus for every pair of distinct vertices $x, y \in U$,
$$\deg_{G[U]}(x) + \deg_{G[U]}(y) \ge 2k = |U| + 1.$$

**Self-contained Proof of Ore's Theorem (1963) for $n \ge 3$:**  
*Claim:* If $F$ is a simple graph on $n \ge 3$ vertices and non-adjacent $x, y \in V(F)$ satisfy $\deg_F(x) + \deg_F(y) \ge n + 1$, then for any distinct $u, v \in V(F)$, $F$ has a Hamiltonian $u$-$v$ path iff $F + xy$ does.  
*Proof:* Suppose $F + xy$ has a Hamiltonian $u$-$v$ path $P = w_1 w_2 \dots w_n$ ($w_1 = u, w_n = v$) using $xy$, say $w_i = x$ and $w_{i+1} = y$ ($1 \le i \le n - 1$). Note that if $\{x, y\} = \{u, v\}$, then $xy$ cannot lie in a Hamiltonian $u$-$v$ path of length $n - 1 \ge 2$ (as $u$ and $v$ have degree $1$ in $P$). Otherwise, define
$$A := \{j \in \{1, \dots, n - 1\} \setminus \{i\} : xw_j \in E(F)\}, \qquad B := \{j \in \{1, \dots, n - 1\} \setminus \{i\} : yw_{j+1} \in E(F)\}.$$
Since $x = w_i$ is not adjacent to $w_i$ or $w_{i+1} = y$, every neighbor of $x$ in $F$ except possibly $w_n$ lies in $\{w_j : j \in A\}$, so $|A| \ge \deg_F(x) - 1$. Similarly, every neighbor of $y$ in $F$ except possibly $w_1$ lies in $\{w_{j+1} : j \in B\}$, so $|B| \ge \deg_F(y) - 1$. Thus
$$|A| + |B| \ge \deg_F(x) + \deg_F(y) - 2 \ge (n + 1) - 2 = n - 1 > n - 2 = |\{1, \dots, n - 1\} \setminus \{i\}|.$$
By the pigeonhole principle, there exists $j \in A \cap B$. (Note $j \neq i - 1$ since $yw_i = yx \notin E(F)$, and $j \neq i + 1$ since $xw_{i+1} = xy \notin E(F)$.)
- If $1 \le j \le i - 2$: $w_1 \dots w_j - w_i - w_{i-1} - \dots - w_{j+1} - w_{i+1} - w_{i+2} - \dots - w_n$ is a Hamiltonian $u$-$v$ path in $F$.
- If $i + 2 \le j \le n - 1$: $w_1 \dots w_i - w_j - w_{j-1} - \dots - w_{i+1} - w_{j+1} - \dots - w_n$ is a Hamiltonian $u$-$v$ path in $F$.

Iteratively adding non-edges with degree sum $\ge n + 1$ reduces $G[U]$ to $K_n$ (which is Hamiltonian-connected for $n = 2k - 1 \ge 5$), so $G[U]$ is **Hamiltonian-connected**. $\blacksquare$

**Closing the $C_{2k}$ (explicitly verifying $|S_u \cap S_v| \ge 1$ — left implicit in §D.2):**  
Since $m_G \ge 1$, pick any non-edge $uv \notin E(G[U])$. By Hamiltonian-connectedness, $G[U]$ contains a Hamiltonian $u$-$v$ path $P$ of length $2k - 2$ (using all $2k - 1$ vertices of $U$). By Step 5,
$$|S_u \cap S_v| \ge \Delta - \max\!\bigl(e_u + \deg_{G[U]}(u),\; e_v + \deg_{G[U]}(v)\bigr) - (k - 2) \ge \Delta - s - (2k - 3) - (k - 2) = \Delta - s - (3k - 5).$$
Since $\Delta \ge ks + 3k^2 - 5k + 2$ and $k \ge 3$,
$$|S_u \cap S_v| \ge (k - 1)s + 3k^2 - 8k + 7 \ge 3(9) - 24 + 7 = 10 \ge 1.$$
(Even better: when every component of $\overline{G[U]}$ has size $\le k - 1$, $m_G$ is much smaller; at $k = 3$, $\overline{G[U]}$ is a matching of size $m_G \in \{1, 2\}$, so $e \le 1$, $\deg_{G[U]}(u) = \deg_{G[U]}(v) = 3$, and $|S_u \cap S_v| \ge \Delta - 4 - 1 = \Delta - 5 \ge 1$ for ALL $\Delta \ge 6$!)  
Picking any $w \in S_u \cap S_v \subseteq I$ (disjoint from $U = V(P)$) yields the cycle $P + v - w - u$ of length $(2k - 2) + 2 = 2k$ in $G$, contradicting $C_{2k}$-freeness. **Q.E.D.**

---

### §1.8 Complete Hand Verification of §D.3 ($k = 3$, $|U| = 5 \implies \Delta \ge 12$, Sole Bottleneck $K_4 \sqcup \{4\}$)
For $k = 3$, $|U| = 5$, let $d_x := \deg_{G[U]}(x)$, $\bar{d}_x := 4 - d_x = \deg_{\overline{G[U]}}(x)$, $f(x) := d_x + e_x$. Recall $e = \sum_{x \in U} e_x \le m_G - 1$ and $m_G \ge 1$. For any $P_3$ $a - c - b$ in $\overline{G[U]}$ (center $c$, leaves $a, b$), Step 6 with the **safe** bound $|S_c| \le \Delta - d_c$ gives
$$|S_a \cap S_b \cap S_c| \ge |S_c \cap S_a| + |S_c \cap S_b| - |S_c| \ge \Delta - \max(f(c), f(a)) - \max(f(c), f(b)) + d_c - 2.$$
*(Note: rooting the $P_3$ at leaf $a$ instead of center $c$ gives $|S_a| - (|S_a| - |S_a \cap S_c|) - (|S_c| - |S_c \cap S_b|) = |S_a \cap S_c| + |S_c \cap S_b| - |S_c|$, algebraically identical.)*  
Thus $K_{3, 3} \supseteq C_6$ is forced whenever $\Delta \ge R(c; a, b) := 5 + \max(f(c), f(a)) + \max(f(c), f(b)) - d_c$.

We classify **all 34** 5-vertex graphs $G[U]$ with $m_G \ge 1$ by $\Delta(\overline{G[U]}) \in \{1, 2, 3, 4\}$:

1. **$\Delta(\overline{G[U]}) = 1$** ($2$ graphs: $K_2 \sqcup 3K_1$, $2K_2 \sqcup K_1$): As proved in §1.7, $m_G \le 2$, $e \le 1$, Ore + $|S_u \cap S_v| \ge \Delta - 5 \ge 1$ refutes all cases for **$\Delta \ge 6$**.
2. **$\Delta(\overline{G[U]}) = 2$** ($8$ graphs: $P_3 \sqcup 2K_1$, $P_3 \sqcup K_2$, $C_3 \sqcup 2K_1$, $C_3 \sqcup K_2$, $P_4 \sqcup K_1$, $C_4 \sqcup K_1$, $P_5$, $C_5$):
   - $P_3 \sqcup 2K_1$ ($m_G=2, e \le 1$) and $P_3 \sqcup K_2$ ($m_G=3, e \le 2$): on $a-c-b$, $d_c = 2, d_a = d_b = 3$. If $e_c \le 1$, $f(c) \le f(a), f(b) \implies R(c; a, b) = 9 + e_a + e_b \le 11$; if $e_c = 2$, $e_a = e_b = 0 \implies f(c) = 4 \implies R = 5 + 4 + 4 - 2 = 11$.
   - $C_3 \sqcup 2K_1$ ($m_G=3, e \le 2$) and $C_3 \sqcup K_2$ ($m_G=4, e \le 3$): on $C_3$, $d = (2,2,2)$; picking $c$ with min $e_c$ gives $R = 7 + e_a + e_b \le 7 + 3 = 10$.
   - $P_4 \sqcup K_1$ ($m_G=3, e \le 2$): path $0-1-2-3$, WLOG $e_0 + e_1 \le 1$. If $e_0 + e_1 = 0$, $R(1; 0, 2) = 3 + 3 + (2 + e_2) \le 10$; if $e_0 + e_1 = 1$, $e_2 \le 1$ so $R(1; 0, 2) \le 3 + 4 + 3 = 10$.
   - $C_4 \sqcup K_1$ ($m_G=4, e \le 3$) and $C_5$ ($m_G=5, e \le 4$): some $c$ in the cycle has $e_c = 0$, giving $R(c; a, b) = 7 + e_a + e_b \le 11$ (at most $10$ for $C_4$, at most $9$ for $C_5$ by choosing the better $e_c = 0$).
   - $P_5$ ($m_G=4, e \le 3$): path $0-1-2-3-4$, WLOG $e_0 + e_1 \le e_3 + e_4$, so $e_0 + e_1 \le 1$. If $e_0 + e_1 = 0$, $R(1; 0, 2) = 8 + e_2 \le 11$; if $e_0 + e_1 = 1$, $e_3 + e_4 \ge 1 \implies e_2 \le 1 \implies R(1; 0, 2) \le 3 + 4 + 3 = 10$.  
   **Every graph with $\Delta(\overline{G[U]}) = 2$ has $\min R \le 11$.**
3. **$\Delta(\overline{G[U]}) = 3$:** Pick $c$ with $\bar{d}_c = 3$ ($d_c = 1$), $N_{\overline{G}}(c) = \{0, 1, 2\}$, non-neighbor $3$. Let $r_{\mathrm{in}}$ (resp. $r_{\mathrm{cross}}$) be the number of edges of $\overline{G[U]}$ inside $\{0,1,2\}$ (resp. between $\{0,1,2\}$ and $3$), $r = r_{\mathrm{in}} + r_{\mathrm{cross}} \le 4$ (as $2r_{\mathrm{in}} + r_{\mathrm{cross}} \le 6$ and $r_{\mathrm{cross}} \le 3$), $m_G = 3 + r$, $e \le 2 + r$. Every vertex has $d_x \ge 1$. Since $\sum_{i=0}^2 d_i = 9 - 2r_{\mathrm{in}} - r_{\mathrm{cross}}$,
   $$\sum_{i=0}^2 f(i) = (9 - 2r_{\mathrm{in}} - r_{\mathrm{cross}}) + (e - e_c - e_3) \le 11 - r_{\mathrm{in}} - e_c - e_3.$$
   Sort $f_1 \le f_2 \le f_3$ for $\{0, 1, 2\}$ ($f_1 \ge 1$):
   - If $1 + e_c \le f_1$: $f_1 + f_2 \le \lfloor \frac{2}{3}(11) \rfloor = 7 \implies R(c; a, b) = 4 + f_1 + f_2 \le 11$.
   - If $f_1 < 1 + e_c \le f_2$: $2f_2 \le (11 - e_c) - f_1 \le 10 - e_c$. This forces $e_c \le 2$ (else $f_2 \le 3 < 4 \le 1 + e_c$), so $R(c; a, b) = 5 + e_c + f_2 \le 10 + e_c/2 \le 11$.
   - If $1 + e_c > f_2$: $R(c; a, b) = 6 + 2e_c \le 10$ if $e_c \le 2$. If $e_c \ge 3$, then $r \ge e_c - 2 \ge 1$ and $e' := \sum_{i=0}^3 e_i \le 2 + r - e_c \le r - 1$. Exhausting $r \in \{1, 2, 3, 4\}$ on $F := \overline{G[U]} - c$:
     - $r = 1$ ($e_c = 3, e' = 0$): edge $uv$ with $u \in \{0,1,2\}$ ($d_u = 2, d_v \le 3$) gives $R(u; c, v) \le 3 + 4 + 3 = 10$.
     - $r = 2$ ($e_c \in \{3,4\}, e' \le 4 - e_c \le 1$): if $F = P_3$ $(u; a, b)$, then $R(u; a, b) \le 10$ (checked for both $u \in \{0,1,2\}$ and $u = 3$); if $F = 2K_2$ ($0-1, 2-3$), WLOG $e_0 = 0$ and $R(0; c, 1) = 6 + e_c + e_1 \le 10$.
     - $r = 3$ ($e' \le 2$): $F \in \{K_3 \sqcup K_1, K_{1,3} \text{ (center } 3), P_4\}$; each contains a $P_3$ inside $\{0,1,2,3\}$ with $R \le 10$.
     - $r = 4$ ($e' \le 3$): degree cap $\bar{d}_i \le 3$ forces $F \in \{C_4, \text{paw}\}$ with $d$-vectors $(1,1,1,2)$ and $(1,1,2,1)$; in $C_4$ pick a vertex with $e_u = 0$ ($R \le 10$); in paw pick min-$e$ in the $K_3$ ($R \le 9$).  
   **Every graph with $\Delta(\overline{G[U]}) = 3$ has $\min R \le 11$.**
4. **$\Delta(\overline{G[U]}) = 4$:** Let $\bar{d}_4 = 4$ ($d_4 = 0$) and $F := \overline{G[U]} - 4$ with $r = |E(F)| \in \{0, \dots, 6\}$, $m_G = 4 + r$, $e \le 3 + r$.
   - **$r = 0$ ($G[U] = K_4 \sqcup \{4\}$, $m_G = 4, e \le 3$):** Sort $e_a \le e_b \le e_c \le e_d$ on $\{0,1,2,3\}$. Then $e_a = 0$, $e_b \le 1$, and $e_4 \le 3 \implies f(4) \le 3 = f(a) \le f(b) \le 4$, so $R(4; a, b) = 5 + 3 + (3 + e_b) \le \mathbf{12}$, with equality **iff** $e = (0, 1, 1, 1, 0)$ (up to permutation on $\{0..3\}$). This is the **sole** configuration surviving $\Delta = 11$ under pure Step 6!
   - **$r \ge 1$:** $\sum_{i=0}^3 f(i) = 12 - 2r + (e - e_4) \le 15 - r - e_4 \le 14 - e_4$. Sort $f_1 \le f_2 \le f_3 \le f_4$:
     - If $e_4 \le f_1$: $f_1 + f_2 \le 6$ (if $f_1 + f_2 \ge 7$ then $f_2 \ge 4 \implies f_3, f_4 \ge 4 \implies \sum f_i \ge 15 > 14$), so $R(4; a, b) = 5 + f_1 + f_2 \le 11$.
     - If $f_1 < e_4 \le f_2$: $3f_2 + e_4 \le 14$ and $e_4 \le f_2 \implies e_4 \le 3$; checking $e_4 = 1, 2, 3$ gives $f_2 \le 4, 4, 3$ and $R = 5 + e_4 + f_2 \le 10, 11, 11$.
     - If $e_4 > f_2$: $R(4; a, b) = 5 + 2e_4 \le 11$ if $e_4 \le 3$. If $e_4 \ge 4$, then $e' := \sum_{i=0}^3 e_i \le 3 + r - e_4 \le r - 1$:
       - $r = 1$ ($e_4 = 4, e' = 0$): $R(0; 4, 1) = 5 + 4 + 2 - 2 = 9$.
       - $r = 2$ ($e_4 \le 5, e' \le 1$): $F = P_3 \implies R \le 9$; $F = 2K_2 \implies$ WLOG $e_0 = e_1 = 0 \implies R(0; 4, 1) = 5 + e_4 \le 10$.
       - $r = 3$ ($e' \le 2$): $F \in \{K_3 \sqcup K_1, K_{1,3}, P_4\} \implies R \le 8, 10, 9$.
       - $r = 4$ ($e' \le 3$): $F = C_4 \implies$ pick $e_c = 0 \implies R \le 9$; $F = \text{paw} \implies$ min-$f$ in triangle gives $R \le 10$.
       - $r = 5$ ($F = K_4 - e, e' \le 4$): pick $v \in \{2, 3\}$ with smaller $e_v \le 2$; on triangle $\{0,1,v\}$, $\sum f \le 5 \implies$ sum of two largest $\le 5 \implies R \le 10$.
       - $r = 6$ ($\overline{G[U]} = K_5, e \le 9$): sort $e_0 \le \dots \le e_4$; $e_1 + e_2 \le 4$ (if $e_1 + e_2 \ge 5$, then $e_2 \ge 3 \implies e_2 + e_3 + e_4 \ge 9 \implies e_1 = 0$, contradiction), so $R(0; 1, 2) = 5 + e_1 + e_2 \le 9$.

**Conclusion of §1.8:** Under the pure Sketch (Steps 5–7), **every** $k = 3, |U| = 5$ configuration is refuted for all **$\Delta \ge 12$**, and the **unique** $\Delta = 11$ survivor is $G[U] = K_4 \sqcup \{4\}$ with $e = (0, 1, 1, 1, 0)$ (exact match to §D.3!).

---

### §1.9 Tightening $k = 3$ Completely by Hand to $\Delta_0(3) = 11$
Three self-contained 3–5 line additions lower the hand-proved $k = 3$ threshold from $13$ to **$\Delta_0(3) = 11$**:

1. **Refining $G[U] = K_4 \sqcup \{4\}$ from $\Delta \ge 12$ down to $\Delta \ge 6$ ($P_3$-in-$K_4$ cycle):**  
   In $K_4 \sqcup \{4\}$, let $a, b \in \{0,1,2,3\}$ have the two smallest values $e_a \le e_b$. Since $e \le 3$, $e_a = 0, e_b \le 1, e_4 \le 3$, so by Step 5, $|S_4 \cap S_a| \ge \Delta - 4$ and $|S_4 \cap S_b| \ge \Delta - 5$. For all **$\Delta \ge 6$**, $|S_4 \cap S_a| \ge 2$ and $|S_4 \cap S_b| \ge 1$. Pick $y \in S_4 \cap S_b$, then $x \in (S_4 \cap S_a) \setminus \{y\}$, and any $w \in \{0,1,2,3\} \setminus \{a, b\}$. Then $4 - x - a - w - b - y - 4$ is a $C_6$ in $G$. *(Tighter than §D.3's $\Delta \ge 7$ by picking $y$ first!)*  
   Combined with §1.8, **all $|U| = 5$ cases are refuted for all $\Delta \ge 11$**.

2. **Refining $|U| \le 3$ from $\Delta \ge 13$ down to $\Delta \ge 10$ (3-line Kővári–Sós–Turán for $K_{3,3} \supseteq C_6$):**  
   In any $K_{3,3}$-free graph $F$ on $n$ vertices with $m$ edges, every triple of vertices has $\le 2$ common neighbors, so $\sum_{v \in V(F)} \binom{\deg_F(v)}{3} \le 2\binom{n}{3}$. By discrete convexity of $d \mapsto \binom{d}{3}$ on $\mathbb{Z}_{\ge 0}$, the LHS is minimized when degrees are balanced in $\{\lfloor 2m/n \rfloor, \lceil 2m/n \rceil\}$:
   - $n = 7$: $2\binom{7}{3} = 70$. At $m = 18$ ($2m = 36 = 6\cdot 5 + 6$), LHS $\ge 6\binom{5}{3} + \binom{6}{3} = 80 > 70 \implies m \le 17$.
   - $n = 9$: $2\binom{9}{3} = 168$. At $m = 27$ ($2m = 54 = 9\cdot 6$), LHS $\ge 9\binom{6}{3} = 180 > 168 \implies m \le 26$.
   - $n = 11$: $2\binom{11}{3} = 330$. At $m = 37$ ($2m = 74 = 8\cdot 7 + 3\cdot 6$), LHS $\ge 8\binom{7}{3} + 3\binom{6}{3} = 340 > 330 \implies m \le 36$.
   
   Since $h(t) = (0, 3, 10, 17, 26, 36)$ for $t = 0,1,2,3,4,5$ satisfies $\sum h(t_C) \le h(\sum t_C)$ across all integer partitions of $d \le 5$, $|E(H - U)| \le h(5 - |U|)$ yields:
   - $|U| = 3$: $3\Delta + 10 \le 5\Delta - 10 \iff \Delta \ge 10$;
   - $|U| = 2$: $2\Delta + 17 \le 5\Delta - 10 \iff \Delta \ge 9$;
   - $|U| = 1$: $1\Delta + 26 \le 5\Delta - 10 \iff \Delta \ge 9$;
   - $|U| = 0$: $36 \le 5\Delta - 10 \iff \Delta \ge 10$.

3. **Refining $|U| = 4$ from $\Delta \ge 13$ down to $\Delta \ge 11$:**  
   When $|U| = 4$, $d = 1$, so $H - U$ has at most one non-trivial component $C_0$ ($|V(C_0)| \in \{2, 3\}$, $|E(C_0)| \le 3$), and $I_0 := V(H) \setminus (U \cup V(C_0))$ is independent in $H$. Writing $s_x = \Delta - \deg_H(x) = \deg_{G[U]\setminus H[U]}(x) + e_x$ for $x \in U$, we have $|E(H[U])| + s = |E(G[U])| + m_{\mathrm{ex}} + e$, so
   $$|E(H)| = 4\Delta - |E(G[U])| - m_{\mathrm{ex}} - e + |E(C_0)| \ge 5\Delta - 9 \iff |E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) \le 12 - \Delta.$$
   For $\Delta \ge 11$, the RHS is $\le 1$, so $|E(G[U])| + e \le 1$. Set $c_x := |N_G(x) \cap V(C_0)| \le 3$ and $S_x^0 := N_G(x) \cap I_0$. Step 5 applies verbatim with $I_0$ in place of $I$ to every non-edge $uv \notin E(G[U])$, giving $|S_u^0 \cap S_v^0| \ge \min(|N_H(u) \cap I_0|, |N_H(v) \cap I_0|) - 1$ where $|N_H(x) \cap I_0| \ge \Delta - \deg_{G[U]}(x) - c_x - e_x$ and $|S_x^0| \le \Delta - \deg_{G[U]}(x) - c_x$:
   - *Subcase A ($|E(G[U])| = 0, e \le 1$):* Pick 3 vertices $u_1, u_2, u_3 \in U$ with $e_{u_i} = 0$, ordered $c_{u_1} \le c_{u_2} \le c_{u_3} \le 3$. Centering at $u_3$ gives
     $$|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge (\Delta - c_{u_3} - 1) + (\Delta - c_{u_3} - 1) - (\Delta - c_{u_3}) = \Delta - c_{u_3} - 2 \ge \Delta - 5 \ge 3$$
     for all $\Delta \ge 8$, giving $K_{3, 3} \supseteq C_6$.
   - *Subcase B ($|E(G[U])| = 1, e = 0$):* Pick $u_1, u_2 \in U$ of degree $0$ in $G[U]$ and $u_3 \in U$ of degree $1$ in $G[U]$; $\{u_1, u_2, u_3\}$ is independent in $G[U]$ with $e_{u_i} = 0$. Centering at $u_3$ (with $|S_{u_3}^0| \le \Delta - 1 - c_{u_3}$):
     - If $c_{u_3} + 1 \ge \max(c_{u_1}, c_{u_2})$: $|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge 2(\Delta - 1 - c_{u_3} - 1) - (\Delta - 1 - c_{u_3}) = \Delta - c_{u_3} - 3 \ge \Delta - 6 \ge 3$ for $\Delta \ge 9$.
     - Otherwise WLOG $c_{u_1} > c_{u_3} + 1$ (so $c_{u_3} \le 1$, $c_{u_1} \le 3$, $\max(c_{u_3} + 1, c_{u_2}) \le 3$):
       $$|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge (\Delta - c_{u_1} - 1) + (\Delta - \max(c_{u_3} + 1, c_{u_2}) - 1) - (\Delta - 1 - c_{u_3}) \ge \Delta - 7 + c_{u_3} \ge \Delta - 7 \ge 3$$
       for all $\Delta \ge 10$, giving $K_{3, 3} \supseteq C_6$.

Hence **$\Delta_0(3) = 11$** is proved completely by hand!

---

## §2. Adversarial Attack: Attempts to Break Individual Steps & Targeted $k = 3$ Searches ($\Delta \in 6..14$)

### §2.1 Adversarial Attacks on Individual Steps (Non-Induced $H$, Extra $G$-Edges, Edge Cases)

We explicitly attempted to break every step of the sketch by crafting adversarial configurations:

1. **Attack on Step 4–6 via non-$H$ $G$-edges between $U$ and $I$ ($r_x^I > 0$):**
   - *Attempt:* Let $G[U]$ have a non-edge $uv$, and add extra $G$-edges from $x \in U$ to $I$ that are **not** in $H$ ($r_x^I > 0$). Then $|S_x| = |N_G(x) \cap I| = |N_H(x) \cap I| + r_x^I$ can strictly exceed $|N_H(x) \cap I| = \Delta - \deg_{G[U]}(x) - e_x$, reaching up to $\Delta - \deg_{G[U]}(x)$.
   - *Counterexample to the **unsafe** variant of Step 6 / Probe D:* Take $k = 3$, $\overline{G[U]} = P_3 \sqcup K_2$ ($m_G = 3$, center $4$ with $d_4 = 2$, leaves $0, 1$ with $d_0 = d_1 = 3$), $m_{\mathrm{ex}} = 0$, $s = e = (0, 0, 0, 0, 2)$ with $r_4^I = 2$ (so $\deg_G(4) = \Delta$, $|S_4| = \Delta - 2$, $|N_H(4) \cap I| = \Delta - 4$).
     - If one **falsely** assumed $|S_4| = |N_H(4) \cap I| = \Delta - 4$, one would compute $|S_4 \cap S_0 \cap S_1| \ge 2(\Delta - 5) - (\Delta - 4) = \Delta - 6 \ge 3 \iff \Delta \ge 9$.
     - Under the **true** size $|S_4| = \Delta - 2$, the bound is $2(\Delta - 5) - (\Delta - 2) = \Delta - 8 \ge 3 \iff \Delta \ge 11$ — a genuine $+2$ gap!
   - *Does this break §D.2 or §D.3?* **NO!** §D.2 Step 5–6 already uses the safe upper bound $|S_x| \le \Delta - \deg_{G[U]}(x)$ (explicitly written on line 245 of `NEXT_STRC6.md`), and our exact hand verification (§1.8) proves that even under the safe bound across all 34 graphs, $\Delta \ge 12$ still refutes every configuration (with $K_4 \sqcup \{4\}$ still the unique bottleneck at $\Delta = 11$).

2. **Attack on Step 5 via non-$H$ $G$-edges between $U$ and $I$ ($A, B$ definition):**
   - *Attempt:* If Step 5 had defined $A' = (N_H(u) \cap I) \setminus N_H(v)$ and $B' = (N_H(v) \cap I) \setminus N_H(u)$, then adding a single non-$H$ edge $va \in E_G(U, I) \setminus E_H(U, I)$ would satisfy strong-cliquehood between $ua$ and $vb$ **without** forcing $ab \in E(G)$, breaking the complete bipartite $K_{|A'|, |B'|}$ claim!
   - *Outcome:* §D.2 line 243 carefully subtracts $N_G(v)$ and $N_G(u)$ (not $N_H$), so $va, ub \notin E(G)$ is guaranteed. **Attack repelled.**

3. **Attack on Step 4 via non-induced $H[U] \subsetneq G[U]$ ($m_{\mathrm{ex}} > 0$):**
   - *Attempt:* Add extra $G$-edges inside $U$ that are omitted from $H$ to bridge $E_H(U, I)$ edges without paying $|E(H[U])|$ in the inclusion-exclusion formula $|E(H)| = \sum_{x \in U} \deg_H(x) - |E(H[U])|$.
   - *Outcome:* Each extra edge in $G[U] \setminus H[U]$ adds $+1$ to $m_{\mathrm{ex}}$ (helping $|E(H)|$ by $+1$) **but** consumes $1$ unit of degree at **both** endpoints, adding $+2$ to $s = 2m_{\mathrm{ex}} + e$! Net effect on $|E(H)|$: $+1 - 2 = -1$ (strictly worse: $|E(H)| = (2k-1)\Delta - \binom{2k-1}{2} + m_G - m_{\mathrm{ex}} - e$). Moreover, $s_x + \deg_{H[U]}(x) = e_x + \deg_{G[U]}(x)$ is invariant under moving edges between $H[U]$ and $G[U] \setminus H[U]$. **Attack completely repelled.**

4. **Attack on Step 4–7 via $G$-edges inside $I$ ($I$ independent in $H$, not in $G$):**
   - *Attempt:* Put arbitrary edges inside $G[I]$ (such as sibling leaf matchings, or bipartite bridges between leaves of non-adjacent vertices in $U$, as in the $\Delta = 3, \omega'_2 = 8$ non-$2K_2$-free witness).
   - *Outcome:* $E(G[I])$ neither touches $U$ (leaving $\deg_G(x)$ for $x \in U$ and $|S_x|$ unchanged) nor breaks any $C_{2k}$ subgraph constructed in Steps 5–7 (since "$C_{2k}$-free" forbids non-induced $C_{2k}$ subgraphs). In fact, Step 5 *forces* $G$-edges inside $I$ between $A$ and $B$ and uses them to build $C_{2k}$. **Attack repelled.**

5. **Attack on "max strong clique $H$" vs arbitrary strong clique & $H$ edge-induced vs vertex-induced:**
   - *Attempt:* Construct a $C_6$-free graph where the maximum strong clique $S$ has $H = G[S]$ strictly non-induced in $G[V(S)]$ — e.g., **Hairy $K_5$ + sibling leaf matchings** (on each core vertex $i \in \{0..4\}$, pair its $\Delta - 4$ pendant leaves into $\lfloor(\Delta - 4)/2\rfloor$ disjoint edges inside $I$).
     - Check $C_6$-freeness: Every block outside $K_5$ is a triangle ($K_3$ on core vertex $i$ + paired sibling leaves), so no cycle of length $\ge 6$ can exist!
     - Check $\Delta(G) \le \Delta$: Core vertices have degree $4 + (\Delta - 4) = \Delta$; leaf vertices have degree $2 \le \Delta$.
     - Check non-induced $H$: The $5\Delta - 10$ edges of Hairy $K_5$ remain a strong clique, while every sibling leaf edge is at $L(G)$-distance $3$ from leaves of any other core vertex $j \neq i$, so no sibling edge can join $S$ (and picking sibling edges loses all leaves of the other 4 core vertices). Thus $H = G[S] \subsetneq G[V(S)]$ is strictly non-induced, yet $|E(H)| = 5\Delta - 10$ still obeys the bound!
   - *Outcome:* Because §§1.0–1.7 treat $H = G[S]$ strictly as the *edge-induced* subgraph and never assume $E(H) = E(G[V(H)])$ or maximality of $S$, non-induced structure causes **zero** failure.

6. **Attack on CCKP Lemma 4.3 (`Main_2020_3_22.tex`):**
   - *Found genuine defects in the preprint text:* (i) Line 642 fails to exclude $x'$ from $W(x)$; (ii) Lines 607, 665, 688, 723, 765, 780 omit the $v - v' + Q'$ justification when $v$ has no neighbors outside $\{v, v'\}$; (iii) Lines 685–686 invoke a false "by symmetry" and skip using $r'x \notin E(G)$ + maximality of $W(x)$ to place $r \in W(x)$; (iv) Claim 4.4 must be quantified over all valid maximum $W(v)$ (plus line 748 typo "$|M'| \ge 5$").
   - *Outcome:* All 4 are genuine proof gaps/typos in the preprint, and all 4 repair cleanly (§1.1). No counterexample to Lemma 4.3 itself exists.

---

### §2.2 Targeted $k = 3$ Searches & Constructions for $\Delta \in \{6, \dots, 14\}$

**Important execution-gate disclosure:** Three self-contained Python verification and search scripts were written in `/tmp/d2b/`:
- `/tmp/d2b/audit_d3_and_general_k.py` (exact 34-graph enumeration for $k=3, |U|=5$, comparing safe vs unsafe bounds and explicit $(G[U], H[U], s)$ enumeration),
- `/tmp/d2b/attack_step_counterexamples.py` (stress-testing CCKP Obs. 4.1, Lemma 4.2, Lemma 4.3 at $2m=6, 8$, plus exact $\mathrm{ex}(n, C_6)$),
- `/tmp/d2b/search_k3_delta6_14.py` (structured constructions + randomized 5-vertex-cover local search allowing non-induced $H$, extra $G$-edges in $U$, $U$-$I$, and $I$ for $\Delta \in 6..14$).

Per the brief's rules, these scripts were submitted strictly via `/workspace/research/STRC6/run_low_d5.sh 100` (and **never** executed bypassing `run_low_d5.sh`). Throughout this session (11:37–11:47 PST), the box-wide `sched/memacct.py` gate returned `rc=75` (`MemAvailable ≈ 2856–2923 MB` vs `reserved_headroom ≈ 4222 MB`, `effective_free ≈ -1340 MB`, vs `need+1500 = 1600 MB`), blocking all `run_low_d5.sh` jobs on the box (including unrelated Lean jobs). Accordingly, **no Python empirical local-search runs completed**; every numerical entry below is **exact analytical** (proved by hand), and the three scripts remain ready in `/tmp/d2b/` for execution once box memory headroom recovers.

#### Exact Analytical Comparison of Candidate Families at $k = 3$, $\Delta \in 6..14$

| $\Delta$ | Bound $5\Delta - 10$ | Hairy $K_5$ ($5\Delta - 10$) | Hairy $K_5$ + sibling matchings (non-induced $H$) | $G_3^{(t)}$ ($4\Delta - 5$) | Max $C_6$-free bipartite ($3\Delta - 2$) | Max $C_6$-free $C_5$-blowup ($2\Delta + 1$) | Best $K_5 - e$ + leaf-bridge / twins | Best found vs $5\Delta - 10$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **6** | **20** | 20 | 20 ($|E(G)|=25$) | 19 | 16 | 13 | $\le 19$ | **20** ($0$) |
| **7** | **25** | 25 | 25 ($|E(G)|=30$) | 23 | 19 | 15 | $\le 24$ | **25** ($0$) |
| **8** | **30** | 30 | 30 ($|E(G)|=40$) | 27 | 22 | 17 | $\le 29$ | **30** ($0$) |
| **9** | **35** | 35 | 35 ($|E(G)|=45$) | 31 | 25 | 19 | $\le 34$ | **35** ($0$) |
| **10** | **40** | 40 | 40 ($|E(G)|=55$) | 35 | 28 | 21 | $\le 39$ | **40** ($0$) |
| **11** | **45** | 45 | 45 ($|E(G)|=60$) | 39 | 31 | 23 | $\le 44$ | **45** ($0$, **PROVED $\le 45$**) |
| **12** | **50** | 50 | 50 ($|E(G)|=70$) | 43 | 34 | 25 | $\le 49$ | **50** ($0$, **PROVED $\le 50$**) |
| **13** | **55** | 55 | 55 ($|E(G)|=75$) | 47 | 37 | 27 | $\le 54$ | **55** ($0$, **PROVED $\le 55$**) |
| **14** | **60** | 60 | 60 ($|E(G)|=85$) | 51 | 40 | 29 | $\le 59$ | **60** ($0$, **PROVED $\le 60$**) |

**Analytical justifications for each column:**
1. **Hairy $K_5$:** $K_5$ + $\Delta - 4$ pendant leaves per vertex: $C_6$-free (blocks are $K_5$ and $K_2$), $\Delta(G) = \Delta$, all $10 + 5(\Delta - 4) = 5\Delta - 10$ edges pairwise at $L(G)$-distance $\le 2$.
2. **Hairy $K_5$ + sibling leaf matchings:** Adding $\lfloor(\Delta - 4)/2\rfloor$ disjoint edges among leaves of each core vertex creates only $K_3$ blocks outside $K_5$ (remains $C_6$-free, $\Delta(G) = \Delta$, $|E(G)| = 5\Delta - 10 + 5\lfloor(\Delta - 4)/2\rfloor$), and $\omega'_2(G) = 5\Delta - 10$ (any sibling edge has $L(G)$-distance $3$ from all leaves of the other 4 core vertices).
3. **$G_3^{(t)}$ ($t = \Delta - 4$):** $K_4 - uv$ with $2 + t = \Delta - 2$ degree-2 twins on $\{u, v\}$ and $1 + t = \Delta - 3$ leaves on each of $w_1, w_2$: $C_6$-free, $\Delta(G) = \Delta$, $|E| = \omega'_2 = 5 + 2(\Delta - 2) + 2(\Delta - 3) = 4\Delta - 5$.
4. **Max $C_6$-free bipartite / $K_{5, \Delta}$-like:** By CCKP Theorem 1.3, every $C_6$-free bipartite graph has $\omega'_2(G) \le 3\Delta - 2$, attained by $K_{2, \Delta - 1}$ + 1 leaf? (Precisely: $K_{2, \Delta}$ has $2\Delta$ edges, or attach $\Delta - 2$ pendant leaves to one degree-2 vertex of $K_{2, \Delta}$: $2\Delta + (\Delta - 2) = 3\Delta - 2$.) Any $K_{3, 3}$ subgraph contains $C_6$, so $K_{5, \Delta}$-like bipartite graphs cannot exceed $3\Delta - 2$.
5. **Max $C_6$-free $C_5$-blowup:** Blowing up $C_5$ with part sizes $(a_0, a_1, a_2, a_3, a_4) \ge (1,1,1,1,1)$ contains $C_6$ whenever two adjacent parts both have size $\ge 2$ ($x_0 - y_1 - z_2 - w_3 - z_2' - y_1' - x_0$ is $C_6$!). Hence at most two non-adjacent parts have size $\ge 2$, say $(p, 1, q, 1, 1)$ with $p + q \le \Delta$ (degree of the middle singleton), giving $|E| = 2(p + q) + 1 \le 2\Delta + 1$.
6. **$K_5 - e$ ($G[U]$ with $m_G = 1$) + twins/leaf-bridges:** If $u, v$ (the non-edge) share even 1 common neighbor $x \in I$, $u - x - v - w_1 - w_2 - w_3 - u$ is a $C_6$! Hence $S_u \cap S_v = \emptyset$. By Step 5, $|A| \le 1$ or $|B| \le 1$, so WLOG $|N_H(u) \cap I| \le 1$, giving $\deg_H(u) \le 3 + 1 = 4 \implies s_u \ge \Delta - 4$, so $|E(H)| \le 5\Delta - 10 + 1 - (\Delta - 4) = 4\Delta - 5 < 5\Delta - 10$ for all $\Delta \ge 6$! (Even if $u$ gets 1 leaf bridged to all $\Delta - 3$ leaves of $v$, $s_u = \Delta - 4$ still caps $|E(H)| \le 4\Delta - 5$!)
7. **Other 5-vertex cover graphs with $m_G \ge 1$ at $\Delta \in 6..10$:** For $G[U] = K_5 - 2K_2$ ($m_G = 2$), Ore + Step 5 already refutes $|E(H)| > 5\Delta - 10$ for **all $\Delta \ge 6$** (§1.8 Case 1)! For $G[U] = K_4 \sqcup \{4\}$ ($m_G = 4$), $P_3$-in-$K_4$ refutes $|E(H)| > 5\Delta - 10$ for **all $\Delta \ge 6$** (§1.9(1))! Thus no counterexample exists for $\Delta \ge 11$, and any hypothetical counterexample at $\Delta \in \{6, 7, 8, 9, 10\}$ would have to be a sparser 5-vertex cover (e.g. $m_G \ge 3$ with $\Delta(\overline{G[U]}) \in \{2, 3, 4\}$) or $|U| \le 4$ (with $|U| \le 4$ already severely constrained for $\Delta \in \{8, 9, 10\}$).

---

## §3. Independent Verdicts

### Per-Step Verdicts

| Step | Component | Verdict | Notes |
|---|---|---|---|
| **Setup** | $H = G[S]$ edge-induced vs vertex-induced; non-maximum $S$ | **VERIFIED** | Must specify $H$ is *edge*-induced; maximality of $S$ is not needed. |
| **Step 1** | $\mu(H) \le 2k - 1$ via CCKP Lemma 4.3 | **VERIFIED** *(with 4 minor repairs to preprint proof)* | Theorem statement of CCKP Lemma 4.3 is true; `Main_2020_3_22.tex` has 4 minor fixable bugs (line 642 $x' \notin W(x)$, omitted $v - v' + Q'$ case, line 685–686 "by symmetry" + $r \in W(x)$ maximality, Claim 4.4 quantifier + line 748 typo). All repaired in §1.1. |
| **Step 2** | Tutte–Berge + superadditivity of $\binom{2t+1}{2}$ | **VERIFIED** | Exact; $f(t) = 2t^2 + t$ satisfies $f(0) = 0$ and $f(a) + f(b) \le f(a + b)$. |
| **Step 3** | Case $|U| \le 2k - 2 \implies \Delta \ge \max(2k^2 - 3k + 4, 5k - 2)$ | **VERIFIED** | Exact convexity of $g(d) = 2d + 1 + (2k-1)(k-1)/d$; gives $\Delta \ge 13$ at $k = 3$. |
| **Step 4** | Case $|U| = 2k - 1$ slack accounting ($s, m_G, m_{\mathrm{ex}}, e$) | **VERIFIED** | Exact with all 4 types of extra $G$-edges; $m_{\mathrm{ex}} > 0$ strictly hurts $|E(H)|$. |
| **Step 5** | Bipartite $C_{2k} \implies |S_u \cap S_v| \ge \Delta - \max(e_u + d_u, e_v + d_v) - (k - 2)$ | **VERIFIED** | Subtracting $N_G$ (not $N_H$) is crucial and correct; requires $k \ge 3$. |
| **Step 6** | $k$-vertex tree $T \subseteq \overline{G[U]}$ union bound $\implies K_{k,k} \supseteq C_{2k}$ | **VERIFIED** | Safe bound $|S_x| \le \Delta - \deg_{G[U]}(x)$ is essential (handles $r_x^I > 0$) and already used in §D.2; closed-form $\Delta \ge 2k^3 - 5k + 2$ ($41, 110, 227, 404$ for $k = 3, 4, 5, 6$) is exact. |
| **Step 7** | Ore (1963) Hamiltonian-connectedness closes $C_{2k}$ | **VERIFIED** | 10-line self-contained $(n+1)$-closure proof verified; sketch omits explicit verification of $|S_u \cap S_v| \ge 1$, which holds trivially (margin $\ge 10$ at $\Delta_0^{\mathrm{crude}}(k)$, and $\Delta \ge 6$ at $k = 3$). |
| **§D.3** | Exact $k = 3$ thresholds ($|U|=5 \to 12$, combined $\to 13$) | **VERIFIED** | Independently proved 100% by hand across all 34 5-vertex graphs under the safe $|S_x|$ bound (§1.8); sole $\Delta = 11$ bottleneck is indeed $K_4 \sqcup \{4\}$ with $e = (0, 1, 1, 1, 0)$. |

### Overall Independent Verdict (prior to reading `D2_AUDIT.md`)
- **Overall Assessment:** **SOUND.** The Direction D proof sketch (§D.2–D.3) is mathematically sound and genuinely proves the repaired CvBKP/CCKP conjecture for all $k \ge 3$ and all $\Delta \ge 2k^3 - 5k + 2$ (and $\Delta \ge 13$ at $k = 3$ out-of-the-box). The only caveats for formalization are repairing the 4 minor typos/omissions in the external CCKP 2020 preprint proof of Lemma 4.3 (§1.1), keeping the edge-induced vs vertex-induced distinction and the safe $|S_x| \le \Delta - \deg_{G[U]}(x)$ bound explicit, and writing out the 1-line check $|S_u \cap S_v| \ge 1$ in Step 7.
- **Smallest $\Delta_0(3)$ rigorously justified (100% by hand):** **$\Delta_0(3) = 11$** (leaving only the 5 finite degrees $\Delta \in \{6, 7, 8, 9, 10\}$ open for $C_6$-free graphs!), obtained by combining:
  - $|U| \le 3 \implies \Delta \ge 10$ (3-line KST $K_{3,3}$-freeness, §1.9(2)),
  - $|U| = 4 \implies \Delta \ge 11$ (5-line $K_{3,3}$ in $I_0$, §1.9(3)),
  - $|U| = 5 \implies \Delta \ge 11$ (exact 34-graph hand proof §1.8 + 3-line $P_3$-in-$K_4$ cycle for $K_4 \sqcup \{4\}$ valid for $\Delta \ge 6$, §1.9(1)).
  *(Without the three refinements in §1.9, the unmodified Step 3 + §1.8 gives $\Delta_0(3) = 13$, and the crude closed-form Step 6 gives $\Delta_0^{\mathrm{crude}}(3) = 41$.)*

---

## §4. Point-by-Point Comparison with `D2_AUDIT.md` (Written Strictly After §§1–3)

After writing §§1–3 above, we opened and read [D2_AUDIT.md](file:///workspace/research/STRC6/D2_AUDIT.md) in full. The two independent audits show remarkable convergence on every core finding, with a few minor points of sharpening and complementary coverage:

### 4.1 Major Agreements
1. **Overall soundness of the Direction D sketch (`NEXT_STRC6.md` §D.2–D.3):** Both audits independently conclude that Steps 1–7 are mathematically **SOUND**, all symbolic/numerical bounds match (`13, 24, 39, 58` for Step 3; `41, 110, 227, 404` for Step 6 crude; `Δ ≥ 12` for exact $k = 3, |U| = 5$ with sole $\Delta = 11$ bottleneck $K_4 \sqcup \{4\}, e = (0,1,1,1,0)$), and no step relies on $S$ being maximum or on $I$ being independent in $G$.
2. **Exact same 4 defects in CCKP arXiv `2003.10139v1` Lemma 4.3 (`Main_2020_3_22.tex`):** Both audits independently identified the **exact same four issues** in the preprint:
   - **Defect L1 (`line 642`):** Failing to exclude $x'$ from $W(x)$ (forcing $x' \in W(x)$ and $x \in W'(x)$ and breaking vertex-disjointness).
   - **Defect L2 (`lines 642, 686, 706, 745`):** Non-uniqueness of a single pre-chosen $W(v)$ breaks literal deductions in Claims 4.5–4.6 (and literal guarded line 686); fixed cleanly by quantifying Claims 4.4–4.5 over *all* valid transversals in $V(M \setminus \{vv'\}) \cap N_G(v)$ (equivalently, no triangle on 3 distinct edges of $M$). `D2_AUDIT.md` additionally built an explicit 12-vertex counterexample to literal line 706.
   - **Defect L3 (`line 748`):** Typo `$|M'| = 2m - 3 \ge 5$` while $m = 3$ is still active (harmless; $m = 3$ is properly handled in both subcases).
   - **Defect L4 (`obs:special`, `lines 607/665/688/723/765/780`, `line 686`, `line 733`):** Unproved `obs:special`, omitted $(v', M^*)$-path lifting helper when $v$ has no neighbors outside $\{v, v'\}$, compressed "by symmetry" at line 686, and omitted 1-line proof of $|W(x)| \ge m$.
   - Both audits agree that CCKP Lemma 4.3 itself is **TRUE** and should be formalized in its **corrected** form directly inside Lean (never imported as an unverified external axiom citing `2003.10139v1`).
3. **Step 2 (Tutte–Berge + superadditivity):** Both audits verified the Tutte–Berge identity and noted that "by convexity" specifically uses superadditivity of $f(t) = \binom{2t+1}{2} = 2t^2 + t$ ($f(0) = 0, f(a+b) - f(a) - f(b) = 4ab \ge 0$).
4. **Step 3 (`|U| ≤ 2k − 2`):** Both audits verified $\max_{1 \le d \le 2k-1} g(d) = 2k^2 - 3k + 4$ for all $k \ge 3$ ($\Delta \ge 13$ at $k = 3$).
5. **Steps 4–6 (`|U| = 2k − 1`):** Both audits verified the exact slack accounting, the $s_x + \deg_{H[U]}(x) = e_x + \deg_{G[U]}(x)$ cancellation, Step 5's bipartite $C_{2k}$, Step 6's tree union bound and $K_{k, k} \supseteq C_{2k}$, and the exact $k = 3, |U| = 5$ threshold $\Delta \ge 12$ (proved computationally in `D2_AUDIT.md`, proved 100% by hand in §1.8 here).
6. **Step 7 (Ore 1963 & omitted $|S_u \cap S_v| \ge 1$ check):** Both audits independently wrote the same 10-line $(n+1)$-closure proof of Ore (1963), independently caught the omitted 1-line check of $|S_u \cap S_v| \ge 1$, and independently verified the exact margin (`≥ 10` at $\Delta_0^{\mathrm{crude}}(k)$, i.e. `9` above `1`).

### 4.2 Disagreements, Nuances, and Mutual Additions
1. **Nuance on Defect L2 at `Main_2020_3_22.tex` line 686 (Claim 4.4 Part 2):**
   - `D2_AUDIT.md` (line 167) groups line 686 with lines 706 and 745 as broken by non-uniqueness of fixed $W(x)$ when $xr' \in E(G)$.
   - *Clarification:* Strictly speaking, under CCKP's literal `If rx \notin E(G)` guard at line 684, `D2_AUDIT.md` is right that $xr' \in E(G)$ is not yet ruled out when $rx \in E(G)$. However, unlike lines 706 and 745, checking the three edges $rx', r'x, r'x' \in E(G)$ **unconditionally** (without the `If rx \notin E(G)` guard) already forces $r'x \notin E(G)$ before line 686, which by maximality of $W(x)$ places $r \in W(x)$ even for a *fixed* $W(x)$. Universal quantification over all valid transversals is still cleaner and remains genuinely necessary for lines 706 and 745.
2. **Valuable catch in `D2_AUDIT.md` not inspected in our §§1–3 (`NEXT_STRC6.md:237` speculative remark):**
   - `D2_AUDIT.md` (line 238) rightly flagged that `NEXT_STRC6.md:237`'s parenthetical claim *"Using exact $\mathrm{ex}(n, C_6)$ on $H - U$ drops $|U| \in \{0, 1, 2\}$ below $\Delta \ge 8$, leaving only $|U| = 4$ at $13$"* is slightly inaccurate: $|U| = 3$ stays at $\Delta = 10$ ($\mathrm{ex}(5, C_6) = 10$), $|U| = 2$ sits at $\Delta = 8$ ($\mathrm{ex}(7, C_6) = 13$), and $|U| = 1$ sits at $\ge 8$ ($\mathrm{ex}(9, C_6) \ge 20$). We confirm `D2_AUDIT.md`'s arithmetic; this does not affect the proof.
3. **Sharper $\Delta_0(3)$ and explicit $r_x^I > 0$ analysis in `D2B_AUDIT.md` beyond `D2_AUDIT.md`:**
   - **Full hand proof of $\Delta_0(3) = 11$ (vs $\Delta_0(3) = 13$ in `D2_AUDIT.md`):** By combining our hand proof of $|U| = 5 \implies \Delta \ge 12$ (§1.8), our sharpened $P_3$-in-$K_4$ cycle on $K_4 \sqcup \{4\}$ valid already at $\Delta \ge 6$ (§1.9(1), improving on $\Delta \ge 7$ in `NEXT_STRC6.md:259` and `D2_AUDIT.md:266`), 3-line KST $K_{3,3}$-freeness for $|U| \le 3 \implies \Delta \ge 10$ (§1.9(2)), and our 5-line $K_{3,3}$-in-$I_0$ argument for $|U| = 4 \implies \Delta \ge 11$ (§1.9(3)), we lower the rigorously justified full-theorem threshold at $k = 3$ from `13` to **$\Delta_0(3) = 11$**.
   - **Explicit $r_x^I > 0$ safe-vs-unsafe separation (§2.1(1)):** We explicitly isolated non-$H$ $G$-edges between $U$ and $I$ ($r_x^I$) and proved a concrete counterexample ($\overline{G[U]} = P_3 \sqcup K_2, e = (0,0,0,0,2), r_4^I = 2$: unsafe threshold `9` vs safe threshold `11`) showing why $|S_x| \le \Delta - \deg_{G[U]}(x)$ (and **not** $|N_H(x) \cap I|$) must be used in Step 6 and any Lean/finite case check.
   - **Sharper note in `D2_AUDIT.md` line 275 on $K_5 - 2K_2$ at $\Delta = 5$:** `D2_AUDIT.md` nicely notes that picking the zero-slack non-edge in $K_5 - 2K_2$ gives $|S_u \cap S_v| \ge \Delta - 4 \ge 1$ already at $\Delta = 5$ (and also reports computational verification that adding all 2-vertex-in-$I$ cycles drops $|U| = 5$ to $\Delta \ge 9$).
4. **Empirical vs analytical methodology difference:**
   - `D2_AUDIT.md` executed computational stress tests via `run_low_d5.sh` (at 11:17–11:19 PST, when memory headroom allowed) verifying CCKP Lemma 4.3, Ore (1963), all `34` 5-vertex graphs, and small-$\Delta$ witnesses. During this second audit (11:37–11:51 PST), `run_low_d5.sh` was continuously blocked by `sched/memacct.py` (`rc=75`, `effective_free ≈ -1355 MB`), so our scripts in `/tmp/d2b/` remained queued and unexecuted (respecting the no-bypass rule); instead, we closed every finite check completely by hand (§1.8–1.9). Together, `D2_AUDIT.md`'s computational checks and `D2B_AUDIT.md`'s complete hand proofs cross-verify one another with zero mathematical discrepancy.
5. **Final label convention:** `D2_AUDIT.md` used `PASS-WITH-CONDITIONS` (from `BRIEF_D2AUD.md`'s rubric) specifically because CCKP Lemma 4.3's arXiv `v1` text has fixable defects L1–L3 while judging the Direction D sketch itself `SOUND`. Under `BRIEF_D2B.md`'s rubric (`SOUND` / `REPAIRABLE` / `FLAWED`) for the Direction D sketch, both audits agree the sketch is **SOUND** (with Lean formalizing the repaired CCKP Lemma 4.3 directly from scratch).

Verdict: SOUND
